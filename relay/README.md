# The simulator's network

A web page cannot open network connections of its own. When its internet is switched on, the
[VayuOS simulator](https://vayu26.github.io/vy-store/sim/) sends its packets to this small program, and the program
carries them on.

- It reaches only the names in `domains.txt`, on ports 80 and 443, and never a private address.
- Each visitor has 50 MB a day and eight pages at once.
- HTTPS stays closed: the program passes it on and cannot read it.
- Node only, nothing to install: `npm start`.
