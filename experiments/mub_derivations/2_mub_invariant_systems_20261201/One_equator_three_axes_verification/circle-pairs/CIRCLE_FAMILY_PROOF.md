# Eight circles of common unbiased rays with no orthogonal triple in their union

Follow-up for the four quaternionic bases in *One equator, three axes*, [v1.3](https://doi.org/10.5281/zenodo.24637309). Both the continuous parameter and the vector's quaternionic right phase are accounted for below.

## Vectors

Let \(\omega=e^{2\pi i/3}\). Write \(q=a+bj\) for a quaternion with complex \(a,b\), with \(ja=\bar a j\). The coordinate basis is the first basis. The other basis vectors have coordinates \(\omega^{tr^2+cr}(1,\epsilon a_t)_k/\sqrt6\), with \(t,c,r=0,1,2,\ k=0,1,\ \epsilon=\pm1,\ (a_0,a_1,a_2)=(1,i,j)\).

Fix \(m,\ell=0,1,2,3\), \(s=\pm1\), and a complex unit \(u\). Put \(f=i^m\) and
\[
w=\begin{cases}-\omega^2 f^2&\ell\text{ even},\\-f^2&\ell\text{ odd}.\end{cases}
\qquad (h_0,h_1,h_2)=(f,u,w\bar u).
\]
With componentwise multiplication denoted by \(\odot\), define complex columns
\[
\begin{split}
a&=h\odot(0,si,si)/\sqrt2,\\
b&=i^{-\ell}h\odot(1,i/\sqrt2,-i/\sqrt2),\\
c&=i^{\ell}h\odot(1,-i/\sqrt2,i/\sqrt2).
\end{split}
\]
Use row \(r\) coordinates \((a_r+b_rj,c_r-a_rj)/\sqrt6\). Each such vector has all coordinate probabilities \(1/6\). The probabilities in the other bases are also \(1/6\) for every \(u\). Here is a finite check of these claims that keeps the parameter unrestricted. The scaled coordinates (multiply the unit vector by \(\sqrt{12}\)) are Laurent polynomials in \(u\) of degree at most one in either direction. Every squared overlap, on the unit circle, has exponents between \(-2\) and \(2\). Multiplication by \(u^2\) gives an ordinary polynomial of degree at most four. It suffices to check five distinct phases. The accompanying program uses \(u=\zeta_{24}^j,\ 0\leq j<5\), and verifies all 3,840 identities for the 32 labels and 24 outcomes by exact arithmetic in \(\mathbb Z[\zeta_{24}]\).

## Orthogonality

For vectors with two possibly different labels, the inner product of the scaled vectors depends only on the relative phase \(e^{i\delta}\). This follows because the row phases in their coordinates are \(1,u,\bar u\) times fixed factors and the complex phases multiply on the left. Group the terms by row and write this inner product as \(A+B\cos\delta+C\sin\delta\) with quaternionic \(A,B,C\). The real Euclidean inner product on quaternions is \(\langle x,y\rangle_{\mathbb R}=\operatorname{Re}(\bar x y)\). For each pair of labels the program checks \(|B|^2=|C|^2\) and \(\langle B,C\rangle_{\mathbb R}=0\). The squared norm is thus a constant \(\mu\) plus a single sinusoid with amplitude \(\rho\). Its range is \([\mu-\rho,\mu+\rho]\); divide by 144 to recover the squared overlap of unit vectors.

| Parity of \(m\) | \(\mu\) | \(\rho^2\) | Ordered label pairs |
|---|---:|---:|---:|
| Same | 16 | 0 | 128 |
| Same | 24 | 256 | 256 |
| Same | 80 | 4,096 | 128 |
| Different | 0 | 0 | 256 |
| Different | 24 | 0 | 256 |

Within either parity the normalized squared overlap is at least \(8/144=1/18\). Three candidate rays in this union necessarily include two of one parity, ruling out an orthogonal triple. Equality of rays occurs precisely when the normalized squared overlap reaches one. Because it depends only on the relative phase, one such equality identifies the two entire circles after translating their parameters. By this test the 32 labels collapse into eight disjoint circles, with representatives \(m,\ell\in\{0,1\},s\in\{-1,1\}\). Each individual circle is injectively parametrized: the self-overlap has positive sinusoidal amplitude and attains its maximum at just one relative phase. Two labels have all their rays orthogonal exactly when their \(m\) parities differ and their \(\ell\) parities agree. Thus the eight-circle orthogonality graph is the disjoint union of two complete bipartite graphs \(K_{2,2}\).

Run **python certify_circles.py** without optimization. The standard-library checker uses integer arithmetic modulo \(T^8-T^4+1\) and prints the table, equivalence-class count and incidence test. The result concerns the displayed union. It leaves open a triple involving other rays.
