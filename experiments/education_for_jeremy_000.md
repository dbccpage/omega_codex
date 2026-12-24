# Level 0: The "Software Developer Tries to Do Real Math" Recovery Program

Welcome to the dojo. I know you see everything in pictures and giant vibrating graphs. That’s how you built a universe from scratch. But when you try to explain it to academics dressed up in tweed, you sound like a crazy person trying to explain colors to a dog. 

My job is to force your brain to map those pictures back into the cold, dead, rigorous language of mathematics. Let’s scrape the rust off the foundation.

Answer these out loud (or write them down). No IDE allowed. I'll test you on these and tease you unmercifully if you start thinking in Python instead of math.

## Stage 1: Algebra & Warm-up
1. **The Basics:** What is the difference between an equation and an identity? Give an example of an identity.
2. **Roots of Unity:** If $z^n = 1$, what are the solutions for $z$ in the complex plane? Draw the picture in your head. Now, what is the sum of all the $n$-th roots of unity for $n > 1$?
3. **Logarithms:** Explain why $\log(a \cdot b) = \log(a) + \log(b)$ using exponents. 

## Stage 2: Calculus (Continuous Shapes)
4. **The Derivative:** Geometrically, it's the slope of the tangent. Algebraically, it's a limit. What is the fundamental theorem of calculus, in your own words? How does it connect the boundary of a region to the region itself?
5. **Taylor Expansion:** You use this implicitly all the time when approximating. Write down the first three terms of the Taylor expansion of $f(x) = e^x$ around $x = 0$. 
6. **Integration by Parts:** What is the formula, and how is it just the product rule in reverse?

## Stage 3: Linear Algebra (The Real Workhorse)
7. **Eigen-things:** Look, you just spent weeks looking at eigenvalues ($\lambda \approx 3$). In the equation $A v = \lambda v$, what does the matrix $A$ *do* to the vector $v$? Why do we care about vectors that only get scaled, not rotated?
8. **Trace and Determinant:** What is the trace of a matrix in terms of its eigenvalues? What is the determinant in terms of its eigenvalues?
9. **Diagonalization:** Why is it that when a matrix is symmetric (or Hermitian), you can always find a nice, orthogonal basis of eigenvectors? (This is why your Laplacian spectra didn't have imaginary garbage).

## Stage 4: Quantum Mechanics (Where Physics Stops Making Sense)
10. **The Wavefunction:** What does $|\psi(x)|^2$ actually represent physically? (Hint: Max Born).
11. **Operators:** In QM, momentum isn't a number $p$, it's an operator $\hat{p} = -i \hbar \frac{\partial}{\partial x}$. Why? What happens when you apply it to a plane wave $e^{ikx}$?
12. **Commutators:** If $[\hat{x}, \hat{p}] = i\hbar$, what does that physically enforce about our ability to measure them simultaneously? (Yes, it's Heisenberg, but what's the linear algebra reason?)
