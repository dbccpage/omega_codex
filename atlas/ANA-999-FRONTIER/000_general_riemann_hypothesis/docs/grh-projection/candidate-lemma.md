# Shared covolume comparison with incomplete rank

This is an algebraic repackaging of the pinned proof. Arithmetic hypotheses require their own proofs.

Let d,m>0, 0<=n<=d, eta,K>=0, d-n<=eta*d, and h=H-m*R+B. Suppose the same witness V satisfies

    d*(H-A) <= V+I,
    V <= n*h,
    I <= J,
    -h <= K.

Then

    m*R <= A+B+eta*K+J/d.

Indeed n*h=d*h+(d-n)*(-h)<=d*h+eta*d*K. Substitution in the lower inequality and division by d proves the result.

In Main.lean use A=3*ell*budget, B=ell*budget, eta=4/b^2, K=b^2*x^99, J/d=10*log(1+b^2)*budget, ell=log(b), I=2*delta. This gives the intermediate upper bound in star_inequality. The source's scale bounds then give m*remainder<=ell^2*budget.

The arithmetic obligations include constructing the same nearly complete family, its covolume upper bound, the product-formula lower bound, and its controlled integral index. Exact lift recovery and quotient descent do not establish these inequalities.

Set budget=f*a*ell^3. Divide by m*a*K, with K=#thick>0 in this normalization, and use f/K<=phi(N0)*ell. The main error is at most phi(N0)*ell^6/m. The analytic window lemma bounds the remaining term. m>=sqrt(x) and ell=x^epsilon give the saving. Fixed constants and the window error are absorbed to obtain x^(8*epsilon-1/2) at sufficiently large x.

This lemma has been checked by hand as an ordered-field argument. It has not been added to Lean, and it does not replace the source's arithmetic construction.
