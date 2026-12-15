# Tower Symbol Table

## Arrows & Composition
```
f: A → B                       morphism
g ∘ f: A → C                   composition (f first, then g)
id_A: A → A                    identity morphism
f: A → A                       endomorphism
```

## Functors
```
F: C → D                       functor between categories
F(f ∘ g) = F(f) ∘ F(g)         preserves composition
F(id_A) = id_{F(A)}            preserves identity
F^{op}: C^{op} → D             contravariant functor
```

## Natural Transformations
```
η: F ⇒ G                       natural transformation
η_B ∘ F(f) = G(f) ∘ η_A        naturality square commutes
```

## Adjunctions
```
F ⊣ G                          F left adjoint to G
Hom(FA, B) ≅ Hom(A, GB)        adjunction isomorphism
η: Id ⇒ GF                     unit
ε: FG ⇒ Id                     counit
```

## Recursion Schemes
```
μF                              initial F-algebra  (least fixed point)
νF                              terminal F-coalgebra (greatest fixed point)
φ: F(A) → A                    F-algebra
ψ: A → F(A)                    F-coalgebra
(|φ|): μF → A                  catamorphism  (fold)
[(ψ)]: A → νF                  anamorphism   (unfold)
(|φ|) ∘ in = φ ∘ F(|φ|)        cata universal property
```

## Limits & Colimits
```
lim F: C → Set                 limit (universal cone)
colim F: C → Set               colimit (universal cocone)
A ×_C B                        pullback  (fibered product)
A ⊔_C B                        pushout   (fibered coproduct)
```

## Algebraic Structures
```
(G, ·, e)                      group
(R, +, ·, 0, 1)                ring
(V, +, ·_F)                    vector space over field F
Z₂ = {+1, -1}                  sign group ≅ ℤ/2ℤ
U(1) = {e^{iθ}}                unitary group (phases)
```

## Analysis & Topology
```
∂f/∂x                          partial derivative
∇f: ℝⁿ → ℝⁿ                   gradient
Df: ℝⁿ → ℝᵐ                   Jacobian
∫_a^b f dx                     definite integral
Σ_{k=0}^n aₖ                   finite sum
‖v‖₁ = Σ|vᵢ|                   ℓ¹ norm
H¹(X; G)                       first cohomology group
δ: C^n → C^{n+1}               coboundary operator
```

## Tower-Specific
```
Λ_n                            Lambda n (operator node)
Λ_n ∘ Λ_m                      Lambda composition
Λ_n_k                          interim Lambda k extracted from n
Ω(1)                           bounded away from zero (persistence)
```
