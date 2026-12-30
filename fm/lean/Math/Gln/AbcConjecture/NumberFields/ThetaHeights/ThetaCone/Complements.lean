module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

structure ThetaCone.Complements {g M : ℕ} (T : ThetaCone g M) : Prop where
  Φ_eq : T.Φ = Polynomial.cyclotomic (8 * M ^ 2) ℤ
  transversalElementMem : ∀ σ : Characteristic g 2 → Characteristic g M, IsParityTransversal σ → transversalElement M σ ≠ 0 →
    ∃ k, T.ρ (T.ch k) = algebraMap (BaseRing g) (BaseField g) (transversalElement M σ).1
  regular_rat : ∀ f : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, T.ch T.k₂ * f ∈ T.cone.I ⊔ Ideal.span {T.ch T.k₁} →
    ∃ n : ℕ, 0 < n ∧ C (n : ℤ) * f ∈ T.cone.I ⊔ Ideal.span {T.ch T.k₁}

end AbcNumberFields.ThetaHeights
