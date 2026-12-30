import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.WeilLayerStatements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Smooth

open AnabelianReciprocityLaw
open Eigenforms (HasNode)

structure OuterModel (p : ℕ) {K κ : Type} [Field K] [Field κ] (X : Extension K) (ι : AlgebraicClosure K →+* κ)
    (k : Type) [Field k] [Algebra k κ] where
  C : FieldCurve k
  cusps : C.cusps = ∅
  θ : κ →ₐ[k] C.Ω
  hom : C.geometric →* X.Δ
  continuous : Continuous hom
  surjective : Function.Surjective hom
  eq_one_iff : ∀ s, hom s = 1 ↔ ∀ N : OpenNormalSubgroup C.geometric,
    C.kernel.subgroupOf C.geometric ≤ N.toSubgroup → IsPGroup p (C.geometric ⧸ N.toSubgroup) → s ∈ N
  outer : ∀ (s : Gal(C.Ω/C.F)) (e : X.E), (∀ y, θ (ι (X.proj e y)) = s (θ (ι y))) →
    ∃ q : X.Δ, ∀ u v : C.geometric, v = s * u * s⁻¹ → hom v = q * MulAut.conjNormal e (hom u) * q⁻¹

def OuterModelOfNoNode (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p),
    IsWeil p g X → ¬HasNode X ι → ∃ k : IntermediateField ℚ_[p] (PadicAlgCl p),
      FiniteDimensional ℚ_[p] k ∧ Nonempty (OuterModel p X ι k)

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Smooth
