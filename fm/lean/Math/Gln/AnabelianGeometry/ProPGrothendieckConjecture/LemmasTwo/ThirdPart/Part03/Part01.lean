import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Statement

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
section
open AbsoluteGenusZero Module
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra Ω Ω'] {r : ℕ} (C : Fin r → IntermediateField Ω Ω')
structure PrimeFreeCorrespondence where
  (i j : Fin r)
  a : Ω' ≃ₐ[Ω] Ω'
  N : OpenNormalSubgroup (Ge (C j))
  f : N → Ge (C i)
  h : ∀ u z, (f u).1 (a z) = a (u.1.1 z)
variable {C} {l : ℕ} [Fact l.Prime]
def RealizesCorrespondenceSum (x : PrimeFreeCorrespondence C →₀ ℚ) (ε : End ℂ_[l] (CurveHomProduct l C)) : Prop := ∃ B : PrimeFreeCorrespondence C → End ℂ_[l] (CurveHomProduct l C), ε = (x.sum fun c q => (q : ℂ_[l]) • B c) ∧ ∀ c ∈ x.support, ∀ v, (∀ k ≠ c.j, B c v k = 0) ∧
  ∀ u : c.N, (B c v c.j).1 u = ∑ᶠ t : Ge (C c.j) ⧸ c.N.toSubgroup, (v c.i).1 (c.f (MulAut.conjNormal (H := c.N.toSubgroup) t.out u))
end
section
open AbsoluteGenusZero Module
variable (p : ℕ) {K Ω Q E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (j : Q →* E) (π : E →* (Ω ≃ₐ[K] Ω))
def CorrespondenceCutsOutCohomology : Prop := ∀ (O : OpenSubgroup Q) (N : Subgroup E), (∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) → ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra Ω Ω') (_ : IsAlgClosed Ω') (r : ℕ) (C : Fin r → IntermediateField Ω Ω')
  (x : PrimeFreeCorrespondence C →₀ ℚ) (σ : N →* Equiv.Perm (Fin r)) (a : N → Fin r → RingAut Ω'), (∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ (∀ e, (∃ y : O, j y = e.1) → σ e i = i ∧ a e i z = z) ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) ∧
  ∀ (l : ℕ) [Fact l.Prime], ∃ (ε : _) (ρ : N → End ℂ_[l] (CurveHomProduct l C)) (T : Submodule.span ℂ_[l] (AbsoluteGenusZero.PadicComplexHoms l (∅ : Set O)) →ₗ[ℂ_[l]] CurveHomProduct l C), RealizesCorrespondenceSum x ε ∧ ε * ε = ε ∧ ε.range = T.range ∧ Function.Injective T ∧
    ∀ e : N, IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e) ∧ Commute ε (ρ e) ∧ (l = p ∨ π e = 1 → ∀ v w, (∀ x y : O, j y = e * j x * e.1⁻¹ → w.1 y = v.1 x) → T w = ρ e (T v))
end
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
