import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SpecializationLocus.VanishingStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ConstantField

noncomputable section

open Classical

namespace PadicSections.G.LocusZeroForward

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem closed_constants₂ {p : ℕ} (hU : IsUniversalDomain p K k Ω) : IsAlgClosedFiniteTrdeg (k0 K k Ω) := by
  obtain ⟨hc1, hc2⟩ := PadicSections.G.BaseAlgebraicClosureImage.k0_cl (K := K) (k := k) (Ω := Ω) hU.2.1.isAlgebraic hU.2.1.isAlgClosed
  exact ⟨hc1, by rw [show k0 K k Ω = (IsScalarTower.toAlgHom K k Ω).fieldRange from rfl, hc2]; exact Cardinal.aleph0_pos⟩

theorem zero_shift (hS0c : S0c) {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {n : ℕ} {A : T.M} {f : T.M → Ω} (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield (k0 K k Ω) A)
    (hf : f ∈ T.Sec (k0 K k Ω) n A) {X Y : T.M} (hXY : -X + Y ∈ T.Λ) (hX : f X = 0) : f Y = 0 := by
  have e := ((hS0c p K k Ω hp hU h T hT _ (closed_constants₂ hU)).1 n A A f hn hA hA hf).2.2.2 X _ hXY
  rw [add_neg_cancel_left] at e
  rw [e, hX, mul_zero]

theorem section_eq_zero_of_mem_locus (hS0b : S0b) (hS0c : S0c) {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {x y : T.M} (hy : ZarhinThetaJacobians.cl T y ∈ Lc k T x) {n : ℕ} {A : T.M} {f : T.M → Ω}
    (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield (k0 K k Ω) A) (hf : f ∈ T.Sec (k0 K k Ω) n A) (hfx : f x = 0) : f y = 0 := by
  obtain ⟨s, hs, he⟩ := hy
  have h0 : f (T.red s x) = 0 :=
    (hS0b p K k Ω hp hU h T hT _ (closed_constants₂ hU) n A f hn hA hf).2.2.1 s x hs hfx
  exact zero_shift hS0c hp hU hT hn hA hf (QuotientAddGroup.eq.mp he.symm) h0

end PadicSections.G.LocusZeroForward
