import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Digits
import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.EisensteinUnit

namespace PadicSections.G.RamifiedWittVectors.WittTeichmullerReduction

noncomputable section

open TensorProduct Polynomial

variable (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ) (k : Type) [CommRing k] [CharP k p]

def red (hE : Eis p E) : RamifiedWittVector p E k →+* k :=
  (Algebra.TensorProduct.lift (WittVector.constantCoeff (p := p) (R := k)).toIntAlgHom
    (AdjoinRoot.lift (Int.castRingHom k) (0 : k) (by
      rw [eval₂_at_zero, eq_intCast]
      exact (CharP.intCast_eq_zero_iff k p _).2
        (Ideal.mem_span_singleton.1 (hE.2.2.mem (by have := hE.2.1; omega))))).toIntAlgHom
    (fun _ _ => Commute.all _ _)).toRingHom

theorem red_tmul (hE : Eis p E) (w : WittVector p k) (r : AdjoinRoot E) :
    red p E k hE (w ⊗ₜ r) = w.coeff 0 * AdjoinRoot.lift (Int.castRingHom k) (0 : k) (by
      rw [eval₂_at_zero, eq_intCast]
      exact (CharP.intCast_eq_zero_iff k p _).2
        (Ideal.mem_span_singleton.1 (hE.2.2.mem (by have := hE.2.1; omega)))) r := by
  simp [red, Algebra.TensorProduct.lift_tmul]

theorem reduction_uniformizer (hE : Eis p E) : red p E k hE (pw p E k) = 0 := by
  rw [pw, red_tmul, AdjoinRoot.lift_root, mul_zero]

theorem reduction_teichmuller (hE : Eis p E) (a : k) : red p E k hE (tc p E a) = a := by
  rw [tc, red_tmul, map_one, mul_one, WittVector.teichmuller_coeff_zero]

omit [CharP k p] in
theorem teichmuller_eq_includeLeft (a : k) : tc p E a =
    Algebra.TensorProduct.includeLeftRingHom (WittVector.teichmuller p a) := rfl

end

end PadicSections.G.RamifiedWittVectors.WittTeichmullerReduction
