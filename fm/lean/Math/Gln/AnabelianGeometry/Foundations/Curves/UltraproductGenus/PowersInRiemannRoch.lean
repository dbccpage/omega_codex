import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.LimitDivisor
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.DimensionBound
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.SimplePole

noncomputable section
namespace PadicSections
namespace G
namespace UltralimitFunctionField
open PadicSections.B

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

theorem one_mem_riemannRochSpace_zero₂ {K F : Type} [Field K] [Field F] [Algebra K F] : (1 : F) ∈ LSp (0 : HDiv K F) :=
  mem_riemannRochSpace_iff_inL₃.2 fun V t _ => by simp

theorem divLim_one_nonneg {S : IntermediateField (UP U k) (UP U L)}
    (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S) {N : ℕ}
    (Q : Fin N → ∀ i, B.HPlace (k i) (L i)) : 0 ≤ divLim pl Q (fun _ => (1 : ℤ)) :=
  Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.2 zero_le_one

theorem divisor_single_le_single₂ {K F : Type} [Field K] [Field F] [Algebra K F] (V : HPlace K F) {a b : ℤ}
    (h : a ≤ b) : (Finsupp.single V a : HDiv K F) ≤ Finsupp.single V b := by
  intro W
  by_cases h' : V = W
  · subst h'; simpa using h
  · simp [h']

set_option synthInstance.maxHeartbeats 400000 in
theorem pow_mem_lSp_single {S : IntermediateField (UP U k) (UP U L)}
    (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S) (Pt : ∀ i, B.HPlace (k i) (L i)) (m : ℕ)
    (t : S) (ht : t ∈ LSp (divLim pl (fun _ : Fin 1 => Pt) (fun _ => (m : ℤ)))) (b : ℕ) :
    t ^ b ∈ LSp (Finsupp.single (pl Pt) ((b : ℤ) * m)) := by
  have hDm : divLim pl (fun _ : Fin 1 => Pt) (fun _ => (m : ℤ)) = Finsupp.single (pl Pt) (m : ℤ) := by
    simp [divLim]
  rw [hDm] at ht
  induction b with
  | zero => simpa using (one_mem_riemannRochSpace_zero₂ (K := UP U k) (F := S))
  | succ b ih =>
    rw [pow_succ]
    have := RiemannRochSpaceMul.riemannRochSpace_mul_mem ih ht
    rw [← Finsupp.single_add] at this
    have e : ((b + 1 : ℕ) : ℤ) * m = (b : ℤ) * m + m := by push_cast; ring
    rw [e]
    exact this

end UltralimitFunctionField
end G
end PadicSections
