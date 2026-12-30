import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.IntegralMatrices

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open Matrix

theorem map_sum_smul_mulVec_eq_sum_appr_smul {l : ℕ} [Fact l.Prime] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {n n' : Type} [Fintype n] [Fintype n'] (ι : (n → ℚ_[l]) →+ G) (ι' : (n' → ℚ_[l]) →+ G')
    (h0 : ∀ x, ι x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) (h0' : ∀ x, ι' x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) {N : ℕ}
    (f : Fin N → ℤ_[l]) (A : Fin N → Matrix n' n ℚ_[l]) (hA : ∀ i a b, ‖A i a b‖ ≤ 1) (m : ℕ)
    (x : n → ℚ_[l]) (hx : ι (l ^ m • x) = 0) :
    ι' ((∑ i, f i • A i) *ᵥ x) = ∑ i, ((PadicInt.appr (f i) m : ℕ) : ℤ) • ι' (A i *ᵥ x) := by
  set w : n → ℚ_[l] := ((l ^ m : ℕ) : ℚ_[l]) • x with hwdef
  have hw : ∀ b, ‖w b‖ ≤ 1 := by
    rw [hwdef, Nat.cast_smul_eq_nsmul]
    exact (h0 _).1 hx
  choose t ht using fun i => Ideal.mem_span_singleton'.1 (PadicInt.appr_spec m (f i))
  have hsc : ∀ i, (f i : ℚ_[l]) - (((PadicInt.appr (f i) m : ℕ) : ℤ) : ℚ_[l]) =
      (t i : ℚ_[l]) * ((l ^ m : ℕ) : ℚ_[l]) := by
    intro i
    have e := congrArg (fun z : ℤ_[l] => (z : ℚ_[l])) (ht i)
    simp only [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_natCast] at e
    push_cast
    rw [e]
  have hV : (∑ i, f i • A i) *ᵥ x - (∑ i, (((PadicInt.appr (f i) m : ℕ) : ℤ) : ℚ_[l]) • A i) *ᵥ x =
      ∑ i, (t i : ℚ_[l]) • (A i *ᵥ w) := by
    rw [Matrix.sum_mulVec, Matrix.sum_mulVec, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← algebraMap_smul ℚ_[l] (f i) (A i), Matrix.smul_mulVec, Matrix.smul_mulVec,
      hwdef, Matrix.mulVec_smul, smul_smul, ← sub_smul]
    congr 1
    exact hsc i
  have hD : ι' ((∑ i, f i • A i) *ᵥ x - (∑ i, (((PadicInt.appr (f i) m : ℕ) : ℤ) : ℚ_[l]) • A i) *ᵥ x) = 0 := by
    rw [hV, h0']
    intro b
    rw [← PadicInt.mem_subring_iff l, Finset.sum_apply]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    exact Subring.mul_mem _ ((PadicInt.mem_subring_iff l).2 (t i).2) (mulVec_mem_padicInt_subring (A i) w (hA i) hw b)
  rw [map_sub, sub_eq_zero] at hD
  rw [hD, Matrix.sum_mulVec, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec, Int.cast_smul_eq_zsmul, map_zsmul]

end PadicSections.G.ZarhinThetaJacobians
