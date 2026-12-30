import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBounds.SymmetricFunctionBounds

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.X2
open Finset Polynomial AbsoluteGrothendieck.GaussFields.HyodoTheorem
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC]
  [IsAlgClosed CC]

theorem x2_minpoly {p : ℕ} [Fact p.Prime] (K : Subfield CC) (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹)
    (hKc : IsClosed (K : Set CC)) (hdK : closure {s : CC | isAlgebraicOverSubfield K s} = Set.univ) (z : CC)
    (hz : isAlgebraicOverSubfield K z) : ∃ (d : ℕ) (c : ℕ → CC), (∀ i, c i ∈ K) ∧
      z ^ d + ∑ i ∈ range d, c i * z ^ i = 0 ∧ ∀ i < d, ‖c i‖ ≤ ‖z‖ ^ (d - i) := by
  classical
  have hex : ∃ n, ∃ q : Polynomial CC, q ≠ 0 ∧ (∀ k, q.coeff k ∈ K) ∧ q.eval z = 0 ∧ q.natDegree = n := by
    obtain ⟨q, h0, h1, h2⟩ := hz; exact ⟨_, q, h0, h1, h2, rfl⟩
  obtain ⟨q0, hq00, hq0K, hq0z, hq0d⟩ := Nat.find_spec hex
  have hlc : q0.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq00
  set q := C q0.leadingCoeff⁻¹ * q0 with hqdef
  have hmon : q.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  have hqd : q.natDegree = q0.natDegree := natDegree_C_mul (inv_ne_zero hlc)
  have hqK : ∀ k, q.coeff k ∈ K := fun k => by
    rw [hqdef, coeff_C_mul]
    refine K.mul_mem (K.inv_mem ?_) (hq0K k)
    rw [leadingCoeff]; exact hq0K _
  have hqz : q.eval z = 0 := by rw [hqdef, eval_mul, hq0z, mul_zero]
  have hq0 : q ≠ 0 := hmon.ne_zero
  have hmin : ∀ q' : Polynomial CC, q' ≠ 0 → (∀ n, q'.coeff n ∈ K) → q'.eval z = 0 →
      q.natDegree ≤ q'.natDegree :=
    fun q' h0 h1 h2 => by rw [hqd, hq0d]; exact Nat.find_min' hex ⟨q', h0, h1, h2, rfl⟩
  have hroot : ∀ a ∈ q.roots, ‖a‖ ≤ ‖z‖ := fun a ha => by
    obtain ⟨σ, hσ, -, hσz⟩ := AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.exists_isometric_aut_conj_roots (p := p) K hp hKc hdK q hq0 hqK z a hqz hmin
      ((mem_roots hq0).mp ha)
    rw [← hσz, hσ]
  have hcard : q.roots.card = q.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits q)
  refine ⟨q.natDegree, fun i => q.coeff i, hqK, ?_, ?_⟩
  · rw [eval_eq_sum_range, sum_range_succ, hmon.coeff_natDegree, one_mul, add_comm] at hqz
    exact hqz
  · intro i hi
    show ‖q.coeff i‖ ≤ _
    rw [coeff_eq_esymm_roots_of_card hcard hi.le, hmon.leadingCoeff, one_mul, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul]
    exact x2_esymm_le _ (norm_nonneg _) _ hroot _

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.X2
