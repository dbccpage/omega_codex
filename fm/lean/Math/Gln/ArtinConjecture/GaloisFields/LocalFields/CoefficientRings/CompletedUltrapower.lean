import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.CompletedGroupRings
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.MaximalUnramifiedCompletion
set_option autoImplicit false
open Filter Topology ArtinGalois.Fam
noncomputable section
namespace ArtinGaloisProofs.F8R_O
open DworkFamily.St (Ql)
open ArtinSoluble.Ultra (HasLim)
variable {p : ℕ} [Fact p.Prime]

theorem norm_le_one_W {O : Subring (PadicAlgCl p)} {π : ℂ_[p]} (hQ : Good (Obr O) π) {z : PadicComplexUltrapower p}
    (hz : z ∈ WW O) : ‖z‖ ≤ 1 := by
  obtain ⟨a, ha, hl⟩ := hz
  exact hl.norm_le (.of_forall fun m => hQ.le_one _ (ha m))

theorem good_WW_of_good_Obr {O : Subring (PadicAlgCl p)} {π : ℂ_[p]} (hQ : Good (Obr O) π) :
    Good (WW O) (algebraMap ℂ_[p] (PadicComplexUltrapower p) π) := by
  classical
  refine ⟨?_, fun z hz => norm_le_one_W hQ hz, ⟨_, fun _ => hQ.mem, .const π⟩, ?_, ?_, ?_, ?_⟩
  · refine IsClosed.isComplete (isClosed_of_closure_subset fun z hz => ?_)
    obtain ⟨b, hb⟩ := ArtinSoluble.Ultra.exists_seq z
    choose w hw hzw using fun n : ℕ => Metric.mem_closure_iff.1 hz ((1 / 2 : ℝ) ^ n) (by positivity)
    choose a ha hl using fun n => hw n
    obtain ⟨j, hj⟩ := ArtinSoluble.Ultra.exists_diag (P := fun n m => ‖b m - a n m‖ < (1 / 2 : ℝ) ^ n) fun n =>
      (hb.sub (hl n)).eventually_lt (by rw [← dist_eq_norm]; exact hzw n)
    refine ⟨fun m => a (j m) m, fun m => ha _ m, hb.of_sub (Metric.tendsto_nhds.2 fun e he => ?_)⟩
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one he (show (1 / 2 : ℝ) < 1 by norm_num)
    refine (hj N).mono fun m hm => ?_
    rw [dist_zero_right, norm_sub_rev]
    exact hm.2.trans_le (((pow_le_pow_of_le_one (by norm_num) (by norm_num) hm.1)).trans hN.le)
  · rw [ArtinSoluble.Ultra.norm_const]; exact hQ.pos
  · rw [ArtinSoluble.Ultra.norm_const]; exact hQ.lt_one
  · rintro z ⟨a, ha, hl⟩ h1
    have hz : z ≠ 0 := by rintro rfl; simp at h1
    refine ⟨fun m => if ‖a m‖ = 1 then (a m)⁻¹ else 1, fun m => ?_, (hl.inv hz).congr ?_⟩
    · show (if _ then _ else _) ∈ _
      split_ifs with e
      · exact hQ.inv _ (ha m) e
      · exact one_mem _
    · refine (hl.tendsto_norm.eventually_const_lt (h1 ▸ hQ.lt_one)).mono fun m hm => ?_
      rw [if_pos ((hQ.le_one _ (ha m)).eq_or_lt.resolve_right fun e => (hQ.le_pi (ha m) e).not_gt hm)]
  · rintro z ⟨a, ha, hl⟩ h1
    refine ⟨fun m => if ‖a m‖ < 1 then a m / π else 0, fun m => ?_, ?_⟩
    · show (if _ then _ else _) ∈ _
      split_ifs with e
      · exact hQ.div _ (ha m) e
      · exact zero_mem _
    · rw [div_eq_mul_inv z, ← map_inv₀]
      refine (hl.mul (.const π⁻¹)).congr ((hl.eventually_lt h1).mono fun m hm => ?_)
      rw [if_pos hm, div_eq_mul_inv]

open Polynomial in
theorem W_algClosed {O : Subring (PadicAlgCl p)} {π : ℂ_[p]} (hQ : Good (Obr O) π)
    (hT : ∀ t, IsTeichmuellerElement p t → t ∈ Obr O) (hball : ∀ z : ℂ_[p], ‖z‖ ≤ 1 → ∃ t, IsTeichmuellerElement p t ∧ ‖z - t‖ < 1)
    [IsLocalRing (WW O)] : IsAlgClosed (IsLocalRing.ResidueField (WW O)) := by
  have hW := good_WW_of_good_Obr hQ
  refine .of_exists_root _ fun f hf hi => ?_
  choose z hz using fun i => IsLocalRing.residue_surjective (R := WW O) (f.coeff i)
  choose c hc hl using fun i => (z i).2
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero hi.natDegree_pos.ne'
  have step : ∀ m, ∃ t, IsTeichmuellerElement p t ∧ ‖t ^ (n + 1) + ∑ i : Fin (n + 1), c i m * t ^ (i : ℕ)‖ ≤ ‖π‖ := by
    intro m
    let P : ℂ_[p][X] := X ^ (n + 1) + ∑ i : Fin (n + 1), C (c i m) * X ^ (i : ℕ)
    have hP : P.degree = (n + 1 : ℕ) := by
      simp only [P]
      rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _), degree_X_pow]
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root P (by rw [hP]; exact_mod_cast n.succ_ne_zero)
    have hρ0 : ρ ^ (n + 1) + ∑ i : Fin (n + 1), c i m * ρ ^ (i : ℕ) = 0 := by
      simpa [P, eval_finsetSum] using hρ
    have hρ1 : ‖ρ‖ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have : ‖ρ‖ ^ (n + 1) ≤ ‖ρ‖ ^ n := by
        rw [← norm_pow, eq_neg_of_add_eq_zero_left hρ0, norm_neg]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (by positivity) (hQ.le_one _ (hc i m))).trans
          (pow_le_pow_right₀ hgt.le (Nat.lt_succ_iff.1 i.2))
      exact this.not_gt (pow_lt_pow_right₀ hgt n.lt_succ_self)
    obtain ⟨t, ht, hd⟩ := hball ρ hρ1
    refine ⟨t, ht, hQ.le_pi (add_mem (pow_mem (hT t ht) _) (sum_mem fun i _ => mul_mem (hc i m) (pow_mem (hT t ht) _))) ?_⟩
    have hdv : ∀ k : ℕ, ‖t ^ k - ρ ^ k‖ ≤ ‖t - ρ‖ := fun k => by
      rw [← geom_sum₂_mul, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_)
      rw [norm_mul, norm_pow, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (hQ.le_one _ (hT t ht))) (by positivity)
        (pow_le_one₀ (norm_nonneg _) hρ1)
    rw [← sub_zero (t ^ (n + 1) + _), ← hρ0, add_sub_add_comm, ← Finset.sum_sub_distrib]
    refine ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hdv _)
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_))).trans_lt (norm_sub_rev ρ t ▸ hd)
    rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hQ.le_one _ (hc i m))).trans (hdv _)
  choose t ht hts using step
  obtain ⟨y, hy⟩ := ArtinSoluble.Ultra.exists_hasLim (a := t) (C := 1) (.of_forall fun m => hQ.le_one _ (hT _ (ht m)))
  let w : WW O := ⟨y, t, fun m => hT _ (ht m), hy⟩
  refine ⟨IsLocalRing.residue (WW O) w, ?_⟩
  have hfin : ‖((w ^ (n + 1) + ∑ i : Fin (n + 1), z i * w ^ (i : ℕ) : WW O) : PadicComplexUltrapower p)‖ < 1 := by
    push_cast
    exact (((hy.pow _).add (HasLim.sum Finset.univ fun (i : Fin (n + 1)) _ =>
      (hl i).mul (hy.pow i))).norm_le (.of_forall hts)).trans_lt hQ.lt_one
  have h2 := (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2
    (mt (hW.isUnit_iff _).1 hfin.ne))
  rw [eval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, hn, Finset.sum_range, add_comm, one_mul]
  simpa [hz] using h2

end ArtinGaloisProofs.F8R_O
