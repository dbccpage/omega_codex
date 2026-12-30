import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Symmetry.Series

set_option autoImplicit false

open scoped MatrixGroups Topology
open Filter PowerSeries

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Symmetry

section Ring

variable {K : Type*} [CommRing K]

theorem det_entries (M : SL(2, K)) : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 :=
  (Matrix.det_fin_two M.1).symm.trans M.2

theorem mul_entry (M N : SL(2, K)) (a b : Fin 2) : (M * N) a b = M a 0 * N 0 b + M a 1 * N 1 b := by
  simp [Matrix.mul_apply]

def entriesIn (S : Subring K) : Subgroup SL(2, K) where
  carrier := {M | ∀ a b, M a b ∈ S}
  one_mem' := by simp [Fin.forall_fin_two]
  mul_mem' {M N} hM hN a b := by
    rw [mul_entry]; exact add_mem (mul_mem (hM _ _) (hN _ _)) (mul_mem (hM _ _) (hN _ _))
  inv_mem' {M} hM := by simp [Fin.forall_fin_two, Matrix.adjugate_fin_two, hM _ _]

end Ring

section Field

variable {K : Type*} [Field K] {M N : SL(2, K)} {w : K}

def factor (M : SL(2, K)) (w : K) : K := M 1 0 * w + M 1 1

def mobius (M : SL(2, K)) (w : K) : K := (M 0 0 * w + M 0 1) / factor M w

def slash (k : ℤ) (M : SL(2, K)) (F : K → K) (w : K) : K := factor M w ^ (-k) * F (mobius M w)

theorem factor_mul (h : factor N w ≠ 0) : factor (M * N) w = factor M (mobius N w) * factor N w := by
  rw [factor, factor, mobius, mul_entry, mul_entry]
  field_simp
  rw [factor]; ring

theorem mobius_mul (h : factor N w ≠ 0) : mobius (M * N) w = mobius M (mobius N w) := by
  rw [mobius, factor_mul h, mobius.eq_1 M, div_mul_eq_div_div_swap]
  congr 1
  rw [mobius, mul_entry, mul_entry]
  field_simp
  rw [factor]; ring

theorem slash_mul (h : factor N w ≠ 0) (k : ℤ) (F : K → K) :
    slash k (M * N) F w = slash k N (slash k M F) w := by
  simp only [slash, factor_mul h, mobius_mul h, mul_zpow]
  ring

theorem slash_one (k : ℤ) (F : K → K) : slash k 1 F = F := by
  ext w; simp [slash, factor, mobius]

theorem slash_at_zero (k : ℤ) (F : K → K) : slash k M F 0 = M 1 1 ^ (-k) * F (M 0 1 / M 1 1) := by
  simp only [slash, factor, mobius, mul_zero, zero_add]

end Field

section Derivative

variable {K : Type*} [NontriviallyNormedField K] {M : SL(2, K)} {w F' : K} {F : K → K}

theorem hasDerivAt_factor (M : SL(2, K)) (w : K) : HasDerivAt (factor M) (M 1 0) w :=
  (hasDerivAt_const_mul _).add_const _

theorem hasDerivAt_mobius (h : factor M w ≠ 0) : HasDerivAt (mobius M) (1 / factor M w ^ 2) w := by
  refine (((hasDerivAt_const_mul (M 0 0)).add_const (M 0 1)).fun_div
    (hasDerivAt_factor M w) h).congr_deriv ?_
  congr 1
  rw [factor]; linear_combination det_entries M

theorem hasDerivAt_slash (h : factor M w ≠ 0) (hF : HasDerivAt F F' (mobius M w)) (k : ℤ) :
    HasDerivAt (slash k M F)
      (factor M w ^ (-k) * (F' / factor M w ^ 2 - k * M 1 0 * F (mobius M w) / factor M w)) w := by
  refine (((hasDerivAt_zpow (-k) _ (.inl h)).comp w (hasDerivAt_factor M w)).fun_mul
    (hF.comp w (hasDerivAt_mobius h))).congr_deriv ?_
  simp only [Function.comp_apply, zpow_sub_one₀ h, Int.cast_neg]
  ring

end Derivative

variable {q : ℕ} [Fact q.Prime] {M N : SL(2, ℂ_[q])} {w : ℂ_[q]} {F G : ℂ_[q] → ℂ_[q]}
  {p : ℂ_[q]⟦X⟧} {B B' : ℝ}

theorem iwahori_one : IsIwahori (1 : SL(2, ℂ_[q])) := by simp [IsIwahori, Fin.forall_fin_two]

theorem iwahori_mul (hM : IsIwahori M) (hN : IsIwahori N) : IsIwahori (M * N) := by
  refine ⟨fun a b => ?_, ?_⟩ <;> rw [mul_entry]
  · exact norm_add_le_bound (norm_mul_le_bound (hM.1 _ _) (hN.1 _ _))
      (norm_mul_le_bound (hM.1 _ _) (hN.1 _ _))
  · rw [mul_comm (M 0 1)]
    exact norm_add_le_bound (norm_mul_le_bound (hM.1 _ _) hN.2) (norm_mul_le_bound (hN.1 _ _) hM.2)

theorem iwahori_inv (hM : IsIwahori M) : IsIwahori M⁻¹ := by
  simp [IsIwahori, Fin.forall_fin_two, Matrix.adjugate_fin_two, hM.1 _ _, hM.2]

theorem norm_diagonal (hM : IsIwahori M) : ‖M 1 1‖ = 1 := by
  have h : ‖M 0 0 * M 1 1‖ = ‖(1 : ℂ_[q])‖ := norm_eq_of_norm_sub_lt <| by
    rw [norm_one, show M 0 0 * M 1 1 - 1 = M 1 0 * M 0 1 by linear_combination det_entries M]
    exact (norm_mul_le_bound (hM.1 _ _) hM.2).trans_lt radius_lt_one
  exact (hM.1 1 1).antisymm ((h.trans norm_one).ge.trans (norm_mul_le_bound (hM.1 0 0) le_rfl))

theorem norm_factor (hM : IsIwahori M) (hw : ‖w‖ ≤ (q : ℝ)⁻¹) : ‖factor M w‖ = 1 := by
  refine (norm_eq_of_norm_sub_lt ?_).trans (norm_diagonal hM)
  rw [factor, add_sub_cancel_right, norm_diagonal hM]
  exact (norm_mul_le_bound (hM.1 _ _) hw).trans_lt radius_lt_one

theorem factor_ne_zero (hM : IsIwahori M) (hw : ‖w‖ ≤ (q : ℝ)⁻¹) : factor M w ≠ 0 :=
  norm_ne_zero_iff.mp (norm_factor hM hw ▸ one_ne_zero)

theorem diagonal_ne_zero (hM : IsIwahori M) : M 1 1 ≠ 0 :=
  norm_ne_zero_iff.mp (norm_diagonal hM ▸ one_ne_zero)

theorem norm_mobius_le (hM : IsIwahori M) (hw : ‖w‖ ≤ (q : ℝ)⁻¹) : ‖mobius M w‖ ≤ (q : ℝ)⁻¹ := by
  rw [mobius, norm_div, norm_factor hM hw, div_one]
  exact norm_add_le_bound (norm_mul_le_bound (hM.1 _ _) hw) hM.2

theorem slash_congr (hM : IsIwahori M) (h : ∀ w, ‖w‖ ≤ (q : ℝ)⁻¹ → F w = G w) (k : ℤ)
    (hw : ‖w‖ ≤ (q : ℝ)⁻¹) : slash k M F w = slash k M G w := by
  rw [slash, slash, h _ (norm_mobius_le hM hw)]

def GaussBounded (B : ℝ) (F : ℂ_[q] → ℂ_[q]) : Prop :=
  ∃ p, HasDiscSeries p F ∧ ∀ n, ‖coeff n p‖ * (q : ℝ)⁻¹ ^ n ≤ B

namespace GaussBounded

theorem const {c : ℂ_[q]} (hc : ‖c‖ ≤ B) : GaussBounded B fun _ => c :=
  ⟨_, hasDiscSeries_const c, fun n => by cases n <;> simp [hc, (norm_nonneg c).trans hc]⟩

theorem id : GaussBounded (q : ℝ)⁻¹ fun w : ℂ_[q] => w :=
  ⟨_, hasDiscSeries_id, fun n => by rw [coeff_X]; split_ifs with h <;> simp [h]⟩

theorem add (hF : GaussBounded B F) (hG : GaussBounded B G) : GaussBounded B fun w => F w + G w := by
  obtain ⟨p, hp, h⟩ := hF
  obtain ⟨p', hp', h'⟩ := hG
  refine ⟨_, hp.add hp', fun n => ?_⟩
  simp only [← le_div_iff₀ (pow_pos (radius_pos (q := q)) _), map_add] at *
  exact norm_add_le_bound (h n) (h' n)

theorem mul (hF : GaussBounded B F) (hG : GaussBounded B' G) :
    GaussBounded (B * B') fun w => F w * G w := by
  obtain ⟨p, hp, h⟩ := hF
  obtain ⟨p', hp', h'⟩ := hG
  refine ⟨_, hp.mul hp', fun n => ?_⟩
  simp only [← le_div_iff₀ (pow_pos (radius_pos (q := q)) _), coeff_mul] at *
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty ⟨(0, n), by simp⟩ fun a ha => ?_
  obtain rfl : a.1 + a.2 = n := by simpa using ha
  rw [pow_add, mul_div_mul_comm]
  exact norm_mul_le_of_le (h _) (h' _)

theorem pow (hF : GaussBounded B F) (n : ℕ) : GaussBounded (B ^ n) fun w => F w ^ n := by
  induction n with
  | zero => simpa using const (c := (1 : ℂ_[q])) le_rfl
  | succ n ih => simpa only [pow_succ] using ih.mul hF

theorem norm_le (hF : GaussBounded B F) (hw : ‖w‖ ≤ (q : ℝ)⁻¹) : ‖F w‖ ≤ B :=
  let ⟨_, hp, h⟩ := hF
  norm_le_of_hasSum (hp w hw) fun n => le_trans (by rw [norm_mul, norm_pow]; gcongr) (h n)

end GaussBounded

theorem HasDiscSeries.exists_comp (hF : HasDiscSeries p F) (hG : GaussBounded (q : ℝ)⁻¹ G) :
    ∃ p', HasDiscSeries p' fun w => F (G w) := by
  choose g hg hB using fun m => (GaussBounded.const (c := coeff m p) le_rfl).mul (hG.pow m)
  refine ⟨.mk fun n => ∑' m, coeff n (g m), fun w hw => ?_⟩
  have hs : Summable fun x : ℕ × ℕ => coeff x.2 (g x.1) * w ^ x.2 := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (Metric.tendsto_nhds.mpr fun ε hε => ?_)
    have h1 := hF.tendsto.eventually_lt_const hε
    rw [← Nat.cofinite_eq_atTop] at h1
    have h2 m := eventually_cofinite.mp
      (Metric.tendsto_nhds.mp (hg m w hw).summable.tendsto_cofinite_zero ε hε)
    refine eventually_cofinite.mpr
      (((eventually_cofinite.mp h1).biUnion fun m _ => (h2 m).image (Prod.mk m)).subset ?_)
    rintro ⟨m, n⟩ h
    refine Set.mem_biUnion (x := m) (fun hm => h ?_) ⟨n, h, rfl⟩
    refine lt_of_le_of_lt (le_trans ?_ (hB m n)) hm
    rw [dist_zero_right, norm_mul, norm_pow]; gcongr
  have h1 := (hF _ (hG.norm_le hw)).unique (hs.hasSum.prod_fiberwise fun m => hg m w hw)
  simp only [h1, coeff_mk, ← tsum_mul_right]
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum).prod_fiberwise fun n =>
    (hs.prod_symm.prod_factor n).hasSum

theorem gaussBounded_inv_factor (hM : IsIwahori M) : GaussBounded 1 fun w => (factor M w)⁻¹ := by
  have h : ‖-M 1 0 / M 1 1‖ ≤ 1 := by simpa [norm_diagonal hM] using hM.1 1 0
  refine ⟨.mk fun n => (M 1 1)⁻¹ * (-M 1 0 / M 1 1) ^ n, fun w hw => ?_, fun n => ?_⟩
  · have h0 := diagonal_ne_zero hM
    have he : factor M w = M 1 1 * (1 - -M 1 0 / M 1 1 * w) := by rw [factor]; field_simp; ring
    simpa only [he, mul_inv, coeff_mk, mul_pow, mul_assoc] using (hasSum_geometric_of_norm_lt_one
      ((norm_mul_le_bound h hw).trans_lt radius_lt_one)).mul_left (M 1 1)⁻¹
  · rw [coeff_mk, norm_mul, norm_inv, norm_diagonal hM, inv_one, one_mul, norm_pow, ← mul_pow]
    exact pow_le_one₀ (by positivity) ((mul_le_of_le_one_left radius_pos.le h).trans radius_lt_one.le)

theorem gaussBounded_mobius (hM : IsIwahori M) : GaussBounded (q : ℝ)⁻¹ (mobius M) := by
  have h := (GaussBounded.const (hM.1 0 0)).mul .id
  rw [one_mul] at h
  unfold mobius
  simpa only [mul_one, div_eq_mul_inv] using (h.add (.const hM.2)).mul (gaussBounded_inv_factor hM)

theorem HasDiscSeries.exists_slash (hF : HasDiscSeries p F) (hM : IsIwahori M) (k : ℤ) :
    ∃ p', HasDiscSeries p' (slash k M F) := by
  obtain ⟨p₁, h₁⟩ := hF.exists_comp (gaussBounded_mobius hM)
  obtain ⟨p₂, h₂, -⟩ := gaussBounded_inv_factor hM
  have h₃ := (hasDiscSeries_id.const_mul (M 1 0)).add (hasDiscSeries_const (M 1 1))
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact ⟨_, ((h₂.pow n).mul h₁).congr fun w _ => by simp [slash]⟩
  · exact ⟨_, ((h₃.pow n).mul h₁).congr fun w _ => by simp [slash, factor]⟩

end MainClauses.AnabelianReciprocity.ProP.Seeds.Symmetry
