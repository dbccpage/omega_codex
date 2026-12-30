import Gln.GaussianModel.Arakelov.InfinitePlaces.GeneralPlace

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Filter Topology GaussianVarieties Setting Ground MeasureTheory
open Arakelov.Places (Over powers reference)
open RankTwoForms.Planes (Width Adm)
variable [Ground] [Plain] {v : L.Place} {o : Over none v} {E : Type} [QuaternionForms.VField E]

variable (o) in
def KeepsSizes : Prop := ∀ ρ : Qbar, ρ ≠ 0 → ∀ z, Fixes z v → modulus z = 1 → ∀ s t, depth o s (number (ρ ^ τ.N ·)) ≤ 0 → depth o t (number ((gal z ρ)⁻¹ ^ τ.N ·)) ≤ 0 → s + t < 21

theorem ae_keepsSizes : ∀ᵐ v, ∀ o : Over none v, KeepsSizes o := by
  simp only [KeepsSizes, forall_comm (α := Over none _), ae_all_iff]
  intro ρ ne
  have one : (Width.N τ).scale = 1 := (tendsto_const_nhds.congr fun i => (div_self ((Width.N τ).cast_pos i).ne').symm).limUnder_eq
  have fin : (Set.range (gal · ρ)).Finite := ((minpoly ℚ ρ).rootSet_finite Qbar).subset (Set.range_subset_iff.2 fun z =>
    Polynomial.rootSet_mapsTo (gal z).toRingHom.toRatAlgHom (by simp [Polynomial.mem_rootSet, minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) ρ)]))
  obtain ⟨δ, m, like⟩ := (Eventually.and (Ioo_mem_nhdsGT one_pos) (fin.eventually_all.2 fun c m => Places.resembles_reference (ρ := c) none (m.elim fun z e => e ▸ (map_ne_zero (gal z)).2 ne))).exists
  choose y mem h using fun n : ℕ => Places.exists_marker ρ (Set.Ioo_subset_Icc_self m) (pow_pos (inv_pos.2 two_pos) n) Set.countable_empty
  choose ω small 𝔉 u _ _ a b near using (h · (.N τ) (by simp [one]))
  filter_upwards [Places.ae_measures none, ae_all_iff.2 fun n => ((a n).r_le (s := none) one_pos).and ((b n).r_le (s := none) one_pos), Places.ae_tendsto_zero (f := fun n v => .ofReal (ω n v))
    (small · |>.2.1.aemeasurable.ennreal_ofReal) fun n => (ofReal_integral_eq_lintegral_ofReal (small n).2.1 (.of_forall (small n).1)).ge.trans (ENNReal.ofReal_le_ofReal (small n).2.2)] with v measures r lim z fix mod s t o x w
  replace lim : Tendsto (ω · v) atTop (𝓝 0) := by simpa [Function.comp_def, show ∀ n, 0 ≤ ω n v from (small · |>.1 v)] using (ENNReal.tendsto_toReal (by simp)).comp lim
  rw [depth, toMap_number (.pow _ ⟨1, by simp⟩)] at x w
  simp only [one, mul_one (ω _ _)] at r
  obtain ⟨K, r⟩ : ∃ K, ∀ n, (powers o).r (-(2 * 1)) (u n).1 ≤ ω n v / 1 / K ∧ (powers o).r (-(2 * 1)) (u n)⁻¹.1 ≤ ω n v / 1 / K := ⟨_, fun n => ⟨(r n).1 o, (r n).2 o⟩⟩
  replace lim := ((lim.div_const K).const_mul 4).add ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by simp) (by norm_num)).const_mul 2)
  simp only [zero_div, mul_zero, add_zero] at lim
  refine not_le.1 fun big => m.1.not_ge (ge_of_tendsto' lim fun n => ?_)
  have le := (like _ ⟨1, rfl⟩ o (𝔉 n) (by simp [one])).le s (by simpa [one] using! x); have ge := (like _ ⟨z, rfl⟩ o (𝔉 n) (by simp [one])).ge t (by simpa [one] using! w)
  have conj (s) (a b c : L.Map Unit Unit) : (powers o).r s (a * b * c) ≤ (powers o).r (-2) a + (powers o).r (s + 4) b + (powers o).r (-2) c := by
    grw [← (powers o).r_comp, ← (powers o).r_comp]; exact (congrArg₂ _ (by ring) rfl).le
  have close (s) {a b : L.Map Unit Unit} (h : dist a.graph b.graph ≤ 2⁻¹ ^ n) : (powers o).r s a ≤ (powers o).r s b + 2⁻¹ ^ n := by
    rw [GaussianFoundations.Lin.Map.dist_graph] at h; linarith [(powers o).r_le_add_rk s a b, GaussianFoundations.rk_nonneg (a - b).range]
  have a := conj (6 - t) (u n)⁻¹.1 (u n * reference (𝔉 n) (gal z ρ) δ * (u n)⁻¹.1) (u n); rw [mul_assoc, Units.inv_mul_cancel_right, Units.inv_mul_cancel_left] at a
  have b := ((measures o).multiplies fix ⟨1, by simpa⟩ (mem n) (lt_add_one (6 - t + 4))).2
  have c := (dist_comm ..).trans_le (near n 1 (by simp [one])); rw [GaussianFoundations.PHom.graph_onMap _ (mem n), act_one (mem n)] at c
  obtain ⟨x, w⟩ := r n
  simp only [one, mod, one_mul, mul_one, div_one] at le ge b x w
  linarith [close (6 - t + 4) (near n z (one ▸ mod)), close (6 - t + 4 + 1) c, conj (6 - t + 4 + 1) (u n) (reference (𝔉 n) (gal 1 ρ) δ) (u n)⁻¹.1,
    show _ ≤ _ from (powers o).monotone_r (reference (𝔉 n) (gal 1 ρ) δ) (show 6 - t + 4 + 1 + 4 ≤ s - 6 by linarith)]

theorem KeepsSizes.norm_eq (k : KeepsSizes o) {𝔏 : Local o E} {h} [Algebra Qbar ℂ] {𝔓 : Current.Infinite τ germs E} (real : 𝔓.real = 𝔏.real h) {z} (fix : Fixes z v) (mod : modulus z = 1) (c) :
    ‖algebraMap Qbar ℂ (gal z c)‖ = ‖algebraMap Qbar ℂ c‖ := by
  obtain rfl | ne := eq_or_ne c 0; simp
  have size {c : Qbar} (ne : c ≠ 0) : depth o (-Real.log ‖algebraMap Qbar ℂ c‖ - 1) (number (c ^ τ.N ·)) ≤ 0 := by
    have adm : Adm (c ^ τ.N ·) := .pow _ ⟨1, by simp⟩
    have e := 𝔓.legs_eq (Λ := Empty) .ofIsEmpty (f := (c ^ τ.N · • 1)) (.const adm fun _ p q => by simp [Subsingleton.elim p q])
    have := e ▸ 𝔓.le_v (Λ := Empty) (c := -Real.log ‖algebraMap Qbar ℂ c‖) .ofIsEmpty fun _ m => atMost_of_le (m.mono fun i ⟨p, q, (e : ((c ^ τ.N i • 1 : Matrix _ _ Qbar).transpose.map (algebraMap Qbar ℂ)) p q = _)⟩ => by
      simp [← e, Subsingleton.elim p q, Real.exp_mul, Real.exp_log, ne])
    rw [Arakelov.Legs.ofMatrix_smul, ← Pi.one_def, map_one, mul_one, real] at this; erw [Action.op_map] at this
    convert (𝔏.le _ _).trans (QuaternionForms.rks_eq_zero_of_le this (sub_one_lt _)).le
    rw [Action.op_shift _ (Arakelov.Legs.const_mem adm), legs_op, Arakelov.Legs.shift_const, admissibleSiteAction_const adm]
  refine Real.log_injOn_pos (by simpa) (by simpa) (sub_eq_zero.1 (by_contra fun n => ?_))
  have le (n : ℤ) := k (c ^ n) (zpow_ne_zero _ ne) z fix mod _ _ (size (zpow_ne_zero _ ne)) (size (by simp [zpow_ne_zero, ne]))
  simp only [map_inv₀, map_zpow₀, norm_inv, norm_zpow, Real.log_inv, Real.log_zpow] at le
  obtain ⟨m, l⟩ := exists_lt_nsmul (abs_pos.2 n) 23
  have a := le m; have b := le (-m); push_cast at a b
  obtain e | e := abs_choice (Real.log ‖algebraMap Qbar ℂ (gal z c)‖ - Real.log ‖algebraMap Qbar ℂ c‖) <;> rw [e, nsmul_eq_mul] at l <;> linarith

end Arakelov.Arch
