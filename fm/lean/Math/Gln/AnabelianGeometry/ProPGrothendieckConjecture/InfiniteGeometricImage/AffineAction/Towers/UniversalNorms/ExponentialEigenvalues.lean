import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.WreathProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Filter Topology Polynomial NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SO.C
open ProPGrothendieck.HyperbolicCurves (lg padicLogNearOne)
variable {p : ℕ} [hp : Fact p.Prime]
theorem w2_lim (h2 : p ≠ 2) (x : ℂ_[p]) : Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (exp ((p : ℂ_[p]) ^ k * x) - 1)) atTop (𝓝 x) := by
  have r : 0 < (expSeries ℚ_[p] ℂ_[p]).radius := by simpa using ex_ball h2 (x := (0 : ℂ_[p])) (by simp)
  have hd : HasDerivAt (fun t : ℚ_[p] => exp (t • x)) x 0 := by
    have h1 : HasDerivAt (fun t : ℚ_[p] => t • x) x 0 := by simpa using (hasDerivAt_id (0 : ℚ_[p])).smul_const x
    have h3 : HasFDerivAt (exp : ℂ_[p] → ℂ_[p]) (1 : ℂ_[p] →L[ℚ_[p]] ℂ_[p]) ((0 : ℚ_[p]) • x) := by rw [zero_smul]; exact hasFDerivAt_exp_zero_of_radius_pos r
    have h4 := h3.comp_hasDerivAt 0 h1
    rw [ContinuousLinearMap.one_apply] at h4
    exact h4
  have t0 : Tendsto (fun k : ℕ => (p : ℚ_[p]) ^ k) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one, .of_forall fun k => pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)⟩
  refine (hd.tendsto_slope_zero.comp t0).congr fun k => ?_
  simp [Algebra.smul_def]
theorem log_eigenvector_eq_smul (h2 : p ≠ 2) {Q : Type} [Group Q] {s : MulAut Q} {f : Q → ℂ_[p]} {β : ℂ_[p]} (e : f ∘ s = β • f) {n : ℕ} (hb : ‖β ^ p ^ n - 1‖ ≤ (p : ℝ)⁻¹) :
    lg s f = (((p : ℂ_[p]) ^ n)⁻¹ * padicLogNearOne (β ^ p ^ n)) • f := by
  have w N : f ∘ ⇑(s ^ N) = β ^ N • f := N.rec (by simp) fun N i => by rw [pow_succ, pow_succ, mul_smul, ← e]; exact congrArg (· ∘ s) i
  funext y
  refine Tendsto.limUnder_eq ((tendsto_add_atTop_iff_nat n).1 ?_)
  refine (((w2_lim h2 (padicLogNearOne (β ^ p ^ n))).const_mul ((p : ℂ_[p]) ^ n)⁻¹).mul_const (f y)).congr fun k => ?_
  have a := (HyperbolicCurves.padicLogNearOne_spec h2 (HyperbolicCurves.norm_pow_sub_one_le_and_padicLogNearOne_pow h2 hb (p ^ k)).1).2
  rw [(HyperbolicCurves.norm_pow_sub_one_le_and_padicLogNearOne_pow h2 hb (p ^ k)).2, ← pow_mul, ← pow_add] at a
  rw [show f ((s ^ p ^ (k + n)) y) = β ^ p ^ (k + n) * f y from congrFun (w _) y, add_comm k n, ← a]
  push_cast
  rw [pow_add, mul_inv]; ring
section
variable {Q : Type} [Group Q] {s : MulAut Q} {f : Q → ℂ_[p]} {Λ : ℂ_[p]} (h : ∀ c : ℂ_[p], lg s (c • f) = Λ • c • f) (S : List ℂ_[p])
include h
theorem w2_fold (c : ℂ_[p]) : S.foldr (fun β g => lg s g - β • g) (c • f) = ((S.map (Λ - ·)).prod * c) • f := by
  induction S with
  | nil => simp
  | cons β S ih => rw [List.foldr_cons, ih, h, List.map_cons, List.prod_cons, smul_smul, smul_smul, ← sub_smul]; congr 1; ring
theorem iterate_foldr_log_sub_smul_eigenvector (c : ℂ_[p]) (m : ℕ) : (fun l => S.foldr (fun β g => lg s g - β • g) l)^[m] (c • f) = ((S.map (Λ - ·)).prod ^ m * c) • f := by
  induction m generalizing c with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, w2_fold h, ih]; congr 1; ring
end
theorem w2_wt (h2 : p ≠ 2) {Q : Type} [Group Q] {s : MulAut Q} {l : Q → ℂ_[p]} {β : ℂ_[p]} (l0 : l ≠ 0) (e : l ∘ s = β • l) {n : ℕ} (hb : ‖β ^ p ^ n - 1‖ ≤ (p : ℝ)⁻¹) {S : List ℂ_[p]}
    (H : ∃ m, (fun l => S.foldr (fun β f => lg s f - β • f) l)^[m] l = 0) : ∃ μ ∈ S, β ^ p ^ n = exp ((p : ℂ_[p]) ^ n * μ) := by
  obtain ⟨m, H⟩ := H
  have h : ∀ c : ℂ_[p], lg s (c • l) = (((p : ℂ_[p]) ^ n)⁻¹ * padicLogNearOne (β ^ p ^ n)) • c • l := fun c => log_eigenvector_eq_smul h2 (show c • (l ∘ s) = _ by rw [e, smul_comm]) hb
  have := iterate_foldr_log_sub_smul_eigenvector h S 1 m
  rw [one_smul, H, mul_one] at this
  obtain ⟨μ, hμ, z⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 (eq_zero_of_pow_eq_zero ((smul_eq_zero.1 this.symm).resolve_right l0)))
  refine ⟨μ, hμ, ?_⟩
  rw [← sub_eq_zero.1 z, mul_inv_cancel_left₀ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)), (HyperbolicCurves.padicLogNearOne_spec h2 hb).2]
theorem norm_coeff_prod_X_sub_C_le_one (L : List ℂ_[p]) (h : ∀ a ∈ L, ‖a‖ ≤ 1) (i : ℕ) : ‖((L.map fun a => X - C a).prod).coeff i‖ ≤ 1 := by
  induction L generalizing i with
  | nil => simp only [List.map_nil, List.prod_nil, coeff_one]; split_ifs <;> simp
  | cons a L ih =>
    have ih := ih fun b m => h b (List.mem_cons_of_mem _ m)
    rw [List.map_cons, List.prod_cons, sub_mul, coeff_sub, coeff_C_mul, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg, norm_mul]; exact mul_le_one₀ (h a List.mem_cons_self) (norm_nonneg _) (ih i)))
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul]; exact ih i
theorem eval_prod_X_sub_C_eq_zero_of_mem {L : List ℂ_[p]} {a : ℂ_[p]} (h : a ∈ L) : ((L.map fun a => X - C a).prod).eval a = 0 := by
  rw [eval_list_prod]; exact List.prod_eq_zero (List.mem_map.2 ⟨X - C a, List.mem_map.2 ⟨a, h, rfl⟩, by simp⟩)
theorem w2_ev (h2 : p ≠ 2) (S : List ℂ_[p]) (c : ℂ_[p]) (h : ∀ μ ∈ S, ‖c * μ‖ ≤ (p : ℝ)⁻¹) :
    ‖(((S.map fun μ => exp (c * μ)).map fun a => X - C a).prod).eval 1‖ = ‖c‖ ^ S.length * (S.map (‖·‖)).prod := by
  induction S with
  | nil => simp
  | cons μ S ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, eval_mul, norm_mul, ih fun b m => h b (List.mem_cons_of_mem _ m), eval_sub, eval_X, eval_C, norm_sub_rev,
      exp_norm ex_holds₂ h2 (by simp) (h μ List.mem_cons_self), norm_mul, List.length_cons, List.map_cons, List.prod_cons]; ring
end ProPGrothendieck.SO.A.B
