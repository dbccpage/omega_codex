import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.LaurentSeries
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AnalyticGerms.TaylorExpansion
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype J] [DecidableEq J]

def retainedExponents (r : ℝ) : Set ℤ := {n | (n < 0 → 1 / 2 < r) ∧ (0 < n → r < 2)}

theorem mem_retainedExponents {r : ℝ} {n : ℤ} : n ∈ retainedExponents r ↔ (n < 0 → 1 / 2 < r) ∧ (0 < n → r < 2) := Iff.rfl

theorem eventually_retainedExponents_subset (r : ℝ) : ∀ᶠ s in 𝓝 r, retainedExponents r ⊆ retainedExponents s := by
  filter_upwards [eventually_imp_distrib_left.2 (lt_mem_nhds (b := r) (a := 1 / 2)), eventually_imp_distrib_left.2 (gt_mem_nhds (b := r) (a := 2))]
    with s a b n h using ⟨fun l => a (h.1 l), fun l => b (h.2 l)⟩

theorem retainedExponents_norm_eq {s t : ℂ_[p]} (h : ‖s - t‖ < 1 / 2) : retainedExponents ‖s‖ = retainedExponents ‖t‖ := by
  have a := IsUltrametricDist.norm_add_le_max (s - t) t
  have b := IsUltrametricDist.norm_add_le_max (t - s) s
  rw [sub_add_cancel] at a b; rw [norm_sub_rev] at b
  ext n; simp only [mem_retainedExponents]; grind

def mono (n : ℤ) (t : ℂ_[p]) : ℂ_[p] := (retainedExponents ‖t‖).indicator (t ^ ·) n

variable {n : ℤ} {t : ℂ_[p]}
theorem mono_eq (h : n ∈ retainedExponents ‖t‖) : mono n t = t ^ n := Set.indicator_of_mem h _
theorem mono_zero (h : n ∉ retainedExponents ‖t‖) : mono n t = 0 := Set.indicator_of_notMem h _
theorem ne_zero_or_nonneg_of_mem_fit (h : n ∈ retainedExponents ‖t‖) : t ≠ 0 ∨ 0 ≤ n := (lt_or_ge n 0).imp_left fun l => norm_pos_iff.1 (by linarith [h.1 l])

theorem norm_mono (n) (t : ℂ_[p]) : ‖mono n t‖ ≤ 2 ^ n.natAbs := by
  by_cases h : n ∈ retainedExponents ‖t‖
  swap; simp [mono_zero h]
  rw [mono_eq h]
  rcases n with (_ | n) | n
  · simp
  · rw [Int.ofNat_eq_natCast, zpow_natCast, norm_pow, Int.natAbs_natCast]; gcongr; exact (h.2 (by simp)).le
  · rw [zpow_negSucc, norm_inv, norm_pow, ← inv_pow, Int.natAbs_negSucc]; gcongr
    exact inv_le_of_inv_le₀ two_pos (by linarith [h.1 (Int.negSucc_lt_zero n)])

theorem hasDerivAt_mono (n) (h : ‖t‖ < 2) : HasDerivAt (mono n) ((n : ℂ_[p]) * mono (n - 1) t) t := by
  have e := (eventually_norm_sub_lt t one_half_pos).mono fun _ => retainedExponents_norm_eq
  by_cases k : n ∈ retainedExponents ‖t‖
  · refine ((hasDerivAt_zpow n t (ne_zero_or_nonneg_of_mem_fit k)).congr_of_eventuallyEq (e.mono fun s e => mono_eq (e ▸ k))).congr_deriv ?_
    by_cases z : n = 0
    · simp [z]
    rw [mono_eq ⟨fun _ => k.1 (by omega), fun _ => h⟩]
  · rw [mono_zero fun l => k ⟨fun _ => l.1 (by omega), fun _ => h⟩, mul_zero]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq (e.mono fun s e => mono_zero (e ▸ k))

theorem mono_mem {N : Set (I → ℂ_[p])} {f} (hf : f ∈ AnalyticGerms₂.alg N) (h : ∀ u ∈ N, n ∈ retainedExponents ‖f u‖) : (fun u => mono n (f u)) ∈ AnalyticGerms₂.alg N := by
  refine AnalyticGerms₂.of_eq (F := f ^ n) ?_ fun u m => (mono_eq (h u m)).symm
  rcases n with n | n
  · simpa using pow_mem hf n
  · rw [zpow_negSucc, ← inv_pow]; exact pow_mem (AnalyticGerms₂.inv hf one_half_pos fun u m => ((h u m).1 (Int.negSucc_lt_zero n)).le) _

def term (a : J → ℤ) (w : J → ℂ_[p]) : ℂ_[p] := ∏ j, mono (a j) (w j)
def total (c : TorusLaurentSeries p J) (w : J → ℂ_[p]) : ℂ_[p] := ∑' a, cf a c * term a w

theorem term_small (c : TorusLaurentSeries p J) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ a in cofinite, ∀ w, ‖cf a c * term a w‖ < ε := by
  obtain ⟨K, hK⟩ := c.bdd
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (K / ε) one_lt_two
  filter_upwards [(Fintype.piFinset fun _ : J => Finset.Icc (-m : ℤ) m).eventually_cofinite_notMem] with a ha w
  obtain ⟨j, hj⟩ := not_forall.1 (Fintype.mem_piFinset.not.1 ha)
  have h1 : m ≤ sz a := le_trans (by rw [Finset.mem_Icc] at hj; omega)
    (Finset.single_le_sum (f := fun j => (a j).natAbs) (by simp) (Finset.mem_univ j))
  have h2 : ‖term a w‖ ≤ 2 ^ sz a := by rw [term, norm_prod, sz, ← Finset.prod_pow_eq_pow_sum]; gcongr; exact norm_mono _ _
  refine (norm_mul_le_of_le le_rfl h2).trans_lt (lt_of_mul_lt_mul_right (a := 2 ^ sz a) ?_ (by positivity))
  rw [mul_assoc, ← mul_pow, show (2 * 2 : ℝ) = 4 by norm_num]
  exact (hK a).trans_lt ((div_lt_iff₀' hε).1 (hm.trans_le (pow_le_pow_right₀ one_le_two h1)))

theorem hasSum_total (c : TorusLaurentSeries p J) (w) : HasSum (fun a => cf a c * term a w) (total c w) :=
  (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| Metric.tendsto_nhds.2 fun _ h =>
    (term_small c h).mono fun _ h => by rw [dist_zero_right]; exact h w).hasSum

theorem total_near (c : TorusLaurentSeries p J) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ S in atTop, ∀ w, ‖total c w - ∑ a ∈ S, cf a c * term a w‖ ≤ ε := by
  filter_upwards [eventually_ge_atTop (eventually_cofinite.1 (term_small c hε)).toFinset] with S hS w
  rw [total, ← (hasSum_total c w).summable.sum_add_tsum_compl (s := S), add_sub_cancel_left]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hε.le fun a => not_lt.1 fun l =>
    a.2 (hS ((Set.Finite.mem_toFinset _).2 fun h => (h w).not_gt l))

section
variable {N : Set (I → ℂ_[p])} {W : (I → ℂ_[p]) → J → ℂ_[p]} {c : TorusLaurentSeries p J}
theorem part_mem (h : ∀ a, cf a c ≠ 0 → ∀ j, (fun u => mono (a j) (W u j)) ∈ AnalyticGerms₂.alg N) (S) :
    (fun u => ∑ a ∈ S, cf a c * term a (W u)) ∈ AnalyticGerms₂.alg N := by
  rw [← Finset.sum_fn]
  refine sum_mem fun a _ => ?_
  by_cases z : cf a c = 0
  · simpa [z] using AnalyticGerms₂.const (N := N) 0
  exact AnalyticGerms₂.of_eq (mul_mem (AnalyticGerms₂.const (cf a c)) (prod_mem (t := .univ) fun j _ => h a z j)) (by simp [term])

theorem total_mem (h : ∀ a, cf a c ≠ 0 → ∀ j, (fun u => mono (a j) (W u j)) ∈ AnalyticGerms₂.alg N) : (fun u => total c (W u)) ∈ AnalyticGerms₂.alg N :=
  AnalyticGerms₂.limit fun _ hε => let ⟨S, k⟩ := (total_near c hε).exists; ⟨_, part_mem h S, fun _ _ => k _⟩
end

theorem sat_ball (w : J → ℂ_[p]) : AnalyticGerms₂.Sat .univ (1 / 2) (Metric.ball w (1 / 2)) := ⟨one_half_pos, fun u m v h =>
  (dist_pi_lt_iff one_half_pos).2 fun j => (IsUltrametricDist.dist_triangle_max _ (u j) _).trans_lt
    (max_lt (by rw [dist_eq_norm]; exact h j (by simp)) ((dist_le_pi_dist u w j).trans_lt m))⟩

theorem mono_ball (w : J → ℂ_[p]) (n j) : (fun u => mono n (u j)) ∈ AnalyticGerms₂.alg (Metric.ball w (1 / 2)) := by
  have e (u) (m : u ∈ Metric.ball w (1 / 2)) : retainedExponents ‖u j‖ = retainedExponents ‖w j‖ := retainedExponents_norm_eq (by rw [← dist_eq_norm]; exact (dist_le_pi_dist u w j).trans_lt m)
  by_cases h : n ∈ retainedExponents ‖w j‖
  · exact mono_mem (AnalyticGerms₂.coord j fun u m => (norm_le_pi_norm u j).trans (norm_lt_of_mem_ball m).le) fun u m => e u m ▸ h
  · exact AnalyticGerms₂.of_eq (AnalyticGerms₂.const 0) fun u m => (mono_zero (e u m ▸ h)).symm

theorem total_ball (c : TorusLaurentSeries p J) (w) : total c ∈ AnalyticGerms₂.alg (Metric.ball w (1 / 2)) := total_mem (W := id) fun _ _ _ => mono_ball w _ _

theorem analytic_total (c : TorusLaurentSeries p J) (w) : AnalyticAt ℂ_[p] (total c) w := by
  obtain ⟨G, hG, e⟩ := (sat_ball w).isCyl (total_ball c w)
  refine ((hG _).comp (AnalyticAt.pi fun j : (Finset.univ : Finset J) =>
    (ContinuousLinearMap.proj (R := ℂ_[p]) (φ := fun _ : J => ℂ_[p]) j.1).analyticAt w)).congr ?_
  filter_upwards [Metric.ball_mem_nhds w one_half_pos] with u m using (e u).symm.trans (Set.indicator_of_mem m _)

theorem fderiv_total (c : TorusLaurentSeries p J) {w : J → ℂ_[p]} {j} (h : ‖w j‖ < 2) : fderiv ℂ_[p] (total c) w (Pi.single j 1) = total (der j c) w := by
  have d1 (a : J → ℤ) : HasDerivAt (fun t : ℂ_[p] => term a (w + t • Pi.single j 1)) ((a j : ℂ_[p]) * term (a - Pi.single j 1) w) 0 := by
    refine (((HasDerivAt.comp_const_add (w j) 0 (hasDerivAt_mono (a j) (by simpa))).mul_const (∏ i ∈ {j}ᶜ, mono (a i) (w i))).congr_of_eventuallyEq
      (.of_forall fun t => ?_)).congr_deriv (.symm ?_)
    · beta_reduce; rw [term, Fintype.prod_eq_mul_prod_compl j]
      exact congrArg₂ _ (by simp) (Finset.prod_congr rfl (by simp +contextual))
    · rw [term, Fintype.prod_eq_mul_prod_compl j, ← mul_assoc]
      exact congrArg₂ _ (by simp) (Finset.prod_congr rfl (by simp +contextual))
  rw [← (analytic_total c w).differentiableAt.lineDeriv_eq_fderiv]
  refine HasSum.unique (L := .unconditional _) (f := fun a => cf a c * (a j * term (a - Pi.single j 1) w)) ?_ ?_
  · refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
    obtain ⟨d, d0, hd⟩ := (sat_ball w).der_near (Pi.single j 1) hε
    filter_upwards [total_near c d0] with S hS
    rw [mem_closedBall_iff_norm', ← (HasDerivAt.fun_sum fun a _ => (d1 a).const_mul (cf a c)).deriv]
    exact hd _ (total_ball c w) _ (part_mem (W := id) (c := c) (fun _ _ _ => mono_ball w _ _) S) (fun u _ => hS u) w (by simp)
  · rw [← (Equiv.addRight (Pi.single j 1 : J → ℤ)).hasSum_iff]
    exact (hasSum_total _ w).congr_fun fun a => by simp; ring

theorem total_shift {c : TorusLaurentSeries p J} {w : J → ℂ_[p]} {j} {k : ℤ} (hk : w j ≠ 0 ∨ 0 ≤ k)
    (h : c ∈ sup p j {n | n ∈ retainedExponents ‖w j‖ ∧ n + k ∈ retainedExponents ‖w j‖}) : total (shift (Pi.single j k) c) w = w j ^ k * total c w := by
  refine (hasSum_total _ w).unique ((Equiv.addRight (Pi.single j k : J → ℤ)).hasSum_iff.1 (((hasSum_total c w).mul_left _).congr_fun fun a => ?_))
  simp only [comp_apply, Equiv.coe_addRight, laurentCoeff_shift, add_sub_cancel_right]
  by_cases z : cf a c = 0
  · simp [z]
  obtain ⟨h1, h2⟩ := not_imp_comm.1 (h a) z
  rw [mul_left_comm, term, term, Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j, ← mul_assoc (_ ^ k)]
  refine congrArg _ (congrArg₂ _ ?_ (Finset.prod_congr rfl (by simp +contextual)))
  rw [Pi.add_apply, Pi.single_eq_same, mono_eq h1, mono_eq h2, mul_comm, zpow_add']
  exact hk.elim .inl fun _ => (ne_zero_or_nonneg_of_mem_fit h1).imp_right (by omega)

variable (W : J → CylinderFunction ℂ_[p] I)

def sumAt : TorusLaurentSeries p J →ₗ[ℂ_[p]] CylinderFunction ℂ_[p] I where
  toFun c := .mk (fun u => total c (W · u)) (by
    classical
    choose s hs using fun j => (W j).isCyl
    choose G hG e using fun j => (hs j).rename id (t := Finset.univ.biUnion s) fun i h => Finset.mem_biUnion.2 ⟨j, by simp, h⟩
    exact ⟨_, _, fun v => (analytic_total c _).comp (.pi fun j => hG j v), fun u => congrArg (total c) (funext (e · u))⟩)
  map_add' c d := CylinderFunction.ext fun u => (hasSum_total _ _).unique (by simpa [add_mul] using (hasSum_total c _).add (hasSum_total d _))
  map_smul' t c := CylinderFunction.ext fun u => (hasSum_total _ _).unique (by simpa [mul_assoc] using (hasSum_total c _).mul_left t)

theorem sumAt_apply (c u) : sumAt W c u = total c (W · u) := rfl

theorem partialDeriv_sumAt (c i) {u} (h : ∀ j, ‖W j u‖ < 2) : CylinderFunction.pd i (sumAt W c) u = ∑ j, CylinderFunction.pd i (W j) u * sumAt W (der j c) u := by
  classical
  rw [(CylinderFunction.hasDerivAt_partialDeriv i (sumAt W c) u).unique ((analytic_total c _).differentiableAt.hasFDerivAt.comp_hasDerivAt (u i)
    (hasDerivAt_pi.2 fun j => CylinderFunction.hasDerivAt_partialDeriv i (W j) u)), update_eq_self, pi_eq_sum_univ' fun j => CylinderFunction.pd i (W j) u, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, fderiv_total c (h j)]; rfl

theorem sumAt_mem {l : Filter (I → ℂ_[p])} (hW : ∀ j, ⇑(W j) ∈ AnalyticGerms₂.germs l) {r : J → ℝ} (hr : ∀ j, Tendsto (‖W j ·‖) l (𝓝 (r j))) {c}
    (h : ∀ j, c ∈ sup p j (retainedExponents (r j))) : ⇑(sumAt W c) ∈ AnalyticGerms₂.germs l :=
  ((eventually_all.2 hW).and (eventually_all.2 fun j => (hr j).eventually (eventually_retainedExponents_subset _)).smallSets).mono fun _ k =>
    total_mem fun a z j => mono_mem (k.1 j) fun u m => k.2 u m j (not_imp_comm.1 (h j a) z)

end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
