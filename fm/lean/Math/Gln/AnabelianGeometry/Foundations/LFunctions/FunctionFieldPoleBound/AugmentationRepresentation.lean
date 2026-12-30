import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.PureRoots
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.PurityGeneralLinear.AugmentationRepresentation
open HE FunctionFieldLanglands
theorem small {q : ℝ} (hq : 0 < q) (B : Multiset ℂ) (h : ∀ b ∈ B, ‖b‖ < q) : Tendsto (fun n => ‖psm B n‖ / q ^ n) atTop (𝓝 0) := by
  have := (tendsto_multiset_sum (f := fun (b : ℂ) (n : ℕ) => (b / q) ^ n) (a := fun _ => 0) (x := atTop) B fun b hb =>
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hq.le, div_lt_one hq]; exact h b hb)).norm
  simpa [div_pow, Multiset.sum_map_div, abs_of_pos hq, psm] using this
theorem bd {c : ℝ} (B : Multiset ℂ) (h : ∀ b ∈ B, ‖b‖ ≤ c) (n : ℕ) : ‖psm B n‖ ≤ B.card * c ^ n := by
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (c ^ n) ?_).trans_eq (by simp))
  simp only [Multiset.forall_mem_map_iff, norm_pow]
  exact fun b hb => pow_le_pow_left₀ (norm_nonneg _) (h b hb) n
theorem pole {q : ℝ} (hq : 0 < q) {P B P' B' : Multiset ℂ} {d : ℕ} (hP : ∀ b ∈ P, ‖b‖ = q) (hB : ∀ b ∈ B, ‖b‖ < q) (hP' : ∀ b ∈ P', ‖b‖ = q) (hB' : ∀ b ∈ B', ‖b‖ < q)
    (h : ∀ n, 1 ≤ n → ‖psm P n - psm B n‖ ≤ d * ‖psm P' n - psm B' n‖) : P.card ≤ d * P'.card := by
  by_contra k
  obtain ⟨c, c1, c2⟩ := exists_between (show (d * P'.card : ℝ) < P.card by exact_mod_cast not_le.1 k)
  let u : ℂ → Circle := fun z => Circle.exp z.arg
  let F : (ℂ → Circle) → ℝ := fun g => ‖(P.map fun z => (g z : ℂ)).sum‖
  have cF : Continuous F := (continuous_multiset_sum _ fun z _ => by fun_prop).norm
  have f1 := (mapClusterPt_one_atTop_pow u).frequently (p := fun g => c < F g) (cF.continuousAt.eventually (lt_mem_nhds (by simpa [F] using c2)))
  have t := ((((small hq B' hB').const_add (P'.card : ℝ)).const_mul (d : ℝ)).add (small hq B hB)).eventually (gt_mem_nhds (a := c) (by simpa using c1))
  obtain ⟨n, a, b, hn⟩ := (f1.and_eventually (t.and (eventually_ge_atTop 1))).exists
  have q0 := pow_pos hq n
  have e : ‖psm P n‖ = q ^ n * F (u ^ n) := by
    have : psm P n = (q : ℂ) ^ n * (P.map fun z => ((u ^ n) z : ℂ)).sum := by
      rw [psm, ← Multiset.sum_map_mul_left]
      refine congrArg _ (Multiset.map_congr rfl fun z hz => ?_)
      rw [Pi.pow_apply, Circle.coe_pow, ← mul_pow, Circle.coe_exp, ← hP z hz, Complex.norm_mul_exp_arg_mul_I]
    rw [this, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq.le]
  have i1 := norm_sub_norm_le (psm P n) (psm B n)
  have i2 := mul_le_mul_of_nonneg_left ((norm_sub_le _ (psm B' n)).trans (add_le_add_left (bd P' (fun b hb => (hP' b hb).le) n) _)) (Nat.cast_nonneg d)
  have i3 := mul_lt_mul_of_pos_left (b.trans a) q0
  have i4 := h n hn
  rw [← e] at i3
  field_simp at i3
  nlinarith
section
variable {Q R : Type} [Group Q] [Fintype Q] [DecidableEq Q] [CommRing R]
theorem sm (f : Q → R) (h : f 1 = 0) : ∑ x : {x : Q // x ≠ 1}, f x = ∑ x, f x := by
  rw [Fintype.sum_eq_add_sum_subtype_ne f 1, h, zero_add]
variable (Q R) in
def au : Q →* Matrix {x : Q // x ≠ 1} {x : Q // x ≠ 1} R where
  toFun g := Matrix.of fun y x => (if y.1 = g * x.1 then 1 else 0) - if y.1 = g then 1 else 0
  map_one' := by ext y x; simp [Matrix.one_apply, y.2, Subtype.ext_iff]
  map_mul' h g := by
    ext z x
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [sm (fun y => ((if z.1 = h * y then 1 else 0) - if z.1 = h then (1 : R) else 0) * ((if y = g * x.1 then 1 else 0) - if y = g then 1 else 0)) (by simp)]
    simp [mul_sub, mul_assoc]
theorem trace_augmentation (g : Q) : (au Q R g).trace = (if g = 1 then (Fintype.card Q : R) else 0) - 1 := by
  refine (sm (fun y => (if y = g * y then (1 : R) else 0) - if y = g then 1 else 0) (by simp)).trans ?_
  by_cases h : g = 1 <;> simp [h]
end
theorem aug {K : Type} [Field K] (l : ℕ) [Fact l.Prime] (N : Subgroup (GK K)) [N.Normal] [N.FiniteIndex] (ho : IsOpen (N : Set (GK K))) :
    ∃ (d : ℕ) (W : Gal K l d), (∀ g ∈ N, W.ρ g = 1) ∧ ∀ g, (W.ρ g).val.trace = (if g ∈ N then (N.index : LadicAlgebraicClosure₂ l) else 0) - 1 := by
  have := Fintype.ofFinite (GK K ⧸ N)
  have := QuotientGroup.discreteTopology ho
  let e := Fintype.equivFin {x : GK K ⧸ N // x ≠ 1}
  let M := (Matrix.reindexAlgEquiv (LadicAlgebraicClosure₂ l) (LadicAlgebraicClosure₂ l) e).toMonoidHom.comp (au (GK K ⧸ N) (LadicAlgebraicClosure₂ l))
  refine ⟨_, ⟨M.toHomUnits.comp (QuotientGroup.mk' N), (continuous_of_discreteTopology (f := M)).comp QuotientGroup.continuous_mk, ⊥, inferInstance, fun g i j => ?_⟩,
    fun g hg => ?_, fun g => ?_⟩
  · exact sub_mem (ite_mem.2 ⟨fun _ => one_mem _, fun _ => zero_mem _⟩) (ite_mem.2 ⟨fun _ => one_mem _, fun _ => zero_mem _⟩)
  · exact (congrArg M.toHomUnits ((QuotientGroup.eq_one_iff g).2 hg)).trans (map_one _)
  · refine (e.symm.sum_comp fun a => au (GK K ⧸ N) (LadicAlgebraicClosure₂ l) g a a).trans ((trace_augmentation _).trans ?_)
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    simp only [QuotientGroup.eq_one_iff]
end PadicSections.G.PurityGeneralLinear.AugmentationRepresentation
