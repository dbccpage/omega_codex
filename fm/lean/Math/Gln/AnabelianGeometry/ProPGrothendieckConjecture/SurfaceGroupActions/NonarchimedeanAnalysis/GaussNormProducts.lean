import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical

section
variable {C : Type} [NormedField C]

theorem prod_max_norm_sub_nonneg (s : Multiset C) (a : C) (ρ : ℝ) :
    0 ≤ (s.map fun z => max ρ ‖a - z‖).prod :=
  Multiset.prod_map_nonneg fun _ _ => le_max_of_le_right (norm_nonneg _)

theorem prod_max_norm_sub_pos (s : Multiset C) (a : C) {ρ : ℝ} (h : 0 < ρ) :
    0 < (s.map fun z => max ρ ‖a - z‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact mul_pos (lt_max_of_lt_left h) ih

theorem polyGaussNorm_nonneg (f : C[X]) (a : C) (ρ : ℝ) : 0 ≤ gp f a ρ :=
  mul_nonneg (norm_nonneg _) (prod_max_norm_sub_nonneg _ _ _)

theorem polyGaussNorm_pos {f : C[X]} (hf : f ≠ 0) (a : C) {ρ : ℝ} (h : 0 < ρ) : 0 < gp f a ρ :=
  mul_pos (norm_pos_iff.2 (leadingCoeff_ne_zero.2 hf)) (prod_max_norm_sub_pos _ _ h)

theorem polynomial_gaussNorm_zero (a : C) (ρ : ℝ) : gp (0 : C[X]) a ρ = 0 := by simp [gp]

theorem polynomial_gaussNorm_one (a : C) (ρ : ℝ) : gp (1 : C[X]) a ρ = 1 := by simp [gp]

theorem polyGaussNorm_C (b a : C) (ρ : ℝ) : gp (Polynomial.C b) a ρ = ‖b‖ := by simp [gp]

theorem polyGaussNorm_neg (f : C[X]) (a : C) (ρ : ℝ) : gp (-f) a ρ = gp f a ρ := by simp [gp]

theorem polyGaussNorm_X_sub_C (z a : C) (ρ : ℝ) : gp (X - Polynomial.C z) a ρ = max ρ ‖a - z‖ := by simp [gp]

theorem polynomial_gaussNorm_mul (f g : C[X]) (a : C) (ρ : ℝ) : gp (f * g) a ρ = gp f a ρ * gp g a ρ := by
  by_cases h : f * g = 0
  · rw [h]; rcases mul_eq_zero.1 h with h | h <;> simp [h, polynomial_gaussNorm_zero]
  · simp only [gp, roots_mul h, leadingCoeff_mul, norm_mul, Multiset.map_add, Multiset.prod_add]
    ring

theorem continuous_polyGaussNorm (f : C[X]) (a : C) : Continuous (gp f a) :=
  continuous_const.mul (continuous_multiset_prod _ fun _ _ => continuous_id.max continuous_const)

theorem prod_max_norm_sub_mul_pow_le (s : Multiset C) (a : C) {σ ρ : ℝ} (h0 : 0 < σ) (h : σ ≤ ρ) :
    (s.map fun z => max σ ‖a - z‖).prod * (ρ / σ) ^ (s.filter (· ∈ closedBall a σ)).card ≤
      (s.map fun z => max ρ ‖a - z‖).prod := by
  have hq : 0 ≤ ρ / σ := div_nonneg (h0.le.trans h) h0.le
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hn := mul_nonneg (prod_max_norm_sub_nonneg s a σ) (pow_nonneg hq (s.filter (· ∈ closedBall a σ)).card)
    by_cases hz : z ∈ closedBall a σ
    · rw [Multiset.filter_cons_of_pos _ hz, Multiset.card_cons, pow_succ]
      rw [mem_closedBall, dist_comm, dist_eq_norm] at hz
      rw [max_eq_left hz, max_eq_left (hz.trans h)]
      calc _ = ρ * ((s.map fun z => max σ ‖a - z‖).prod * (ρ / σ) ^ (s.filter (· ∈ closedBall a σ)).card) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left ih (h0.le.trans h)
    · rw [Multiset.filter_cons_of_neg _ hz, mul_assoc]
      exact mul_le_mul (max_le_max_right _ h) ih hn (le_max_of_le_right (norm_nonneg _))

theorem prod_max_norm_sub_le_mul_pow (s : Multiset C) (a : C) {σ ρ : ℝ} (h0 : 0 < σ) (h : σ ≤ ρ) :
    (s.map fun z => max ρ ‖a - z‖).prod ≤
      (s.map fun z => max σ ‖a - z‖).prod * (ρ / σ) ^ (s.filter (· ∈ ball a ρ)).card := by
  have hq : 0 ≤ ρ / σ := div_nonneg (h0.le.trans h) h0.le
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hn := mul_nonneg (prod_max_norm_sub_nonneg s a σ) (pow_nonneg hq (s.filter (· ∈ ball a ρ)).card)
    by_cases hz : z ∈ ball a ρ
    · rw [Multiset.filter_cons_of_pos _ hz, Multiset.card_cons, pow_succ]
      rw [mem_ball, dist_comm, dist_eq_norm] at hz
      rw [max_eq_left hz.le]
      calc _ ≤ ρ * ((s.map fun z => max σ ‖a - z‖).prod * (ρ / σ) ^ (s.filter (· ∈ ball a ρ)).card) :=
            mul_le_mul_of_nonneg_left ih (h0.le.trans h)
        _ = σ * (((s.map fun z => max σ ‖a - z‖).prod * (ρ / σ) ^ (s.filter (· ∈ ball a ρ)).card) * (ρ / σ)) := by
            field_simp
        _ ≤ max σ ‖a - z‖ * (((s.map fun z => max σ ‖a - z‖).prod * (ρ / σ) ^ (s.filter (· ∈ ball a ρ)).card) * (ρ / σ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hn hq)
        _ = _ := by ring
    · rw [Multiset.filter_cons_of_neg _ hz, mul_assoc]
      rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at hz
      rw [max_eq_right hz, max_eq_right (h.trans hz)]
      exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)

theorem polyGaussNorm_mul_pow_le (f : C[X]) (a : C) {σ ρ : ℝ} (h0 : 0 < σ) (h : σ ≤ ρ) :
    gp f a σ * (ρ / σ) ^ (f.roots.filter (· ∈ closedBall a σ)).card ≤ gp f a ρ := by
  rw [gp, gp, mul_assoc]
  exact mul_le_mul_of_nonneg_left (prod_max_norm_sub_mul_pow_le _ a h0 h) (norm_nonneg _)

theorem polyGaussNorm_le_mul_pow (f : C[X]) (a : C) {σ ρ : ℝ} (h0 : 0 < σ) (h : σ ≤ ρ) :
    gp f a ρ ≤ gp f a σ * (ρ / σ) ^ (f.roots.filter (· ∈ ball a ρ)).card := by
  rw [gp, gp, mul_assoc]
  exact mul_le_mul_of_nonneg_left (prod_max_norm_sub_le_mul_pow _ a h0 h) (norm_nonneg _)

theorem roots_filter_ball_eq_closedBall {f : C[X]} {a : C} {σ ρ : ℝ} (h : σ < ρ)
    (hf : ∀ z ∈ f.roots, z ∉ ball a ρ \ closedBall a σ) :
    f.roots.filter (· ∈ ball a ρ) = f.roots.filter (· ∈ closedBall a σ) :=
  Multiset.filter_congr fun z hz =>
    ⟨fun h1 => by_contra fun h2 => hf z hz ⟨h1, h2⟩, fun h1 => closedBall_subset_ball h h1⟩

theorem polyGaussNorm_annulus_eq {f : C[X]} {a : C} {σ ρ : ℝ} (h0 : 0 < σ) (h : σ < ρ)
    (hf : ∀ z ∈ f.roots, z ∉ ball a ρ \ closedBall a σ) :
    gp f a ρ = gp f a σ * (ρ / σ) ^ (f.roots.filter (· ∈ closedBall a σ)).card :=
  le_antisymm (roots_filter_ball_eq_closedBall h hf ▸ polyGaussNorm_le_mul_pow f a h0 h.le) (polyGaussNorm_mul_pow_le f a h0 h.le)

theorem norm_eval_eq_leadingCoeff_mul_prod_roots [IsAlgClosed C] (f : C[X]) (t : C) :
    ‖f.eval t‖ = ‖f.leadingCoeff‖ * (f.roots.map fun z => ‖t - z‖).prod := by
  rw [(IsAlgClosed.splits f).eval_eq_prod_roots, norm_mul]
  congr 1
  induction f.roots using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

variable [IsUltrametricDist C]

theorem norm_sub_le_max_norm_sub (x y z : C) : ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle_max x y z

theorem max_norm_sub_eq_of_norm_sub_le {a b : C} {ρ : ℝ} (h : ‖b - a‖ ≤ ρ) (z : C) : max ρ ‖b - z‖ = max ρ ‖a - z‖ := by
  have h1 := norm_sub_le_max_norm_sub b a z
  have h2 := norm_sub_le_max_norm_sub a b z
  rw [norm_sub_rev a b] at h2
  apply le_antisymm
  · exact max_le (le_max_left _ _) (h1.trans (max_le_max_right _ h))
  · exact max_le (le_max_left _ _) (h2.trans (max_le_max_right _ h))

theorem polyGaussNorm_center_congr (f : C[X]) {a b : C} {ρ : ℝ} (h : ‖b - a‖ ≤ ρ) : gp f b ρ = gp f a ρ := by
  simp only [gp, max_norm_sub_eq_of_norm_sub_le h]

theorem isOpen_Ci_of_ne_zero (a : C) {c : C} (hc : c ≠ 0) (F : Finset C) : IsOpen (DiscLessResidueDiscs a c F) := by
  have : DiscLessResidueDiscs a c F = closedBall a ‖c‖ ∩ ⋂ f ∈ F, (ball f ‖c‖)ᶜ := by
    ext t; simp [DiscLessResidueDiscs, dist_eq_norm]
  rw [this]
  exact (IsUltrametricDist.isOpen_closedBall a (norm_ne_zero_iff.2 hc)).inter
    (isOpen_biInter_finset fun f _ => (IsUltrametricDist.isClosed_ball f _).isOpen_compl)

variable [IsAlgClosed C]

theorem norm_eval_le_polyGaussNorm (f : C[X]) {a t : C} {ρ : ℝ} (h : ‖t - a‖ ≤ ρ) : ‖f.eval t‖ ≤ gp f a ρ := by
  rw [← polyGaussNorm_center_congr f h, norm_eval_eq_leadingCoeff_mul_prod_roots, gp]
  exact mul_le_mul_of_nonneg_left
    (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) fun _ _ => le_max_right _ _) (norm_nonneg _)

theorem norm_eval_eq_polyGaussNorm (f : C[X]) {a t : C} {ρ : ℝ} (h : ‖t - a‖ ≤ ρ) (hz : ∀ z ∈ f.roots, ρ ≤ ‖t - z‖) :
    ‖f.eval t‖ = gp f a ρ := by
  rw [← polyGaussNorm_center_congr f h, norm_eval_eq_leadingCoeff_mul_prod_roots, gp]
  congr 2
  exact Multiset.map_congr rfl fun z h => (max_eq_right (hz z h)).symm

theorem nonempty_Ci_of_ne_zero (a : C) {c : C} (hc : c ≠ 0) (F : Finset C) : (DiscLessResidueDiscs a c F).Nonempty := by
  have hc' := norm_pos_iff.2 hc
  set G : Finset C := insert a (F.filter fun f => ‖a - f‖ ≤ ‖c‖) with hG
  have hGa : ∀ f ∈ G, ‖a - f‖ ≤ ‖c‖ := by
    intro f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · simp
    · exact (Finset.mem_filter.1 hf).2
  have hne : G.Nonempty := Finset.insert_nonempty _ _
  have hd : (∏ f ∈ G, (X - Polynomial.C f) - Polynomial.C (∏ _f ∈ G, c)).degree ≠ 0 := by
    have h1 : 0 < (∏ f ∈ G, (X - Polynomial.C f)).natDegree := by
      rw [natDegree_finsetProd_X_sub_C_eq_card]; exact hne.card_pos
    rw [degree_sub_C (natDegree_pos_iff_degree_pos.1 h1)]
    exact (natDegree_pos_iff_degree_pos.1 h1).ne'
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hd
  have he : ∏ f ∈ G, ‖t - f‖ = ∏ _f ∈ G, ‖c‖ := by
    rw [← norm_prod, ← norm_prod]
    congr 1
    simpa [IsRoot, eval_prod, sub_eq_zero] using ht
  have hta : ‖t - a‖ ≤ ‖c‖ := by
    by_contra hn
    rw [not_le] at hn
    refine (Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => hc') (fun f hf => ?_) hne).ne' he
    have := norm_sub_le_max_norm_sub t f a
    rw [norm_sub_rev f a] at this
    by_contra h2
    exact hn.not_ge (this.trans (max_le (not_lt.1 h2) (hGa f hf)))
  refine ⟨t, hta, fun f hf => ?_⟩
  by_contra hn
  rw [not_le] at hn
  have hfa : ‖a - f‖ ≤ ‖c‖ := (norm_sub_le_max_norm_sub a t f).trans (max_le (norm_sub_rev t a ▸ hta) hn.le)
  have hfG : f ∈ G := Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hf, hfa⟩)
  have hpos : ∀ g ∈ G, 0 < ‖t - g‖ := fun g hg => lt_of_le_of_ne (norm_nonneg _) fun h0 =>
    (Finset.prod_pos fun _ _ => hc').ne' (he ▸ Finset.prod_eq_zero hg h0.symm)
  exact (Finset.prod_lt_prod₀ hpos (fun g hg => (norm_sub_le_max_norm_sub t a g).trans (max_le hta (hGa g hg)))
    ⟨f, hfG, hn⟩).ne he

end
end ProPGrothendieck.SurfaceActionLimitTower.A
