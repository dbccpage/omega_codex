import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.FinitelyManyValues
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}

open scoped algebraAdjoinAdjoin in
theorem exists_finite_points_near_values_atEveryPrime (gl : ChartCoverGluingAtEveryPrime) (p2 : 2 ≤ p) {t : X.Ω} {B n} {c : Fin n → AnnulusChart X} (co : ChartsCoverLine t B c) {f : Fin n → X.Ω} {δ : ℝ} (z : 0 ≤ δ) (b : ∀ i, (c i).Bd (f i) 1)
    (h : ∀ i j, ∀ V ∈ (c i).Y0 ∩ (c j).Y0, ‖X.ev V (f i) - X.ev V (f j)‖ ≤ δ) {j W} (w : W ∈ (c j).Y0) :
    ∃ (ι : Type) (_ : Fintype ι) (y : ι → Qb p), ∀ i, ∀ V ∈ (c i).Y0, ‖∏ k, (X.ev V (f i) - y k)‖ ≤ δ := by
  have ht := co.2.2.1
  have := isGalois_adjoin_transcendental ht
  obtain ⟨ι, _, g, o, γ, g1, -, -, -, gp⟩ := galois_exists_primitive_element_conjugates_perm (Algebra.adjoin (Qb p) {t}) (Qb p)⟮t⟯ X.Ω (Set.finite_range f)
  choose s hs es using fun i => exists_mem_pointwiseFixer_eq_algEquiv (g i)
  have so : s o = 1 := AlgEquiv.ext fun x => by rw [es, g1]; rfl
  have y0 : ∀ i k, ∀ V ∈ (c i).Y0, (s k)⁻¹ • V ∈ (c i).Y0 := fun i k V v => smul_mem_Y0_of_mem_G (pointwiseFixer_le_chartGroup co i (inv_mem (hs k))) v
  refine ⟨ι, inferInstance, fun k => X.ev ((s k)⁻¹ • W) (f j), fun i V v => ?_⟩
  generalize e : X.ev V (f i) = a
  have a1 : ‖a‖ ≤ 1 := e ▸ (b i V (Y0_subset_Y v)).2
  have val : ∀ i, ∀ V ∈ (c i).Y0, ∏ k, (X.c a - s k (f i)) ∈ V ∧ X.ev V (∏ k, (X.c a - s k (f i))) = ∏ k, (a - X.ev ((s k)⁻¹ • V) (f i)) := fun i V v => by
    have r : ∀ k, s k (f i) ∈ V := fun k => (Bd_apply_of_mem_G (pointwiseFixer_le_chartGroup co i (hs k)) (b i) V (Y0_subset_Y v)).1
    have m : ∀ k ∈ Finset.univ, X.c a - s k (f i) ∈ V := fun k _ => sub_mem (c_mem_valuationSubring v.1 a) (r k)
    refine ⟨prod_mem m, (place_ev_prod v.1 _ _ m).trans (Finset.prod_congr rfl fun k _ => ?_)⟩
    have u := y0 i k V v
    rw [place_ev_sub v.1 (c_mem_valuationSubring v.1 a) (r k), placeValue_const v.1, ← ev_smul_apply_of_fixes_c u.1 (mem_Fx_insert_Cs_iff.1 (hs k)).2 (b i _ (Y0_subset_Y u)).1, smul_inv_smul]
  have le : ∀ i, ∀ V ∈ (c i).Y0, ∀ k, ‖a - X.ev ((s k)⁻¹ • V) (f i)‖ ≤ 1 := fun i V v k => padic_norm_sub_le_of_le a1 (b i _ (Y0_subset_Y (y0 i k V v))).2
  obtain ⟨q, d, hq⟩ := gl p X p2 t B n c (fun i => ∏ k, (X.c a - s k (f i))) 0 δ 1 co (fun i => ⟨(mem_adjoin_iff_fixed ht).2 fun u hu => by
      obtain ⟨σ, hσ⟩ := mem_pointwiseFixer_iff_exists_algEquiv.1 hu
      obtain ⟨e, he⟩ := gp σ
      rw [map_prod]
      refine Fintype.prod_equiv e _ _ fun k => ?_
      rw [map_sub, (mem_Fx_insert_Cs_iff.1 hu).2, ← hσ, es, es, he k _ (subset_adjoin _ _ ⟨i, rfl⟩)], fun V v => ⟨(val i V v).1, by
      rw [(val i V v).2, pow_zero, mul_one]; exact norm_prod_le_one₂ _ (le i V v)⟩⟩) z fun i j V v => by
    rw [(val i V v.1).2, (val j V v.2).2]
    exact norm_prod_sub_prod_le₃ _ z (le i V v.1) (le j V v.2) fun k => by
      rw [sub_sub_sub_cancel_left]; exact h j i _ ⟨y0 j k V v.2, y0 i k V v.1⟩
  have k := padic_norm_sub_le_of_le (hq i V v) (hq j W w)
  rwa [eq_C_of_natDegree_le_zero d, eval_C, eval_C, sub_sub_sub_cancel_left, (val i V v).2, (val j W w).2,
    Finset.prod_eq_zero (f := fun k => a - X.ev ((s k)⁻¹ • V) (f i)) (Finset.mem_univ o) (by rw [so, inv_one, one_smul, e, sub_self]), sub_zero] at k

theorem norm_eval_lt_one_transfer_key_atEveryPrime (gl : ChartCoverGluingAtEveryPrime) (s2 : S2AtEveryPrime) (p2 : 2 ≤ p) {t : X.Ω} {B n} {c : Fin n → AnnulusChart X} (co : ChartsCoverLine t B c) {f : Fin n → X.Ω} {δ : ℝ} (z : 0 ≤ δ) (d : δ < 1) (b : ∀ i, (c i).Bd (f i) 1)
    (h : ∀ i j, ∀ V ∈ (c i).Y0 ∩ (c j).Y0, ‖X.ev V (f i) - X.ev V (f j)‖ ≤ δ) {i V j W} (v : V ∈ (c i).Y0) (w : W ∈ (c j).Y0) (l : ‖X.ev W (f j)‖ < 1) : ‖X.ev V (f i)‖ < 1 := by
  classical
  obtain ⟨ι, _, y, hy⟩ := exists_finite_points_near_values_atEveryPrime gl p2 co z b h w
  have sub : ∀ i, (c i).Y0 ⊆ X.PP t Bᶜ := fun i => co.2.2.2.1 ▸ Set.subset_iUnion (fun i => (c i).Y0) i
  have ff : ∀ i, ∀ V ∈ (c i).Y0, (∃ k, V ∈ (c k).Y0 ∧ ‖X.ev V (f k)‖ < 1) ↔ ‖X.ev V (f i)‖ < 1 := fun i V v =>
    ⟨fun ⟨k, u, l⟩ => norm_lt_one_of_norm_sub_le d (h k i V ⟨u, v⟩) l, fun l => ⟨i, v, l⟩⟩
  have := s2 p X p2 t B n c (fun V => if ∃ k, V ∈ (c k).Y0 ∧ ‖X.ev V (f k)‖ < 1 then 1 else 0) _ co (Set.finite_range f) (fun V => by split_ifs <;> simp) (fun i η e => by
    obtain ⟨P, hP⟩ := exists_polynomial_approx_ball_indicator y d e
    refine ⟨aeval (f i) P, adjoin.mono _ _ _ (Set.singleton_subset_iff.2 (Set.mem_range_self i)) (algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ _)), ⟨1, fun V v =>
      ⟨(aeval_mem_and_ev_aeval v.1 (b i V v).1 P).1, by rw [(aeval_mem_and_ev_aeval v.1 (b i V v).1 P).2]; exact (hP _ (b i V v).2).1⟩⟩, fun V v => ?_⟩
    have u := b i V (Y0_subset_Y v)
    have k := (hP _ u.2).2 (hy i V v)
    simp only [ff i V v, (aeval_mem_and_ev_aeval v.1 u.1 P).2]
    split_ifs with r
    · rw [← UniformSpace.Completion.coe_one, ← UniformSpace.Completion.coe_sub, PadicComplex.norm_extends]; exact k.1 r
    · rw [zero_sub, norm_neg, PadicComplex.norm_extends]; exact k.2 r) V (sub i v) W (sub j w)
  simpa [ff i V v, ff j W w, l] using this

theorem s1_of_ev_gm_gl0_s2_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → MaximumPrinciple₂AtEveryPrime → ChartCoverGluingAtEveryPrime → S2AtEveryPrime → S1AtEveryPrime := by
  intro _ gm gl s2 p _ X p2 t B n c φ η co ap V v W w
  choose f bd ap using ap
  choose M bd using bd
  rw [← co.2.2.2.1] at v w
  obtain ⟨i, v⟩ := Set.mem_iUnion.1 v
  obtain ⟨j, w⟩ := Set.mem_iUnion.1 w
  have um : ∀ {x y : ℂ_[p]}, ‖x‖ ≤ η → ‖y‖ ≤ η → ‖x - y‖ ≤ η := fun {x y} h k => by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (by rwa [norm_neg]))
  generalize e : X.ev W (f j) = a
  have val : ∀ i, ∀ V ∈ (c i).Y0, X.ev V (X.c a - f i) = a - X.ev V (f i) := fun i V v => by rw [place_ev_sub v.1 (c_mem_valuationSubring v.1 a) (bd i V (Y0_subset_Y v)).1, placeValue_const v.1]
  choose U u hU using fun i => ((gm p X p2 (c i)).1 (X.c a - f i) (max ‖a‖ (M i)).toNNReal).2.2
    (chart_Bd_mono (chart_Bd_sub (chart_Bd_mono (chart_Bd_c_norm a) (le_max_left _ _)) (chart_Bd_mono (bd i) (le_max_right _ _))) (Real.le_coe_toNNReal _))
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_max fun i => ‖X.ev (U i) (X.c a - f i)‖
  generalize e' : X.ev (U k) (X.c a - f k) = b at hk
  have z : 0 ≤ η := (norm_nonneg _).trans (ap i V v)
  rcases le_or_gt ‖b‖ η with l | l
  · have r := ((hU i V (Y0_subset_Y v)).2.trans (hk i)).trans l
    rw [val i V v, ← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub] at r
    have := um (um (ap i V v) r) (ap j W w)
    rwa [e, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this
  have b0 := z.trans_lt l
  have val' : ∀ i, ∀ V ∈ (c i).Y0, X.ev V (X.c b⁻¹ * (X.c a - f i)) = b⁻¹ * X.ev V (X.c a - f i) := fun i V v => place_ev_c_mul v.1 _ (hU i V (Y0_subset_Y v)).1
  have := norm_eval_lt_one_transfer_key_atEveryPrime gl s2 p2 co (f := fun i => X.c b⁻¹ * (X.c a - f i)) (δ := ‖b‖⁻¹ * η) (by positivity) (inv_mul_lt_one₀ b0 |>.2 l)
    (fun i => chart_Bd_mono (chart_Bd_mul (chart_Bd_c_norm _) (chart_Bd_mono (hU i) (hk i))) (by rw [norm_inv, inv_mul_cancel₀ b0.ne'])) (fun i j V v => by
      have r := um (ap i V v.1) (ap j V v.2)
      rw [sub_sub_sub_cancel_left, ← UniformSpace.Completion.coe_sub, PadicComplex.norm_extends] at r
      rw [val' i V v.1, val' j V v.2, val i V v.1, val j V v.2, ← mul_sub, sub_sub_sub_cancel_left, norm_mul, norm_inv]
      gcongr) (u k) w (by rw [val' j W w, val j W w, e]; simp)
  rw [val' k _ (u k), e', inv_mul_cancel₀ (norm_pos_iff.1 b0), norm_one] at this
  exact (lt_irrefl _ this).elim

end ProPGrothendieck.SenTheoryCharts
