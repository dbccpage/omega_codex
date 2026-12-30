import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.NormStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.OpenCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.PolynomialLimit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.PolynomialApproximation

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω}
theorem ev_smul_eq_of_fixed {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {f : X.Ω} (e : s f = f) (h : f ∈ V) : X.ev (s • V) f = X.ev V f := by
  simpa only [e] using ev_smul_apply_of_fixes_c v (mem_Fx_insert_Cs_iff.1 hs).2 h
theorem mem_adjoin_simple_of_mem_algebra_adjoin {w : X.Ω} (h : w ∈ Algebra.adjoin (Qb p) {t}) : w ∈ (Qb p)⟮t⟯ := algebra_adjoin_le_adjoin _ _ h
theorem exists_polynomial_of_polynomial_growth (W : W0) (yi : NormOffFiniteFibres) (fx : FX) (p2 : p ≠ 2) {B n} {c : Fin n → AnnulusChart X} (co : SenTheoryCharts.ChartsCoverLine t B c) (M : ∀ i, CompletedChartRing (c i)) (ψ : X.ValuationRings → ℂ_[p])
    (iv : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), ∀ V ∈ X.PP t Bᶜ, ψ (s • V) = ψ V)
    (h : ∀ i, ∃ w ∈ Algebra.adjoin (Qb p) {t}, ∃ α : (M i).A, ∀ V : (c i).Y, V.1 ∈ (c i).Y0 → X.ev V w ≠ 0 ∧ ψ V = X.ev V w * (M i).e V α) :
    ∃ r : ℂ_[p][X], ∀ V ∈ X.PP t Bᶜ, ψ V = r.eval (X.ev V t : ℂ_[p]) := by
  have ht := co.2.2.1
  have sub : ∀ i, (c i).Y0 ⊆ X.PP t Bᶜ := fun i => co.2.2.2.1 ▸ Set.subset_iUnion (fun i => (c i).Y0) i
  have q := fun i => fixer_insert_eq_of_affine_or_inverse_parameter ht (c i) (co.2.1 i)
  choose w wm α h using h
  choose m' hm using fun i => exists_growthWeight_bound_of_mem_adjoin (wm i)
  obtain ⟨m, lm⟩ := Finite.exists_le m'
  obtain ⟨A, hA⟩ := Finite.exists_le fun i => ‖α i‖
  have gf : ∀ i (s : (c i).G), s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → ‖s • α i - α i‖ ≤ 0 := fun i s hs => yi p X p2 _ _ _ _ <| (eventually_cofinite_ne 0).mono fun z z0 V e => by
    have v : V.1 ∈ (c i).Y0 := ⟨V.2.1, V.2.2.1, V.2.2.2, e ▸ z0⟩
    have g : s.1⁻¹ ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := inv_mem (q i ▸ mem_fx_insert_tau_iff.2 ⟨s.2, hs⟩)
    have v' := smul_mem_Y0_of_mem_G (inv_mem s.2) v
    have := (h i ⟨_, Y0_subset_Y v'⟩ v').2
    rw [iv _ g _ (sub i v), (h i V v).2, ev_smul_eq_of_fixed g v.1 (apply_eq_self_of_mem_adjoin g (mem_adjoin_simple_of_mem_algebra_adjoin (wm i))) (hm i V v.1 (sub i v).2.1).1,
      mul_right_inj' (by rw [coe_Qb_eq_algebraMap]; simpa using (h i V v).1)] at this
    rw [map_sub, e_smul_eq_of_mem_fx_Cs (M i) hs ⟨_, Y0_subset_Y v'⟩ V (by simp), ← this]; simp
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ap : ∀ (l : ℕ) i, ∃ f ∈ (Qb p)⟮t⟯, ∀ V ∈ (c i).Y0, f ∈ V ∧ ‖X.ev V f‖ ≤ (A + 1) * growthWeight t V ^ m ∧ ‖ψ V - X.ev V f‖ ≤ 1 / ((l : ℝ) + 1) * growthWeight t V ^ m := fun l i => by
    obtain ⟨f, f1, f2, f3⟩ := (fx p X p2 _ (M i)).1 (α i) (1 / ((l : ℝ) + 1) / p ^ 8) (by positivity) fun s hs => (gf i s hs).trans (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at f3
    refine ⟨w i * f, mul_mem (mem_adjoin_simple_of_mem_algebra_adjoin (wm i)) ((mem_adjoin_iff_fixed ht).2 fun s hs => apply_eq_self_of_mem_adjoin (q i ▸ hs) f1), fun V v => ?_⟩
    obtain ⟨a, b⟩ := hm i V v.1 (sub i v).2.1
    have b' := b.trans (growthWeight_pow_mono t V (lm i))
    have d := mem_valuationSubring_of_mem_Rb f2 ⟨V, Y0_subset_Y v⟩
    have e := (norm_e_le_norm (M i) ⟨V, Y0_subset_Y v⟩ _).trans f3
    have e' := (norm_e_le_norm (M i) ⟨V, Y0_subset_Y v⟩ _).trans (hA i)
    rw [map_sub, (M i).ej _ f2] at e
    have l1 : 1 / ((l : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    have e2 := (norm_sub_le _ _).trans (add_le_add e' (e.trans l1))
    rw [sub_sub_cancel, PadicComplex.norm_extends] at e2
    refine ⟨mul_mem a d, ?_, ?_⟩ <;> rw [place_ev_mul v.1 a d]
    · rw [mul_comm]; exact norm_mul_le_of_le e2 b'
    · rw [(h i ⟨V, Y0_subset_Y v⟩ v).2, coe_Qb_mul, ← mul_sub, mul_comm]
      exact norm_mul_le_of_le e (by rwa [PadicComplex.norm_extends])
  choose f fm hf using ap
  obtain ⟨N, hN⟩ := co.2.2.2.2
  have : ∀ l : ℕ, ∃ q : (Qb p)[X], q.natDegree ≤ m ∧ ∀ i, ∀ V ∈ (c i).Y0, ‖q.eval (X.ev V t) - X.ev V (f l i)‖ ≤ 2 * (1 / ((l : ℝ) + 1) * (2 * max 1 N) ^ m) := fun l => by
    refine W.gl0 p X p2 t B n c (f l) m _ ((A + 1) * 2 ^ m) co (fun i => ⟨fm l i, fun V v => ⟨(hf l i V v).1, ?_⟩⟩) (by positivity) fun i j V v => ?_
    · rw [mul_assoc, ← mul_pow]; exact (hf l i V v).2.1
    · by_cases e : i = j
      · rw [e, sub_self, norm_zero]; positivity
      · have := (norm_sub_le _ _).trans (add_le_add (hf l j V v.2).2.2 (hf l i V v.1).2.2)
        rw [sub_sub_sub_cancel_left, ← coe_Qb_sub, PadicComplex.norm_extends, ← two_mul] at this
        refine this.trans ?_
        have := hN i j e V v
        unfold growthWeight
        gcongr
  choose g d hg using this
  have inf : ((fun V => (X.ev V t : ℂ_[p])) '' X.PP t Bᶜ).Infinite := (co.1.infinite_compl.image (algebraMap (Qb p) ℂ_[p]).injective.injOn).mono <| by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨V, v⟩ := (((W.ev p X p2).2 t ht).2.1 z).1
    exact ⟨V, PP_mono (Set.singleton_subset_iff.2 hz) v, congrArg _ v.2.2⟩
  refine exists_polynomial_of_tendsto_natDegree_le _ _ _ inf m (fun l => (g l).map (algebraMap _ _)) (fun l => natDegree_map_le.trans (d l)) fun V v => ?_
  rw [← co.2.2.2.1] at v
  obtain ⟨i, v⟩ := Set.mem_iUnion.1 v
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have z := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * (2 * max 1 N) ^ m + growthWeight t V ^ m)
  rw [zero_mul] at z
  refine squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_) z
  have k := hg l i V v
  rw [← PadicComplex.norm_extends, coe_Qb_sub] at k
  have := (norm_sub_le _ _).trans (add_le_add k (hf l i V v).2.2)
  rw [sub_sub_sub_cancel_right] at this
  rw [coe_Qb_eq_algebraMap, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
  exact this.trans_eq (by ring)
theorem exists_adjoin_weight_le_norm (ht : Transcendental (Qb p) t) (c : AnnulusChart X) (h : ∃ a b : Qb p, t = X.c a + X.c b * c.τ 0 ∨ t = X.c a + X.c b / c.τ 0) :
    ∃ u ∈ Algebra.adjoin (Qb p) {t}, ∃ C : NNReal, ∀ V ∈ c.Y0, growthWeight t V ≤ C * ‖X.ev V u‖ := by
  obtain ⟨a, b, h⟩ := h
  have b0 : b ≠ 0 := fun e => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, by rcases h with h | h <;> simpa [e] using h.symm⟩)
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → 1 ≤ y → ∀ z ≤ ‖a‖ + ‖b‖ * x, 2 * max 1 z ≤ (2 * (1 + ‖a‖₊ + ‖b‖₊) : NNReal) * y := fun x y h0 h1 h2 z h3 => by
    push_cast
    have := norm_nonneg a
    have := norm_nonneg b
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) two_pos.le <;> nlinarith
  rcases h with h | h
  · refine ⟨1, one_mem _, _, fun V v => key ‖X.ev V (c.τ 0)‖ _ (norm_nonneg _) ?_ ?_ _ ?_⟩
    · rw [placeValue_one v.1, norm_one]; exact v.2.2.1.2.1
    · rw [placeValue_one v.1, norm_one]
    · rw [h, place_ev_add v.1 (c_mem_valuationSubring v.1 _) (mul_mem (c_mem_valuationSubring v.1 _) v.2.1), placeValue_const v.1, place_ev_c_mul v.1 _ v.2.1, ← norm_mul]; exact norm_add_le _ _
  · refine ⟨(c.τ 0)⁻¹, ?_, _, fun V v => key ‖X.ev V (c.τ 0)⁻¹‖ _ (norm_nonneg _) le_rfl ?_ _ ?_⟩
    · have : (c.τ 0)⁻¹ = X.c b⁻¹ * (t - X.c a) := by
        have := (map_ne_zero X.c).2 b0
        rw [h, map_inv₀]; field_simp; ring
      rw [this]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) (sub_mem (Algebra.self_mem_adjoin_singleton _ _) (Subalgebra.algebraMap_mem _ _))
    · rw [(inv_mem_and_ev_inv v.1 v.2.1 v.2.2.2).2, norm_inv]; exact (one_le_inv₀ (norm_pos_iff.2 v.2.2.2)).2 v.2.2.1.2.1
    · have m := (inv_mem_and_ev_inv v.1 v.2.1 v.2.2.2).1
      rw [h, div_eq_mul_inv, place_ev_add v.1 (c_mem_valuationSubring v.1 _) (mul_mem (c_mem_valuationSubring v.1 _) m), placeValue_const v.1, place_ev_c_mul v.1 _ m, ← norm_mul]; exact norm_add_le _ _
open scoped algebraAdjoinAdjoin in
theorem polynomialGrowth_galois_of_rc (km : KummerCocyclesFixedFields) (p2 : p ≠ 2) {B J} (h : IsUnramifiedContinuousRep X t B J (n := 0) 1) (hJ : J ≤ X.PointwiseFixingSubgroup {t}) : ∃ (ι : Type) (_ : Fintype ι) (s : ι → X.Au) (o : ι) (γ : X.Ω),
    (∀ i, s i ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) ∧ s o = 1 ∧ IsIntegral (Algebra.adjoin (Qb p) {t}) γ ∧ Function.Injective (s · γ) ∧ (∀ j ∈ J, j γ = γ) ∧
      ∀ σ ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), ∃ e : ι ≃ ι, ∀ i, (s (e i))⁻¹ * σ * s i ∈ J := by
  have ht := h.1
  have := isGalois_adjoin_transcendental ht
  obtain ⟨-, L, ⟨S, rfl⟩, e1, -⟩ := (km p X p2).2.2 t J ht (re_le h hJ) ((h.2.2.2.2.2.1 1 one_pos).imp fun S k => ⟨k.1, fun s hs => (k.2 s hs).1⟩)
  rw [Fx_adjoin_Qb_eq_Fx_union_Cs] at e1
  obtain ⟨ι, _, g, o, γ, g1, gi, gj, gm, gp⟩ := galois_exists_primitive_element_conjugates_perm (Algebra.adjoin (Qb p) {t}) (Qb p)⟮t⟯ X.Ω S.finite_toSet
  choose s hs es using fun i => exists_mem_pointwiseFixer_eq_algEquiv (g i)
  refine ⟨ι, inferInstance, s, o, γ, hs, AlgEquiv.ext fun x => by rw [es, g1]; rfl, by simpa [g1] using gi o, by simpa only [es] using gj, fun j hj => ?_, fun σ hσ => ?_⟩
  · clear gi gj
    induction gm using adjoin_induction with
    | mem x k => exact mem_Fx_iff_forall_apply_eq.1 (e1 ▸ hj) x (.inl k)
    | algebraMap x => exact apply_eq_self_of_mem_adjoin (re_le h hJ hj) x.2
    | add x y _ _ a b => rw [map_add, a, b]
    | inv x _ a => rw [map_inv₀, a]
    | mul x y _ _ a b => rw [map_mul, a, b]
  · obtain ⟨σ', k⟩ := mem_pointwiseFixer_iff_exists_algEquiv.1 hσ
    obtain ⟨e, he⟩ := gp σ'
    refine ⟨e, fun i => e1 ▸ mem_Fx_iff_forall_apply_eq.2 fun x hx => hx.elim (fun m => ?_) fun m => mem_Fx_iff_forall_apply_eq.1 (mul_mem (mul_mem (inv_mem (hs _)) hσ) (hs _)) x (.inr m)⟩
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← k, es, he i x (subset_adjoin _ _ m), ← es]; simp
end ProPGrothendieck.PadicSimpsonCocycles
