import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.VanishingOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Comparison.Part02

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
theorem norm_det_eq_one_and_norm_conj_entries {K : Type} [NormedField K] [IsUltrametricDist K] {D H Θ : Matrix (Fin 2) (Fin 2) K} (hd : ∀ i j, ‖(D - 1) i j‖ < 1) :
    ‖D.det‖ = 1 ∧ (Θ * D = D * H → ‖(D * H * D.adjugate) 0 1‖ = ‖Θ 0 1‖ ∧ ∀ m, (∀ i j, ‖Θ i j‖ ≤ m) → ∀ i j, ‖H i j‖ ≤ m) := by
  have d0 : ‖D 0 0‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one₇ (by simpa using hd 0 0)
  have d1 : ‖D 1 1‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one₇ (by simpa using hd 1 1)
  have d2 : ‖D 0 1‖ < 1 := by simpa using hd 0 1
  have d3 : ‖D 1 0‖ < 1 := by simpa using hd 1 0
  have n : ‖D.det‖ = 1 := by
    have l : ‖-(D 0 1 * D 1 0)‖ < 1 := by rw [norm_neg]; exact (norm_mul_le_of_le_one_of_le₃ d2.le le_rfl).trans_lt d3
    rw [Matrix.det_fin_two, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_mul, d0, d1, mul_one]; exact l.ne'), norm_mul, d0, d1, mul_one, max_eq_left l.le]
  refine ⟨n, fun e => ⟨by rw [← e, mul_assoc, Matrix.mul_adjugate]; simp [n], fun m h i j => ?_⟩⟩
  have a : ∀ i j, ‖D i j‖ ≤ 1 := fun i j => by fin_cases i <;> fin_cases j <;> simp [d0, d1, d2.le, d3.le]
  have b : ∀ i j, ‖D.adjugate i j‖ ≤ 1 := fun i j => by fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, a]
  have q : ‖(D.adjugate * (Θ * D)) i j‖ = ‖H i j‖ := by rw [e, ← mul_assoc, Matrix.adjugate_mul]; simp [n]
  have r : ∀ k l o, ‖Θ k l * D l o‖ ≤ m := fun k l o => mul_comm (D l o) _ ▸ norm_mul_le_of_le_one_of_le₃ (a l o) (h k l)
  rw [← q]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ultrametric_norm_add_le_of_le₁₃ (norm_mul_le_of_le_one_of_le₃ (b _ _) (ultrametric_norm_add_le_of_le₁₃ (r _ _ _) (r _ _ _))) (norm_mul_le_of_le_one_of_le₃ (b _ _) (ultrametric_norm_add_le_of_le₁₃ (r _ _ _) (r _ _ _)))
variable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {X : ClosedCurveField p} {k : AnnulusChart X} (M : CompletedChartRing k)
include hp
theorem norm_le_of_bound_on_unit_circle (z : k.ϖ = 0) (g : k.g = 1) (a : M.A) {K : ℝ} (K0 : 0 ≤ K) (h : ∀ W : k.Y, ‖X.ev W (k.τ 0)‖ = 1 → ‖M.e W a‖ ≤ K) : ‖a‖ ≤ K := by
  refine le_of_forall_pos_le_add fun δ d => ?_
  obtain ⟨f, m, n⟩ := exists_mem_Rb_norm_sub_j_le M a (half_pos d)
  have := (boundedUnramifiedMap_norm M m).2 (rankOnePlace_max chart_maximumPrinciple_holds hp z (fun V v => mem_valuationSubring_of_mem_Rb m ⟨V, v⟩) g (M := K + δ / 2) (by positivity) fun V v o => by
    have e : ((X.ev V f : Qb p) : ℂ_[p]) = M.e ⟨V, v⟩ a - M.e ⟨V, v⟩ (a - M.j f) := by rw [map_sub, M.ej _ m, sub_sub_cancel]
    rw [← PadicComplex.norm_extends, e]
    exact (norm_sub_le _ _).trans (add_le_add (h _ o) ((norm_e_le_norm M _ _).trans n)))
  have := norm_add_le (a - M.j f) (M.j f)
  rw [sub_add_cancel] at this
  linarith
theorem exists_eq_const_add_parameter_mul (V : k.Y) (v : X.ev V (k.τ 0) = 0) {a : M.A} (h : ModelElementCondition k M a) : ∃ w a', ModelElementCondition k M a' ∧ a = M.k w + M.j (k.τ 0) * a' := by
  have T0 := tower_tau_ne_zero k 0
  obtain ⟨a', e⟩ := (dv_holds p X hp k M (k.G ⊓ X.PointwiseFixingSubgroup X.ConstantField₃) ⟨le_rfl, ∅, by simp, by simp, by simp⟩ _ tau_zero_mem_Rb T0 fun s m => mem_chartGroup_iff_fixes_coord.1 m.1).2 (a - M.k (M.e V a))
    (fun s m => by rw [smul_sub, h s m.2, smul_k_eq_of_mem_fx_Cs M m.2]) fun W o => ⟨by
      obtain ⟨s, m, e⟩ := (((ev_holds₂ p X hp).2 _ k.tr).2.1 0).2 V ⟨V.2.1, V.2.2.1, v⟩ W ⟨W.2.1, W.2.2.1, o⟩
      obtain ⟨m1, m2⟩ := mem_fx_insert_tau_iff.1 m
      rw [map_sub, M.ek, ← e_smul_eq_of_mem_fx_Cs M (s := ⟨s, m1⟩) m2 V W e.symm, h _ m2, sub_self], by
      convert NodalCurveReduction.uniformizer_sub_value_of_transcendental k.tr W.2.1 W.2.2.1 using 1
      · ext x
        exact ((mem_adjoin_iff_fixed k.tr).trans (forall_congr' fun s => by rw [mem_fx_insert_tau_iff]; rfl)).symm
      · simp [o]⟩
  refine ⟨_, a', fun s m => mul_left_cancel_j_of_mem_rb ev_holds₂ (normOffFiniteFibres_of_hypothesis padicSimpson_w0) hp M tau_zero_mem_Rb T0 ?_, by rw [← e]; ring⟩
  rw [← e, ← gf_j_of_mem_adjoin M tau_zero_mem_Rb (mem_adjoin_simple_self _ _) s m, ← smul_mul', ← e, smul_sub, h s m, smul_k_eq_of_mem_fx_Cs M m]
theorem parameter_pow_succ_dvd_of_small_values (V : k.Y) (v : X.ev V (k.τ 0) = 0) {C : ℝ} (C0 : 0 ≤ C) (n : ℕ) : ∀ {a : M.A}, ModelElementCondition k M a →
    (∀ δ > (0 : ℝ), ∃ W : k.Y, X.ev W (k.τ 0) ≠ 0 ∧ ‖X.ev W (k.τ 0)‖ ≤ δ ∧ ‖M.e W a‖ ≤ C * δ * ‖X.ev W (k.τ 0)‖ ^ n) → M.j (k.τ 0) ^ (n + 1) ∣ a := by
  have st : ∀ n {a : M.A}, ModelElementCondition k M a → (∀ δ > (0 : ℝ), ∃ W : k.Y, X.ev W (k.τ 0) ≠ 0 ∧ ‖X.ev W (k.τ 0)‖ ≤ δ ∧ ‖M.e W a‖ ≤ C * δ * ‖X.ev W (k.τ 0)‖ ^ n) →
      ∃ a', ModelElementCondition k M a' ∧ a = M.j (k.τ 0) * a' := fun n a g h => by
    obtain ⟨w, a', g', e⟩ := exists_eq_const_add_parameter_mul hp M V v g
    suffices w = 0 from ⟨a', g', by simpa [this] using e⟩
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ d => ?_)
    obtain ⟨W, -, w1, w2⟩ := h (δ / (C + ‖a'‖ + 1)) (by positivity)
    have q : w = M.e W a - X.ev W (k.τ 0) * M.e W a' := by rw [e, map_add, map_mul, M.ek, M.ej _ tau_zero_mem_Rb]; ring
    have w3 := w2.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) W.2.2.2.2.1))
    have w4 := mul_le_mul w1 (norm_e_le_norm M W a') (norm_nonneg _) (by positivity)
    have w5 : δ / (C + ‖a'‖ + 1) * (C + ‖a'‖ + 1) = δ := div_mul_cancel₀ _ (by positivity)
    have w6 : 0 < δ / (C + ‖a'‖ + 1) := by positivity
    rw [q]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, PadicComplex.norm_extends]
    nlinarith
  induction n with
  | zero => intro a g h; obtain ⟨a', -, e⟩ := st 0 g h; exact ⟨a', by simpa using e⟩
  | succ n ih =>
    intro a g h
    obtain ⟨a', g', rfl⟩ := st _ g h
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih g' fun δ d => (h δ d).imp fun W w => ⟨w.1, w.2.1, le_of_mul_le_mul_left ?_ (norm_pos_iff.2 w.1)⟩)
    have := w.2.2
    rw [map_mul, M.ej _ tau_zero_mem_Rb, norm_mul, PadicComplex.norm_extends] at this
    exact this.trans_eq (by ring)
variable {t : X.Ω} {B : Set (Qb p)} {J J' : Subgroup X.Au} {V : X.ValuationRings} {ρ ρ' : Qb p} {b b' : X.Ω}
theorem exists_common_near_place_of_two_sheets (ht : Transcendental (Qb p) t) (h : IsSheetOverDisc X t B J V ρ b) (h' : IsSheetOverDisc X t B J' V ρ' b') {δ : ℝ} (d : 0 < δ) :
    ∃ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ' b' ∧ X.ev W t ≠ X.ev V t ∧ ‖X.ev W t - X.ev V t‖ ≤ δ := by
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min d (lt_min (norm_pos_iff.2 h.1) (norm_pos_iff.2 h'.1)))
  simp only [lt_min_iff] at r1
  have r2 := norm_pos_iff.1 r0
  obtain ⟨c, e, z, g⟩ := rankOnePlace_chart ht (X.ev V t) r2 1 rankOnePlace_un1
  have y : ∀ W ∈ c.Y, t ∈ W ∧ ‖X.ev W t - X.ev V t‖ ≤ ‖r‖ := fun W m => ⟨(mem_and_eval_affine_parameter e m.1 m.2.1).1, by
    rw [(mem_and_eval_affine_parameter e m.1 m.2.1).2, add_sub_cancel_left, norm_mul]; exact mul_le_of_le_one_right r0.le m.2.2.2.1⟩
  have u : ∀ {J : Subgroup X.Au} {ρ b}, IsSheetOverDisc X t B J V ρ b → ‖r‖ < ‖ρ‖ → ∀ W ∈ c.Y, (b ∈ W ∧ ‖X.ev W b‖ ≤ 1) ∧ (1 ≤ ‖X.ev W b‖ → W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) := fun h l W m => by
    have a := mem_closedBall_iff_norm.2 ((y W m).2.trans l.le)
    obtain ⟨a1, a2⟩ := (h.2.2.2.1 _ a).2.2 W ⟨m.1, (y W m).1, rfl⟩
    exact ⟨⟨a1, a2.elim le_of_lt fun o => (norm_eq_one_of_norm_sub_one_lt_one₇ o).le⟩, fun o => ⟨⟨m.1, (y W m).1, a⟩, a2.resolve_left o.not_gt⟩⟩
  have v := h.2.1.1.1
  have eT : c.τ 0 = X.c r⁻¹ * (t - X.c (X.ev V t)) := by
    rw [sub_eq_of_eq_add' e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ r2, map_one, one_mul]
  have a := sub_mem h.2.1.1.2.1 (c_mem_valuationSubring v (X.ev V t))
  have vY : V ∈ c.Y := ⟨v, eT ▸ mul_mem (c_mem_valuationSubring v _) a, by simp [z], by
    rw [eT, place_ev_c_mul v _ a, place_ev_sub v h.2.1.1.2.1 (c_mem_valuationSubring v _), placeValue_const v]; simp, by simp [g]⟩
  obtain ⟨W, m, q⟩ := ((chart_maximumPrinciple_holds p X hp c).1 (b * b') 1).2.2 (by simpa using chart_Bd_mul (fun W m => (u h r1.2.1 W m).1) fun W m => (u h' r1.2.2 W m).1)
  have m' := Y0_subset_Y m
  obtain ⟨⟨a1, a2⟩, a3⟩ := u h r1.2.1 W m'
  obtain ⟨⟨b1, b2⟩, b3⟩ := u h' r1.2.2 W m'
  have := (q V vY).2
  rw [place_ev_mul v (u h r1.2.1 V vY).1.1 (u h' r1.2.2 V vY).1.1, place_ev_mul m.1 a1 b1, norm_mul, norm_mul, norm_eq_one_of_norm_sub_one_lt_one₇ h.2.1.2, norm_eq_one_of_norm_sub_one_lt_one₇ h'.2.1.2, one_mul] at this
  refine ⟨W, a3 (this.trans (mul_le_of_le_one_right (norm_nonneg _) b2)), b3 (this.trans (mul_le_of_le_one_left (norm_nonneg _) a2)), ?_, (y W m').2.trans r1.1.le⟩
  rw [(mem_and_eval_affine_parameter e m.1 m.2.1).2]
  simpa [r2] using m.2.2.2
theorem exists_bound_upperTriangular_entry {ψ c : X.Au → ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, c s; 0, 1]) (hJ : J ≤ X.PointwiseFixingSubgroup {t}) : ∃ K : ℝ, 0 < K ∧ ∀ s ∈ J, ‖c s‖ ≤ K := by
  obtain ⟨S, f, k⟩ := h.2.2.2.2.2.1 1 one_pos
  have := finiteIndex_Fx_subgroupOf ev_holds₂ hp h.1 hJ f
  obtain ⟨K, l⟩ := (Set.finite_range fun q : J ⧸ (X.PointwiseFixingSubgroup S).subgroupOf J => ‖c q.out.1‖).bddAbove
  refine ⟨max K 1, by positivity, fun s m => ?_⟩
  obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul ((X.PointwiseFixingSubgroup S).subgroupOf J) ⟨s, m⟩
  have a : ‖c (s * n.1.1)‖ ≤ K := by simpa [e] using l ⟨QuotientGroup.mk ⟨s, m⟩, rfl⟩
  have a' : ‖c n.1.1‖ ≤ 1 := by simpa using (k _ ((Fx_union_eq_inf S _).ge ⟨n.2, h.2.2.1 n.1.2⟩)).2 0 1
  rw [show c s = c (s * n.1.1) + -ψ s * c n.1.1 by rw [(character_mul_and_cocycle_mul h m n.1.2).2]; ring]
  exact ultrametric_norm_add_le_of_le₁₃ (a.trans (le_max_left _ _)) (norm_mul_le_of_le_one_of_le₃ (by rw [norm_neg, norm_rankOne_character_eq_one h ev_holds₂ hp hJ m]) (a'.trans (le_max_right _ _)))
theorem exists_gauge_small_representation_on_sheet {ε : M.A} (i : ChartRingElementCondition t B J k M V ρ b ε) {z r : Qb p} (e : t = X.c z + X.c r * k.τ 0) {u : X.Au → Matrix (Fin 2) (Fin 2) ℂ_[p]} (rc : IsUnramifiedContinuousRep X t B J u)
    (sm : ∀ s ∈ J, ∀ i j, ‖(u s - 1) i j‖ ≤ ((p : ℝ) ^ 12)⁻¹) : ∃ d η : Matrix (Fin 2) (Fin 2) M.A, (∀ i j, ModelElementCondition k M (η i j)) ∧ ∀ W : k.Y, (∀ i j, ‖(d.map (M.e W) - 1) i j‖ < 1) ∧
      (W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b → X.ev W (k.τ 0) ≠ 0 → ((r * X.ev W (k.τ 0) : Qb p) : ℂ_[p]) • th X t u W * d.map (M.e W) = d.map (M.e W) * η.map (M.e W)) := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨-, εn, εf⟩ := chartRing_idempotent_contracting_fixed i
  obtain ⟨d, η, h1, h2⟩ := ((sg_holds₂ p X hp k M t B J V ρ b).2 ε i).2.2 2 _ ((p : ℝ) ^ 12)⁻¹ (by positivity) (by rw [inv_mul_cancel₀ (by positivity)])
    (((padicSimpson_areEdgeRepresentatives p X hp).2.1 t B J 2 u rc i.1.2.1).2 k M (Y0_subset_Y.trans (chartPlaces_subset_placesOver_compl i.1)) ⟨_, _, .inl e⟩).2 fun s hs i j => by
      have : (u s).map M.k - 1 = (u s - 1).map M.k := by rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_one]
      rw [this]
      exact (εn _).trans ((M.k_norm _).trans (sm _ hs i j))
  have q : (p : ℝ) ^ 6 * ((p : ℝ) ^ 12)⁻¹ ≤ (p : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ]; exact pow_le_pow_right₀ p1.le (by omega)
  refine ⟨d, η, fun i j => (h1 i j).2.2, fun W => ?_⟩
  have n : ∀ i j, ‖(d.map (M.e W) - 1) i j‖ < 1 := fun i j => by
    have : d.map (M.e W) - 1 = (d - 1).map (M.e W) := by rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_one]
    rw [this]
    exact ((M.nm _ _).1 ((h1 i j).1.trans q) W).trans_lt (inv_lt_one_of_one_lt₀ p1)
  refine ⟨n, fun m n1 => ?_⟩
  have dt : (d.map (M.e W)).det ≠ 0 := norm_pos_iff.1 (by rw [(norm_det_eq_one_and_norm_conj_entries (H := 0) (Θ := 0) n).1]; exact one_pos)
  have de : (ε • d).map (M.e W) = d.map (M.e W) := by ext a j; simp [(i.2 W).1 m]
  obtain ⟨S, fS, hS⟩ := rc.2.2.2.2.2.1 1 one_pos
  obtain ⟨D, hD⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp rc.1
  have r0 := scale_ne_zero_of_transcendental rc.1 e
  have d1 : D (k.τ 0) = X.c r⁻¹ := by
    have : D t = X.c r * D (k.τ 0) := by
      rw [e, map_add, c_eq_algebraMap₂, c_eq_algebraMap₂, D.map_algebraMap, zero_add, ← Algebra.smul_def, D.map_smul, Algebra.smul_def]
    rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right (this.symm.trans hD)
  have k1 : ∀ (x : ℂ_[p]) (A : Matrix (Fin 2) (Fin 2) ℂ_[p]), x • A * (d.map (M.e W))⁻¹ * d.map (M.e W) = x • A := fun x A => by
    rw [mul_assoc, Matrix.nonsing_inv_mul _ dt.isUnit, mul_one]
  rw [th_eq_of_hg hu_holds hp rc (chartPlaces_subset_placesOver_compl i.1 W.2) ⟨k, M, W, S, ε • d, η, D, rfl, ⟨W.2.1, W.2.2.1, W.2.2.2, n1⟩, fS, hD, ⟨z, r, .inl e⟩, de ▸ dt, by rw [de]; exact k1 _ _,
    fun s hs => ⟨Matrix.ext fun i j => (h1 i j).2.2 s (Fx_antitone Set.subset_union_right hs), fun i j => (norm_kummerCocycle_smul_le M _ _).trans ((h1 i j).2.1.trans q), by
      have : (ε • d).map (s • ·) = ε • d.map (s • ·) := by ext i j; simp [smul_mul', εf s (hS _ hs).1]
      rw [this, Matrix.mul_smul, h2 s (hS _ hs).1, Matrix.smul_mul]⟩⟩, smul_mul_assoc, k1, Matrix.map_mul, de, smul_smul, d1,
    (div_mem_and_ev_div W.2.1 (c_mem_valuationSubring W.2.1 _) W.2.2.1 n1).2, placeValue_const W.2.1, ← coe_Qb_mul, show r * X.ev W (k.τ 0) * (r⁻¹ / X.ev W (k.τ 0)) = 1 by field_simp, coe_Qb_eq_algebraMap, map_one, one_smul]
omit hp in
theorem jetGauge_holds : VanishingOrderRises := by
  intro p _ X hp t B J V ρ b ψ c s j A sh hJ rc hs h sm lim W₀ w₀
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have off : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, W ∈ X.PP t Bᶜ := fun W m => ⟨m.1.1, m.1.2.1, (sh.2.2.2.1 _ m.1.2.2).1⟩
  have r0 := norm_pos_iff.2 sh.1
  have sV : s V = 0 := by rw [hs, sub_self, coe_Qb_eq_algebraMap, map_zero]
  by_cases s0 : s W₀ = 0
  · have t0 : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, s W = 0 → th X t (fun g => !![ψ g]) W 0 0 = 0 := fun W m e => by simpa [e] using (h W m).1
    have c0 : cr X t ψ c V = 0 := norm_le_zero_iff.1 <| le_of_forall_pos_le_add fun δ d => by
      obtain ⟨_, _, _, -, -, a, l⟩ := lim δ d
      rw [zero_add]
      exact (l V a.2.1).trans (mul_le_of_le_one_right d.le (pow_le_one₀ (norm_nonneg _) (by simp [sV])))
    obtain ⟨g, m, rfl⟩ := (((ev_holds₂ p X hp).2 t rc.1).2.1 (X.ev V t)).2 V ⟨sh.2.1.1.1, sh.2.1.1.2.1, rfl⟩ W₀ ⟨w₀.1.1, w₀.1.2.1, by
      rwa [hs, coe_Qb_eq_algebraMap, map_eq_zero, sub_eq_zero] at s0⟩
    have := th_smul_mul_eq_mul_th fieldNaturality_holds hp (off V sh.2.1) rc (sh.2.2.2.2 g m V sh.2.1 w₀) (mem_Fx_insert_Cs_iff.1 m).1
    rw [th_affine_eq fieldNaturality_holds hp (off V sh.2.1) rc, th_affine_eq fieldNaturality_holds hp (off _ w₀) rc, t0 _ w₀ s0, t0 V sh.2.1 sV, c0] at this
    have : cr X t ψ c (g • V) = 0 := by simpa using congrFun (congrFun this 0) 1
    simp [this, s0]
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h _ w₀).2) (pow_pos (norm_pos_iff.2 s0) j)
  obtain ⟨K, K0, hK⟩ := exists_bound_upperTriangular_entry hp rc hJ
  obtain ⟨q, q0, q1⟩ := NormedField.exists_norm_lt ℂ_[p] (r := ((p : ℝ) ^ 12)⁻¹ / K) (by positivity)
  obtain ⟨k, e, z, g⟩ := rankOnePlace_chart rc.1 (X.ev V t) sh.1 1 rankOnePlace_un1
  obtain ⟨M⟩ := mo_holds₂ p X hp k
  obtain ⟨ε, i⟩ := (sg_holds₂ p X hp k M t B J V ρ b).1 ⟨sh, hJ, rankOneTrace_rc0 rc, _, _, by simp, le_rfl, e⟩
  have rc' := rc_affine_linear_combination rc rc q 0
  obtain ⟨d, η, gf, G⟩ := exists_gauge_small_representation_on_sheet hp M i e rc' fun g m a a' => by
    have b1 : ‖ψ g - 1‖ ≤ ((p : ℝ) ^ 12)⁻¹ := by rw [← one_div, le_div_iff₀ (by positivity)]; exact sm g m
    have b2 : ‖q‖ * ‖c g‖ ≤ ((p : ℝ) ^ 12)⁻¹ := (mul_le_mul_of_nonneg_left (hK g m) q0.le).trans ((le_div_iff₀ K0).1 q1.le)
    fin_cases a <;> fin_cases a' <;> simp [b1, b2]
  have eT : k.τ 0 = X.c ρ⁻¹ * (t - X.c (X.ev V t)) := by
    rw [sub_eq_of_eq_add' e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ sh.1, map_one, one_mul]
  have Y : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, W ∈ k.Y := fun W m => by
    have a := sub_mem m.1.2.1 (c_mem_valuationSubring m.1.1 (X.ev V t))
    refine ⟨m.1.1, eT ▸ mul_mem (c_mem_valuationSubring m.1.1 _) a, by simp [z], ?_, by simp [g]⟩
    rw [eT, place_ev_c_mul m.1.1 _ a, place_ev_sub m.1.1 m.1.2.1 (c_mem_valuationSubring m.1.1 _), placeValue_const m.1.1, norm_mul, norm_inv, inv_mul_le_one₀ r0]
    exact mem_closedBall_iff_norm.1 m.1.2.2
  have ns : ∀ W : k.Y, ‖s W‖ = ‖ρ‖ * ‖X.ev W (k.τ 0)‖ := fun W => by
    rw [hs, (mem_and_eval_affine_parameter e W.2.1 W.2.2.1).2, add_sub_cancel_left, PadicComplex.norm_extends, norm_mul]
  have F : ∀ W : k.Y, W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b → X.ev W (k.τ 0) ≠ 0 → ‖M.e W ((d * η * d.adjugate) 0 1)‖ = ‖s W‖ * (‖q‖ * ‖cr X t ψ c W‖) ∧
      ∀ a a', ‖M.e W (η a a')‖ ≤ ‖s W‖ * (‖th X t (fun g => !![ψ g]) W 0 0‖ + ‖q‖ * ‖cr X t ψ c W‖) := fun W m n => by
    obtain ⟨a1, a2⟩ := (norm_det_eq_one_and_norm_conj_entries (G W).1).2 ((G W).2 m n)
    rw [th_affine_eq fieldNaturality_holds hp (off _ m) rc', cr_linear_combination fieldNaturality_holds hp (off _ m) rc rc, ← add_sub_cancel_left (X.ev V t) (ρ * _), ← (mem_and_eval_affine_parameter e W.2.1 W.2.2.1).2, ← hs] at a1 a2
    refine ⟨?_, a2 _ fun a a' => ?_⟩
    · rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, ← map_mul, ← map_mul] at a1
      simpa using a1
    · fin_cases a <;> fin_cases a' <;> simp [mul_add] <;> positivity
  have v0 : X.ev V (k.τ 0) = 0 := by simpa [sV, sh.1] using ns ⟨V, Y V sh.2.1⟩
  have dv : ∀ a a', M.j (k.τ 0) ^ (j + 1 + 1) ∣ η a a' := fun a a' => parameter_pow_succ_dvd_of_small_values hp M ⟨V, Y V sh.2.1⟩ v0 (C := ‖ρ‖ ^ (j + 1) * (A * ‖ρ‖ + ‖q‖)) (by positivity) _ (gf a a') fun δ d0 => by
    obtain ⟨_, _, _, -, -, sh', l⟩ := lim δ d0
    obtain ⟨W, m, m', n1, n2⟩ := exists_common_near_place_of_two_sheets hp rc.1 sh sh' (mul_pos r0 d0)
    have n3 : ‖s W‖ ≤ ‖ρ‖ * δ := by rwa [hs, PadicComplex.norm_extends]
    have n4 : X.ev W (k.τ 0) ≠ 0 := fun o => n1 (by rw [(mem_and_eval_affine_parameter e m.1.1 (Y W m).2.1).2, o, mul_zero, add_zero])
    refine ⟨⟨W, Y W m⟩, n4, le_of_mul_le_mul_left ((ns ⟨W, Y W m⟩).ge.trans n3) r0, ((F ⟨W, Y W m⟩ m n4).2 a a').trans ?_⟩
    calc _ ≤ ‖s W‖ * (A * (‖s W‖ ^ j * (‖ρ‖ * δ)) + ‖q‖ * (δ * ‖s W‖ ^ j)) := by
          gcongr
          · refine (h W m).1.trans ?_
            rw [pow_succ]; gcongr
          · exact l W m'
      _ = _ := by rw [ns ⟨W, Y W m⟩]; ring
  obtain ⟨γ, eγ⟩ : M.j (k.τ 0) ^ (j + 1 + 1) ∣ (d * η * d.adjugate) 0 1 := by
    simp only [Matrix.mul_apply]
    exact Finset.dvd_sum fun _ _ => (Finset.dvd_sum fun _ _ => (dv _ _).mul_left _).mul_right _
  have F' : ∀ W : k.Y, W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b → X.ev W (k.τ 0) ≠ 0 → ‖X.ev W (k.τ 0)‖ ^ (j + 1 + 1) * ‖M.e W (ε * γ)‖ = ‖s W‖ * (‖q‖ * ‖cr X t ψ c W‖) := fun W m n => by
    rw [← (F W m n).1, eγ, map_mul, map_mul, map_pow, (i.2 W).1 m, one_mul, M.ej _ tau_zero_mem_Rb, norm_mul, norm_pow, PadicComplex.norm_extends]
  have mx := norm_le_of_bound_on_unit_circle hp M z g (ε * γ) (K := ‖ρ‖ * (‖q‖ * (A * ‖ρ‖ ^ j))) (by positivity) fun W o => by
    by_cases m : W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b
    · have a := F' W m (norm_pos_iff.1 (o ▸ one_pos))
      have a' := (h W m).2
      rw [ns, o, mul_one] at a a'
      rw [one_pow, one_mul] at a
      rw [a]; gcongr
    · rw [map_mul, (i.2 W).2 m, zero_mul, norm_zero]; positivity
  have n0 := ns ⟨W₀, Y _ w₀⟩
  have a := (F' ⟨W₀, Y _ w₀⟩ w₀ fun o => s0 (by simpa [o] using n0)).ge.trans (mul_le_mul_of_nonneg_left ((norm_e_le_norm M _ _).trans mx) (by positivity))
  refine le_of_mul_le_mul_left ?_ (mul_pos (norm_pos_iff.2 s0) q0)
  calc _ = ‖s W₀‖ * (‖q‖ * ‖cr X t ψ c W₀‖) * ‖ρ‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right a r0.le
    _ = _ := by rw [n0]; ring
end ProPGrothendieck.HyperbolicCurves
