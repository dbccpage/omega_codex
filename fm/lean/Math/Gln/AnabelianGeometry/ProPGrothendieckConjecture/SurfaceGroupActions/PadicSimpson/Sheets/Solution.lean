import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Sheets.CosetRepresentatives
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} {M : CompletedChartRing c} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {V : X.ValuationRings} {ρ : Qb p} {b : X.Ω} {ε : M.A}
abbrev geometricChartGroup (c : AnnulusChart X) : Subgroup c.G := (X.PointwiseFixingSubgroup X.ConstantField₃).subgroupOf c.G
def geometricChartGroupInclusion (c : AnnulusChart X) : geometricChartGroup c →* X.Au := c.G.subtype.comp (geometricChartGroup c).subtype
theorem mem_fixer_insert_iff_mem_chartGroup (h : IsChartInSheetDisc t B J c V ρ b) (s : X.Au) : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) ↔ s ∈ c.G ∧ s ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := by
  obtain ⟨-, -, hR, z, r, -, -, e⟩ := h
  have r0 : X.c r ≠ 0 := fun h0 => hR.1 (by rw [e, h0, zero_mul, add_zero]; exact isAlgebraic_algebraMap z)
  rw [mem_Fx_insert_Cs_iff, mem_chartGroup_iff_fixes_coord, mem_Fx_iff_forall_apply_eq, ClosedCurveField.ConstantField₃, Set.forall_mem_range]
  refine and_congr_left fun k => ?_
  rw [e, map_add, map_mul, k, k, add_right_inj, mul_right_inj' r0]
theorem mem_fixer_insert_of_mem_sheetGroup (h : IsChartInSheetDisc t B J c V ρ b) {s : X.Au} (hs : s ∈ J) : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) :=
  mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 (h.2.1 hs) t rfl, fun a => mem_Fx_iff_forall_apply_eq.1 (h.2.2.1.2.2.1 hs) _ ⟨a, rfl⟩⟩
theorem smul_mem_sheet_of_mem_sheetGroup (h : IsChartInSheetDisc t B J c V ρ b) {s : X.Au} (hs : s ∈ J) {W : X.ValuationRings} (m : W ∈ SheetPlacesOverDisc X t V ρ b) : s • W ∈ SheetPlacesOverDisc X t V ρ b := by
  refine ⟨smul_mem_PP_of_mem_Fx_insert_Cs (mem_fixer_insert_of_mem_sheetGroup h hs) m.1, ?_⟩
  have hb := ((h.1.2.2.2.1 _ m.1.2.2).2.2 W ⟨m.1.1, m.1.2.1, rfl⟩).1
  have := ev_smul_apply_of_fixes_c m.1.1 (mem_Fx_insert_Cs_iff.1 (mem_fixer_insert_of_mem_sheetGroup h hs)).2 hb
  rw [h.1.2.2.1 s hs] at this
  rw [this]; exact m.2
theorem mem_placesOver_closedBall_of_mem_chartPlaces (h : IsChartInSheetDisc t B J c V ρ b) {W : X.ValuationRings} (m : W ∈ c.Y) : W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖) := by
  obtain ⟨-, -, -, z, r, h1, h2, e⟩ := h
  have k := mul_mem (c_mem_valuationSubring m.1 r) m.2.1
  refine ⟨m.1, e ▸ add_mem (c_mem_valuationSubring m.1 z) k, ?_⟩
  have : X.ev W t = z + r * X.ev W (c.τ 0) := by rw [e, place_ev_add m.1 (c_mem_valuationSubring m.1 z) k, placeValue_const m.1, place_ev_c_mul m.1 _ m.2.1]
  rw [mem_closedBall_iff_norm, this, add_sub_right_comm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) m.2.2.2.1).trans h2
theorem eval_smul_idempotent_eq_one_or_zero (h : ChartRingElementCondition t B J c M V ρ b ε) (s : c.G) (W : c.Y) : (s.1⁻¹ • W.1 ∈ SheetPlacesOverDisc X t V ρ b → M.e W (s • ε) = 1) ∧ (s.1⁻¹ • W.1 ∉ SheetPlacesOverDisc X t V ρ b → M.e W (s • ε) = 0) := by
  have m := smul_mem_Y_of_mem_G s⁻¹.2 W.2
  rw [M.eq s ⟨_, m⟩ W _ (smul_inv_smul s.1 W.1).symm]
  exact ⟨fun k => by rw [(h.2 ⟨_, m⟩).1 k, ← map_one (zC p), galois_smul_zC], fun k => by rw [(h.2 ⟨_, m⟩).2 k, ← map_zero (zC p), galois_smul_zC]⟩
theorem exists_inv_smul_mem_sheet (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (h : IsChartInSheetDisc t B J c V ρ b) (W : c.Y) : ∃ s : geometricChartGroup c, s.1.1⁻¹ • W.1 ∈ SheetPlacesOverDisc X t V ρ b := by
  have m := mem_placesOver_closedBall_of_mem_chartPlaces h W.2
  obtain ⟨W', k, e⟩ := (h.1.2.2.2.1 _ m.2.2).2.1
  obtain ⟨s, hs, q⟩ := (((ev p X hp).2 t h.2.2.1.1).2.1 (X.ev W t)).2 W' ⟨k.1.1, k.1.2.1, e⟩ W ⟨m.1, m.2.1, rfl⟩
  obtain ⟨a, a'⟩ := (mem_fixer_insert_iff_mem_chartGroup h s).1 hs
  exact ⟨⟨⟨s, a⟩, a'⟩, by rw [← q]; simpa using k⟩
theorem norm_le_one_of_chartRingElementCondition (h : ChartRingElementCondition t B J c M V ρ b ε) : ‖ε‖ ≤ 1 := (M.nm _ _).2 fun W => by
  by_cases k : W.1 ∈ SheetPlacesOverDisc X t V ρ b
  · rw [(h.2 W).1 k, norm_one]
  · rw [(h.2 W).2 k, norm_zero]; exact zero_le_one
theorem auxElement_mem (h : IsChartInSheetDisc t B J c V ρ b) (s : geometricChartGroup c) {W : X.ValuationRings} (k : W ∈ SheetPlacesOverDisc X t V ρ b) (k' : s.1.1⁻¹ • W ∈ SheetPlacesOverDisc X t V ρ b) : s.1.1 ∈ J :=
  h.1.2.2.2.2 _ ((mem_fixer_insert_iff_mem_chartGroup h _).2 ⟨s.1.2, s.2⟩) _ k' (by simpa using k)
theorem mem_sheetGroup_of_norm_smul_sub_le (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (h : ChartRingElementCondition t B J c M V ρ b ε) (s : geometricChartGroup c) (hs : ‖s • ε - (1 : geometricChartGroup c) • ε‖ ≤ 1 / 2) : s.1.1 ∈ J := by
  obtain ⟨W0⟩ : Nonempty c.Y := not_isEmpty_iff.1 fun e => by
    have := (M.nm 0 (-1)).2 fun W => e.elim W
    norm_num at this
  obtain ⟨g, hg⟩ := exists_inv_smul_mem_sheet ev hp h.1 W0
  let W : c.Y := ⟨_, smul_mem_Y_of_mem_G g.1⁻¹.2 W0.2⟩
  refine auxElement_mem h.1 s hg (by_contra fun k => ?_)
  have := (M.nm _ _).1 hs W
  rw [one_smul, map_sub, (h.2 W).1 hg, show s • ε = s.1 • ε from rfl, (eval_smul_idempotent_eq_one_or_zero h s.1 W).2 k] at this
  norm_num at this
theorem isCosetIdempotentDecomposition_of_finiteIndex (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (h : ChartRingElementCondition t B J c M V ρ b ε) (f : (J.comap (geometricChartGroupInclusion c)).FiniteIndex) : IsCosetIdempotentDecomposition (J.comap (geometricChartGroupInclusion c)) ε := by
  refine ⟨f, M.inj fun W => ?_, fun s hs => M.inj fun W => ?_, fun s hs => M.inj fun W => ?_, fun x hx => M.inj fun W => ?_⟩
  · by_cases k : W.1 ∈ SheetPlacesOverDisc X t V ρ b
    · rw [map_mul, (h.2 W).1 k, one_mul]
    · rw [map_mul, (h.2 W).2 k, zero_mul]
  · have hs : s.1.1 ∈ J := hs
    by_cases k : W.1 ∈ SheetPlacesOverDisc X t V ρ b
    · rw [(h.2 W).1 k]; exact (eval_smul_idempotent_eq_one_or_zero h s.1 W).1 (smul_mem_sheet_of_mem_sheetGroup h.1 (J.inv_mem hs) k)
    · rw [(h.2 W).2 k]; exact (eval_smul_idempotent_eq_one_or_zero h s.1 W).2 fun k' => k (by simpa using smul_mem_sheet_of_mem_sheetGroup h.1 hs k')
  · by_cases k : W.1 ∈ SheetPlacesOverDisc X t V ρ b
    · rw [map_mul, map_zero, show s • ε = s.1 • ε from rfl, (eval_smul_idempotent_eq_one_or_zero h s.1 W).2 fun k' => hs (auxElement_mem h.1 s k k'), mul_zero]
    · rw [map_mul, (h.2 W).2 k, zero_mul, map_zero]
  · obtain ⟨s, hs⟩ := exists_inv_smul_mem_sheet ev hp h.1 W
    have := congrArg (M.e W) (hx s)
    rwa [map_mul, show s • ε = s.1 • ε from rfl, (eval_smul_idempotent_eq_one_or_zero h s.1 W).1 hs, one_mul] at this
end
theorem exists_solution_on_sheet : W0 → H1 → ForAllCharts₂ fun p _ X c => ∀ (M : CompletedChartRing c) t B J V ρ b ε, ChartRingElementCondition t B J c M V ρ b ε →
  (∀ a : M.A, (∀ s : c.G, s.1 ∈ J → ε * s • a = ε * a) → ∃ a', ModelElementCondition c M a' ∧ ε * a' = ε * a ∧ ‖a'‖ ≤ ‖ε * a‖) ∧
  (∀ (k : c.G → M.A) (δ : ℝ), IsContinuousMatrixCocycle₂ J c M (fun s => !![1, k s; 0, 1]) → (∀ s : c.G, s.1 ∈ J → ‖ε * k s‖ ≤ δ) → ∃ a β, ‖a‖ ≤ p ^ 6 * δ ∧ ‖β‖ ≤ p ^ 6 * δ ∧ ModelElementCondition c M β ∧
    ∀ s : c.G, s.1 ∈ J → ε * k s = ε * (s • a - a + (c.κ s : ℚ_[p]) • β)) ∧
  ∀ n (u : _ → Matrix (Fin n) (Fin n) M.A) (δ : ℝ), 0 ≤ δ → δ * p ^ 12 ≤ 1 → IsContinuousMatrixCocycle₂ J c M u → (∀ s : c.G, s.1 ∈ J → ∀ i j, ‖ε * (u s - 1) i j‖ ≤ δ) → ∃ d η : Matrix (Fin n) (Fin n) M.A,
    (∀ i j, ‖(d - 1) i j‖ ≤ p ^ 6 * δ ∧ ‖η i j‖ ≤ p ^ 6 * δ ∧ ModelElementCondition c M (η i j)) ∧ ∀ s : c.G, s.1 ∈ J → ε • (u s * d.map (s • ·)) = ε • (d * exp ((c.κ s : ℚ_[p]) • η)) := by
  rintro ⟨-, -, cp, tx, -, -, ev, ku, -, -, -, -, -, ti, -⟩ h1 p _ X hp c M t B J V ρ b ε h
  have T := (ti p X hp c M).1.top M cp (geometricChartGroupInclusion c) fun _ => rfl
  obtain ⟨N0, n0, k0⟩ := T.con ε (1 / 2) (by norm_num)
  have l0 : N0 ≤ J.comap (geometricChartGroupInclusion c) := fun s hs => mem_sheetGroup_of_norm_smul_sub_le ev hp h s (k0 s hs)
  have I := isCosetIdempotentDecomposition_of_finiteIndex ev hp h (have := (T.bas.2.1 _ n0).2; Subgroup.finiteIndex_of_le l0)
  have G : ∀ s : c.G, s.1 ∈ J → s ∈ geometricChartGroup c := fun s hs => h.1.2.2.1.2.2.1 hs
  have cn : ∀ n (u : _ → Matrix (Fin n) (Fin n) M.A), IsContinuousMatrixCocycle₂ J c M u → ∀ i j, IsContinuousAtOne {N | ∃ U ⊆ c.UnramifiedElements, c.IsFiniteStableSet U ∧ N = (X.PointwiseFixingSubgroup U).comap (geometricChartGroupInclusion c)} (idempotentInduction (J.comap (geometricChartGroupInclusion c)) ε fun s => u s.1 i j) := by
    intro n u hu i j
    refine cn_of_invariant_approx I T.iso (norm_le_one_of_chartRingElementCondition h) _ _ ((1 : Matrix _ _ M.A) i j) (fun g => by rw [Matrix.one_apply]; split_ifs <;> simp) fun δ hδ => ?_
    obtain ⟨S, o, f, k⟩ := hu.2 δ hδ
    obtain ⟨U, s, st, o'⟩ := ((ku p X hp c).2.1 S f).1
    obtain ⟨N, n, l⟩ := T.bas.2.2 _ n0 _ ⟨U, o' o, st, rfl⟩
    exact ⟨N, n, (T.bas.2.1 _ n).1, fun g hg => l0 (l hg).1, fun g hg => k g.1 ⟨l0 (l hg).1, Fx_antitone s (l hg).2⟩ i j⟩
  refine ⟨fun a ha => ⟨_, fun s hs => smul_idempotentInduction_const I a (fun g hg => ha g.1 hg) ⟨s, hs⟩, mul_idempotentInduction_of_mem I _ 1 (one_mem _), norm_idempotentInduction_le I T.iso _ _ _ fun _ => le_rfl⟩,
    fun k δ hk hδ => ?_, fun n u δ d0 d1 hu hδ => ?_⟩
  · obtain ⟨a, β, a1, a2, a3⟩ := (h1 p _ M.A _ _ _ _ _ hp T).2 (idempotentInduction (J.comap (geometricChartGroupInclusion c)) ε fun s => k s.1) δ
      (idempotentInduction_cocycle I _ fun s hs s' hs' => by
        have := congrFun (congrFun (hk.1 s.1 s'.1 hs hs') 0) 1
        simp [Matrix.mul_apply, Fin.sum_univ_two] at this
        rw [add_comm]; exact this)
      (cn _ _ hk 0 1) fun s => norm_idempotentInduction_le I T.iso _ _ _ fun q => hδ _ (cosetRepCocycle_mem _ q s)
    refine ⟨a, β, a1, by simpa using a2, fun s hs => (a3 ⟨s, hs⟩).1, fun s hs => ?_⟩
    exact (mul_idempotentInduction_of_mem I (fun s => k s.1) ⟨s, G s hs⟩ hs).symm.trans (congrArg (ε * ·) (a3 ⟨s, G s hs⟩).2)
  · obtain ⟨d, θ, Θ, D, a⟩ := tx p _ M.A _ _ _ _ _ _ δ n (fun s => Matrix.of fun i j => idempotentInduction (J.comap (geometricChartGroupInclusion c)) ε (fun s => u s.1 i j) s) hp T d0 d1
      (idempotentInduction_matrix_mul I (fun s => u s.1) fun s hs s' hs' => hu.1 s.1 s'.1 hs hs') (cn _ _ hu) fun s i j => by
        rw [Matrix.sub_apply, Matrix.of_apply, idempotentInduction_sub_fixed I _ _ _ (fun g => by rw [Matrix.one_apply]; split_ifs <;> simp)]
        exact norm_idempotentInduction_le I T.iso _ _ _ fun q => hδ _ (cosetRepCocycle_mem _ q s) i j
    refine ⟨d, θ, fun i j => ⟨(a i j).1, by simpa using (a i j).2.1, fun s hs => congrFun (congrFun (D.1 ⟨s, hs⟩).1 i) j⟩, fun s hs => ?_⟩
    have e := D.2.2.2 ⟨s, G s hs⟩ 0 (by simp) (by
      have : X.χ s.1 = 1 := by rw [ClosedCurveField.χ, MonoidHom.comp_apply, (res_eq_one_iff_fixes_Cs (s := s.1)).2 (G s hs), map_one]
      change _ = ((X.χ s.1 : ℤ_[p]) : ℚ_[p])
      simp [this])
    rw [PadicInt.coe_zero, zero_smul, exp_zero, mul_one] at e
    refine Eq.trans ?_ (congrArg (ε • ·) e)
    rw [← smul_mul_assoc, ← smul_mul_assoc]
    congr 1
    ext i j
    exact (mul_idempotentInduction_of_mem I (fun s => u s.1 i j) ⟨s, G s hs⟩ hs).symm
end ProPGrothendieck.PadicSimpsonCocycles
