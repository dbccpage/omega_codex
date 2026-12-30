import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.ChartImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.OneHole

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
section
variable {p : ℕ} [Fact p.Prime]
theorem exists_value_set_of_chart {X : ClosedCurveField p} (c : AnnulusChart X) {t : X.Ω} (ht : Transcendental (Qb p) t) (h : ∃ a b : Qb p, t = X.c a + X.c b * c.τ 0 ∨ t = X.c a + X.c b / c.τ 0) :
    ∃ (Y : Set (Qb p)) (a : Qb p), IsAffinoidOrLineDomain p Y ∧ (∀ V ∈ c.Y0, X.ev V t ∈ Y ∧ X.ev V t ≠ a) ∧
      ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → t ∈ V → X.ev V t ≠ a → X.ev V t ∈ Y → V ∈ c.Y0 := by
  obtain ⟨a, b, h⟩ := h
  have b0 : b ≠ 0 := fun e => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, by simpa [e, eq_comm] using h⟩)
  have cb : X.c b ≠ 0 := (_root_.map_ne_zero _).2 b0
  have u : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → t ∈ V → (t - X.c a) / X.c b ∈ V ∧ X.ev V ((t - X.c a) / X.c b) = (X.ev V t - a) / b := fun V v m => by
    have := div_mem_and_ev_div v (sub_mem m (c_mem_valuationSubring v a)) (c_mem_valuationSubring v b) (by rwa [placeValue_const v])
    rwa [place_ev_sub v m (c_mem_valuationSubring v a), placeValue_const v, placeValue_const v] at this
  have w : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ x ∈ V, t = X.c a + X.c b * x → X.ev V t = a + b * X.ev V x := fun V v x m e => by
    have := mul_mem (c_mem_valuationSubring v b) m
    rw [e, place_ev_add v (c_mem_valuationSubring v a) this, placeValue_const v, place_ev_c_mul v _ m]
  have r : ∀ x : Qb p, (a + b * x - a) / b = x := fun x => by field_simp; ring
  have r' : ∀ x : Qb p, x ≠ 0 → a + b * x ≠ a := fun x n => by simp [b0, n]
  rcases h with h | h
  · have e : (t - X.c a) / X.c b = c.τ 0 := by rw [h]; field_simp; ring
    refine ⟨_, a, isAffinoidOrLineDomain_affine_preimage (isAffinoidOrLineDomain_chartDomain c) a b0, fun V m => ?_, fun V v m n k => ?_⟩
    · have j := w V m.1 _ m.2.1 h
      exact ⟨by rw [j, Set.mem_ofPred_eq, r]; exact m.2.2.1, j ▸ r' _ m.2.2.2⟩
    · obtain ⟨i, j⟩ := u V v m
      rw [e] at i j
      exact ⟨v, i, j ▸ ⟨k, div_ne_zero (sub_ne_zero.2 n) b0⟩⟩
  · have e : ((t - X.c a) / X.c b)⁻¹ = c.τ 0 := by rw [h, add_sub_cancel_left, div_right_comm, div_self cb, one_div, inv_inv]
    obtain ⟨Y, hY, eY⟩ := exists_Af_mem_iff_inv_mem_Z c
    refine ⟨_, a, isAffinoidOrLineDomain_affine_preimage hY a b0, fun V m => ?_, fun V v m n k => ?_⟩
    · obtain ⟨i', j'⟩ := inv_mem_and_ev_inv m.1 m.2.1 m.2.2.2
      have j := w V m.1 _ i' (div_eq_mul_inv (X.c b) _ ▸ h)
      rw [j'] at j
      exact ⟨by rw [j, Set.mem_ofPred_eq, r, eY _ (inv_ne_zero m.2.2.2), inv_inv]; exact m.2.2.1, j ▸ r' _ (inv_ne_zero m.2.2.2)⟩
    · obtain ⟨i', j'⟩ := u V v m
      have n' := div_ne_zero (sub_ne_zero.2 n) b0
      obtain ⟨i, j⟩ := inv_mem_and_ev_inv v i' (j' ▸ n')
      rw [e] at i j
      rw [j'] at j
      exact ⟨v, i, j ▸ ⟨(eY _ n').1 k, inv_ne_zero n'⟩⟩
theorem norm_io₂ (z : Qb p) : ‖io p z‖ = ‖z‖ := PadicComplex.norm_extends p z
theorem exists_isClosed_preimage_io_of_af {Y : Set (Qb p)} (h : IsAffinoidOrLineDomain p Y) : ∃ W : Set ℂ_[p], IsClosed W ∧ (∀ z, io p z ∈ W ↔ z ∈ Y) ∧ ∀ a : ℂ_[p], a ≠ 0 → A.IsClosedDiscsLessOpenDiscs (W ∩ closedBall 0 ‖a‖) := by
  obtain ⟨S, T, h0, rfl⟩ := h
  refine ⟨{z | (∀ q ∈ S, ‖io p q.2‖ ≤ ‖z - io p q.1‖) ∧ ∀ q ∈ T, ‖z - io p q.1‖ ≤ ‖io p q.2‖}, ?_, fun z => ?_, fun a a0 => ?_⟩
  · simp only [Set.setOf_and, Set.setOf_forall]
    exact (isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop))
  · simp only [Set.mem_ofPred_eq, ← map_sub, norm_io₂]
  · refine ⟨insert (0, a) (T.image fun q => (io p q.1, io p q.2)), S.image fun q => (io p q.1, io p q.2), Finset.insert_nonempty _ _, ?_, ?_⟩
    · simp only [Finset.forall_mem_insert, Finset.forall_mem_image]
      exact ⟨a0, fun q m => (_root_.map_ne_zero _).2 (h0 q (Or.inr m))⟩
    · ext z
      simp only [Finset.forall_mem_insert, Finset.forall_mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_closedBall_iff_norm]
      tauto
theorem exists_exterior_subset_of_af {Y : Set (Qb p)} (h : IsAffinoidOrLineDomain p Y) : ∃ M : ℝ, ∀ z ∈ Y, M < ‖z‖ → ∀ w, M < ‖w‖ → w ∈ Y := by
  obtain ⟨S, T, -, rfl⟩ := h
  obtain ⟨M, hM⟩ := ((S ∪ T).finite_toSet.image fun q => ‖q.1‖ + ‖q.2‖).bddAbove
  have k : ∀ q, q ∈ S ∨ q ∈ T → ∀ w : Qb p, M < ‖w‖ → ‖q.2‖ < ‖w - q.1‖ := fun q m w l => by
    have := hM ⟨q, by simpa using m, rfl⟩
    have := norm_sub_norm_le w q.1
    dsimp only at *
    linarith
  exact ⟨M, fun z m l w l' => ⟨fun q n => (k q (Or.inl n) w l').le, fun q n => absurd (m.2 q n) (k q (Or.inr n) z l).not_ge⟩⟩
theorem exists_cov_closedBall_and_compl_ball {ι : Type} [Finite ι] {B : Set (Qb p)} (hB : B.Finite) (Y : ι → Set (Qb p)) (hY : ∀ i, IsAffinoidOrLineDomain p (Y i)) (cv : ∀ z ∉ B, ∃ i, z ∈ Y i) (R : Set ℂ_[p] → Prop)
    (hR : ∀ W i, (∀ z, io p z ∈ W → z ∈ Y i) → R W) : ∃ a : ℂ_[p], a ≠ 0 ∧ A.Cov R (closedBall 0 ‖a‖) ∧ R (ball 0 ‖a‖)ᶜ := by
  have := Fintype.ofFinite ι
  choose W c e ch using fun i => exists_isClosed_preimage_io_of_af (hY i)
  choose M hM using fun i => exists_exterior_subset_of_af (hY i)
  obtain ⟨N, hN⟩ := (Set.finite_range M).bddAbove
  obtain ⟨N', hN'⟩ := (hB.image norm).bddAbove
  obtain ⟨z, hz⟩ := NormedField.exists_lt_norm (Qb p) (max 0 (max N N'))
  simp only [max_lt_iff] at hz
  obtain ⟨i, m⟩ := cv z fun b => (hN' ⟨z, b, rfl⟩).not_gt hz.2.2
  have a0 : io p z ≠ 0 := (_root_.map_ne_zero _).2 (norm_pos_iff.1 hz.1)
  have l := (hN ⟨i, rfl⟩).trans_lt hz.2.1
  refine ⟨io p z, a0, ⟨Finset.univ.image fun j => W j ∩ closedBall 0 ‖io p z‖, ?_, fun t mt => ?_⟩, hR _ i fun w k => hM i z m l w ?_⟩
  · simp only [Finset.forall_mem_image]
    exact fun j _ => ⟨ch j _ a0, hR _ j fun w k => (e j w).1 k.1⟩
  · have d : Dense (Set.range (io p) \ io p '' B) :=
      Dense.diff_finite (UniformSpace.Completion.denseRange_coe (α := Qb p) : DenseRange ((↑) : Qb p → ℂ_[p])) (hB.image _)
    have : t ∈ ⋃ j, W j := by
      refine closure_minimal ?_ (isClosed_iUnion_of_finite c) (d t)
      rintro _ ⟨⟨w, rfl⟩, n⟩
      obtain ⟨j, k⟩ := cv w fun b => n ⟨w, b, rfl⟩
      exact Set.mem_iUnion.2 ⟨j, (e j w).2 k⟩
    obtain ⟨j, k⟩ := Set.mem_iUnion.1 this
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), k, mt⟩
  · simp only [Set.mem_compl_iff, mem_ball_zero_iff, norm_io₂, not_lt] at k
    exact l.trans_le k
theorem exists_cov_closedBall_of_punctured {ι : Type} [Finite ι] {B : Set (Qb p)} (hB : B.Finite) (Y : ι → Set (Qb p)) (a : ι → Qb p) (hY : ∀ i, IsAffinoidOrLineDomain p (Y i)) (cv : ∀ z ∉ B, ∃ i, z ∈ Y i ∧ z ≠ a i)
    (R : Set ℂ_[p] → Prop) (hR : ∀ W i, (∀ z ∉ B, io p z ∈ W → z ∈ Y i ∧ z ≠ a i) → R W) : ∃ a : ℂ_[p], a ≠ 0 ∧ A.Cov R (closedBall 0 ‖a‖) ∧ R (ball 0 ‖a‖)ᶜ := by
  have k : ∀ i, ∃ U : Bool → Set (Qb p), (∀ s, IsAffinoidOrLineDomain p (U s) ∧ ∃ j, ∀ z ∉ B, z ∈ U s → z ∈ Y j ∧ z ≠ a j) ∧ ∀ z ∈ Y i, ∃ s, z ∈ U s := fun i => by
    by_cases b : a i ∈ B
    · exact ⟨fun _ => Y i, fun _ => ⟨hY i, i, fun z n m => ⟨m, fun e => n (e ▸ b)⟩⟩, fun z m => ⟨true, m⟩⟩
    · obtain ⟨j, m, n⟩ := cv _ b
      obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 ((isOpen_of_isAffinoidOrLineDomain (hY j)).inter (isOpen_compl_singleton (x := a j))) (a i) ⟨m, n⟩
      obtain ⟨ε, e0, er⟩ := NormedField.exists_norm_lt (Qb p) r0
      have e1 := norm_pos_iff.1 e0
      refine ⟨fun s => bif s then Y i ∩ {z | ‖ε‖ ≤ ‖z - a i‖} else {z | ‖z - a i‖ ≤ ‖ε‖}, fun s => ?_, fun z m => ?_⟩
      · cases s
        · exact ⟨isAffinoidOrLineDomain_closedBall _ e1, j, fun z _ l => hr (mem_ball_iff_norm.2 (lt_of_le_of_lt l er))⟩
        · refine ⟨isAffinoidOrLineDomain_inter (hY i) (isAffinoidOrLineDomain_compl_ball _ e1), i, fun z _ l => ⟨l.1, fun e => ?_⟩⟩
          have : ‖ε‖ ≤ ‖z - a i‖ := l.2
          rw [e, sub_self, norm_zero] at this
          exact this.not_gt e0
      · rcases le_total ‖ε‖ ‖z - a i‖ with l | l
        · exact ⟨true, m, l⟩
        · exact ⟨false, l⟩
  choose U hU cU using k
  refine exists_cov_closedBall_and_compl_ball hB (fun q : ι × Bool => U q.1 q.2) (fun q => (hU q.1 q.2).1) (fun z n => ?_) R fun W q h => ?_
  · obtain ⟨i, m, -⟩ := cv z n
    obtain ⟨s, k⟩ := cU i z m
    exact ⟨(i, s), k⟩
  · obtain ⟨j, k⟩ := (hU q.1 q.2).2
    exact hR W j fun z n m => k z n (h z m)
theorem vl_io_eq_io_ev {X : ClosedCurveField p} {V : X.ValuationRings} {f : X.Ω} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (m : f ∈ V) : A.vl (io p) f V = io p (X.ev V f) := by
  have h : ∃ c : Qb p, V.valuation (f - algebraMap (Qb p) X.Ω c) < 1 := ⟨_, valuation_sub_placeValue_lt_one v m⟩
  rw [A.vl, dif_pos h, ev_eq_of_valuation_sub_c_lt_one v h.choose_spec]
end
theorem chartsAsValueSets_of : SenTheoryCharts.PlaceValuesAndConjugacy → A.DiscDomainNormalFormMaximumPrinciple → ChartsAsValueSets := by
  intro ev _ p _ X hp t B n c ⟨hB, sh, ht, cv, _⟩
  refine ⟨?_, fun V f v m => vl_io_eq_io_ev v m, fun R hR => ?_⟩
  · ext V
    refine and_congr Pl_Qb_iff_Pl_padic Iff.rfl |>.trans (and_congr_right fun v => and_congr_right fun m => ?_)
    rw [vl_io_eq_io_ev v m, Finset.mem_image]
    simp [(io p).injective.eq_iff]
  · choose Y a hY h1 h2 using fun i => exists_value_set_of_chart (c i) ht (sh i)
    refine exists_cov_closedBall_of_punctured hB Y a hY (fun z b => ?_) R fun W i h => hR W i fun V m => ?_
    · obtain ⟨V, v, m, e⟩ := (((ev p X hp).2 t ht).2.1 z).1
      have e : X.ev V t = z := e
      have : V ∈ ⋃ i, (c i).Y0 := cv ▸ ⟨v, m, e ▸ b⟩
      obtain ⟨i, k⟩ := Set.mem_iUnion.1 this
      exact ⟨i, e ▸ h1 i V k⟩
    · obtain ⟨⟨v, m, b⟩, w⟩ := m
      obtain ⟨k, l⟩ := h _ b (vl_io_eq_io_ev v m ▸ w)
      exact h2 i V v m l k
end ProPGrothendieck.SurfaceActionLimitTower.J
