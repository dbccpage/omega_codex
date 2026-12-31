import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.ApproximateEigenvectors

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArthurParameters.Change.Cusp
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan Arithmetic
open _root_.ArthurParameters.Spectrum.Induce hiding cut cell act dot conv sum
open GaussianFoundations.Ideles (Place arch cube Idele)
open scoped AdeleRing Pointwise MatrixGroups ENNReal
variable {ι ι' n R S E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field E]
  [NumberField E] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
variable {A K J X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {m : Measure X} {m' : Measure Y}

theorem TendstoZeroL2.of_le {e b : ℕ → X → ℝ≥0∞} (me : ∀ k, Measurable (e k)) (h : ∃ c ≠ ⊤, ∀ k, ∫⁻ x, b k x ^ 2 ∂m ≤ c)
    (le : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x, e k x ≤ ε * b k x) : TendstoZeroL2 m e := by
  obtain ⟨c, fin, h⟩ := h
  refine ⟨e, le_rfl, me, ENNReal.tendsto_nhds_zero.2 fun η pos => ?_⟩
  obtain ⟨ε, p, lt⟩ := ENNReal.exists_nnreal_pos_mul_lt fin pos.ne'
  filter_upwards [le (NNReal.sqrt ε) (by simpa)] with k le
  refine (lintegral_mono fun x => pow_le_pow_left' (le x) 2).trans ?_
  simp only [mul_pow, ← ENNReal.coe_pow, NNReal.sq_sqrt]
  grw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, h, lt]

theorem exists_shell (f : X → ℝ≥0∞) {D : ℕ → Set X} (h : ∀ j, MeasurableSet (D j)) (anti : Antitone D) (N : ℕ) :
    ∃ j ≤ N, N * ∫⁻ x in D j \ D (j + 1), f x ∂m ≤ ∫⁻ x in D 0, f x ∂m := by
  obtain ⟨j, mem, le⟩ := (Finset.Iic N).exists_min_image (fun j => ∫⁻ x in D j \ D (j + 1), f x ∂m) (by simp)
  refine ⟨j, by simpa using mem, le_trans ?_ (lintegral_mono_set (s := ⋃ j ∈ Finset.Iic N, D j \ D (j + 1)) (Set.iUnion₂_subset fun j _ _ k => anti j.zero_le k.1))⟩
  rw [lintegral_biUnion_finset (((pairwise_disjoint_on _).2 fun i j lt => Set.disjoint_left.2 fun _ p q => p.2 (anti lt q.1)).set_pairwise _) fun j _ => (h j).diff (h _)]
  exact le_trans (by rw [nsmul_eq_mul]; gcongr; simp) (Finset.card_nsmul_le_sum _ _ _ le)

variable [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [Group K] {pl : K →* A} {I : Subgroup K} {O : J → Finset (K ⧸ I)} {ζ : J → ℂ}
  [MulAction A X] [MulAction A Y] [MeasurableConstSMul A X] [SMulInvariantMeasure A X m]

theorem IsApproxEigenSequence.cut (w : IsApproxEigenSequence pl O ζ m') {p : X → Y} (mp : Measurable p) (equi : ∀ (g : A) x, p (g • x) = g • p x) {D : ℝ → Set X}
    (mD : ∀ r, MeasurableSet (D r)) (anti : Antitone D) (inj : ∀ f : Y → ℝ≥0∞, Measurable f → ∫⁻ x in D 1, f (p x) ∂m ≤ ∫⁻ y, f y ∂m')
    (lip : ∀ Z : Set A, IsCompact Z → ∃ c, ∀ z ∈ Z, ∀ r, ∀ x ∈ D r, z • x ∈ D (r - c)) {s : X → X} (ms : Measurable s)
    (level : ∀ j ∈ I, ∀ x, s (pl j • x) = s x) (mem : ∀ r x, s x ∈ D r ↔ x ∈ D r)
    (small : ∀ V ∈ 𝓝 (1 : A), ∃ r, ∀ x ∈ D r, ∃ j ∈ I, ∃ h ∈ V, s x = pl j • h • x) {δ} (pos : 0 < δ)
    (mass : ∀ r, ∃ᶠ k in atTop, δ ≤ ∫⁻ x in D r, ‖w.f k (p x)‖ₑ ^ 2 ∂m) :
    ∃ w : IsApproxEigenSequence pl O ζ m, (∀ k x y, s x = s y → w.f k x = w.f k y) ∧ ¬TendstoZeroL2 m (‖w.f · ·‖ₑ) := by
  classical
  obtain ⟨c, fin, bound⟩ := w.bounded
  have (t : ℕ) : ∃ k ≥ t, ∃ r : ℝ, 1 + t ≤ r ∧ δ ≤ ∫⁻ x in D r, ‖w.f k (p x)‖ₑ ^ 2 ∂m ∧ t ^ 2 * ∫⁻ x in D (r - t) \ D (r + t), w.b k (p x) ^ 2 ∂m ≤ c := by
    obtain ⟨k, le, h⟩ := frequently_atTop.1 (mass (1 + 2 * (t ^ 2 : ℕ) * t + t)) t
    obtain ⟨j, l, sh⟩ := exists_shell (m := m) (fun x => w.b k (p x) ^ 2) (D := fun j => D (1 + 2 * j * t)) (fun _ => mD _) (fun _ _ _ => anti (by gcongr)) (t ^ 2)
    refine ⟨k, le, 1 + 2 * j * t + t, by simp; positivity, h.trans (lintegral_mono_set (anti (by gcongr))),
      le_trans ?_ ((inj _ ((w.measurable' k).pow_const 2)).trans (bound k))⟩
    simpa [show (1 + 2 * j * t + t + t : ℝ) = 1 + 2 * (j + 1) * t by ring] using sh
  choose k hk r hr big thin using this
  have tk : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  let T (t : ℕ) := D (r t - t) \ D (r t + t)
  have mT (t) : MeasurableSet (T t) := (mD _).diff (mD _)
  have sub (t : ℕ) : D (r t) ⊆ D 1 := anti (by linarith [hr t, t.cast_nonneg (α := ℝ)])
  let B (t : ℕ) (x) := (D 1).indicator (w.b (k t) <| p ·) x + t * (T t).indicator (w.b (k t) <| p ·) x
  let F (z : A) (t x) := if z • x ∈ D (r t) then w.f (k t) (p x) else 0
  let Φ (t x) := F 1 t (s x)
  have mb (t) := (w.measurable' (k t)).fun_comp mp
  have mF (z t) : Measurable (F z t) := .ite (measurable_const_smul z (mD _)) ((w.measurable _).comp mp) measurable_const
  have mΦ (t) : Measurable (Φ t) := (mF 1 t).comp ms
  have sq {U} (h : MeasurableSet U) (f : X → ℝ≥0∞) : ∫⁻ x, U.indicator f x ^ 2 ∂m = ∫⁻ x in U, f x ^ 2 ∂m := by simp [← lintegral_indicator h, Set.indicator_apply]
  have bounded : ∃ c ≠ ⊤, ∀ t, ∫⁻ x, B t x ^ 2 ∂m ≤ c := ⟨3 * (c + c), by finiteness, fun t => by
    refine (lintegral_add_sq ((mb t).indicator (mD 1))).trans ?_
    simp only [mul_pow]
    grw [lintegral_const_mul' _ _ (by simp), sq (mD 1), sq (mT t), thin t, inj _ ((w.measurable' _).pow_const 2), bound]⟩
  have val (ε) (pos : 0 < ε) : ∀ᶠ q : A × ℕ in 𝓝 1 ×ˢ atTop, ∀ x, ∃ y,
      ‖y - w.f (k q.2) (p x)‖ₑ ≤ ε * w.b (k q.2) (p x) ∧ Φ q.2 (q.1 • x) = if q.1 • x ∈ D (r q.2) then y else 0 := by
    obtain ⟨U, hU, _, ev, near⟩ := eventually_prod_iff.1 (w.smooth ε pos)
    obtain ⟨V, hV, mul⟩ := exists_nhds_one_split hU
    obtain ⟨r₀, small⟩ := small V hV
    filter_upwards [Eventually.prod_mk hV ((tk.eventually ev).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop r₀))] with ⟨h, t⟩ ⟨a, b, le⟩ x
    by_cases d : h • x ∈ D (r t)
    · obtain ⟨j, hj, g, hg, e⟩ := small _ (anti (by linarith [hr t]) d)
      exact ⟨_, near (mul g hg h a) b (p x), by simp only [Φ, F, one_smul, mem]; simp only [e, equi, w.level hj, mul_smul]⟩
    exact ⟨w.f (k t) (p x), by simp [Φ, F, mem, d]⟩
  have edge {Z : Set A} (c : IsCompact Z) : ∀ᶠ t in atTop, ∀ z ∈ Z, ∀ x ∉ T t, z • x ∈ D (r t) ↔ x ∈ D (r t) := by
    obtain ⟨c, h⟩ := lip _ (c.union c.inv)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop c] with t le z hz x no
    have nn := t.cast_nonneg (α := ℝ)
    replace no := not_and_not_right.1 no
    exact ⟨fun d => anti (by linarith) (no (anti (b := r t - c) (by linarith) (by simpa using h z⁻¹ (.inr (by simpa)) _ _ d))),
      fun d => anti (by linarith) (h z (.inl hz) _ _ (no (anti (by linarith) d)))⟩
  have key (z ε) (pos : 0 < ε) : ∀ᶠ q : A × ℕ in 𝓝 1 ×ˢ atTop, ∀ x, ‖Φ q.2 (q.1 • x) - F z q.2 x‖ₑ ≤ ε * B q.2 x := by
    obtain ⟨V, cV, hV⟩ := exists_compact_mem_nhds (1 : A)
    obtain ⟨N, lt⟩ := ENNReal.exists_nat_mul_gt pos.ne' (b := 2) (by simp)
    filter_upwards [val ε pos, Eventually.prod_mk hV ((edge (cV.insert z)).and (eventually_ge_atTop N))] with ⟨h, t⟩ val ⟨a, edge, le⟩ x
    obtain ⟨y, near, e⟩ := val x
    dsimp only at *
    by_cases d : x ∈ T t
    · have l := (enorm_add_le _ _).trans (add_le_add near (w.le (k t) (p x)))
      rw [sub_add_cancel] at l
      refine enorm_sub_le.trans ((add_le_add (le_trans (by rw [e]; split_ifs <;> simp) l) (le_trans (by simp only [F]; split_ifs <;> simp) (w.le (k t) (p x)))).trans ?_)
      simp only [B, Set.indicator_of_mem d, Set.indicator_of_mem (anti (le_sub_iff_add_le.2 (hr t)) d.1)]
      grw [add_assoc, ← two_mul, lt, le]; exact le_of_eq (by ring)
    simp only [e, F, edge h (.inr a) x d, edge z (.inl rfl) x d]
    split_ifs with h
    exacts [by simpa [B, d, sub t h], by simp]
  have fades (z) : TendstoZeroL2 m fun t x => ‖Φ t x - F z t x‖ₑ :=
    .of_le (fun t => ((mΦ t).sub (mF z t)).enorm) bounded fun ε pos => by simpa only [one_smul] using (key z ε pos).curry.self_of_nhds
  obtain ⟨N, hN⟩ := eventually_atTop.1 (key 1 1 one_pos).curry.self_of_nhds
  have tN := tendsto_add_atTop_nat N
  have shift {e} {k : ℕ → ℕ} (t : Tendsto k atTop atTop) : TendstoZeroL2 m e → TendstoZeroL2 m fun t => e (k t) := fun ⟨f, a, b, c⟩ => ⟨(f <| k ·), (a <| k ·), (b <| k ·), c.comp t⟩
  refine ⟨⟨(Φ <| · + N), fun t x => 2 * B (t + N) x, fun _ => mΦ _, fun _ => (((mb _).indicator (mD 1)).add (((mb _).indicator (mT _)).const_mul _)).const_mul _, ?_,
    fun t x => ?_, fun h t x => congrArg (F 1 _) (level _ h x), fun ε pos => ?_, fun μ => shift (e := fun t x => ‖defect pl (O μ) (ζ μ) (Φ t) x‖ₑ) tN ?_⟩,
    fun t x y => congrArg (F 1 _), fun h => ?_⟩
  · obtain ⟨c, fin, le⟩ := bounded
    exact ⟨2 ^ 2 * c, by finiteness, fun t => by simp only [mul_pow]; grw [lintegral_const_mul' _ _ (by simp), le]⟩
  · rw [← sub_add_cancel (Φ _ x) (F 1 (t + N) x), two_mul]
    refine (enorm_add_le _ _).trans (add_le_add (by simpa using hN (t + N) (by simp) x) (le_add_right ?_))
    by_cases d : x ∈ D (r (t + N))
    exacts [by simp [F, d, sub _ d, w.le], by simp [F, d]]
  · filter_upwards [(tendsto_id.prodMap tN).eventually ((key 1 ε pos).and ((key 1 ε pos).curry.self_of_nhds.prod_inr _))] with q h x
    rw [mul_left_comm, two_mul]
    simpa using enorm_sub_le.trans (add_le_add (h.1 x) (h.2 x))
  · obtain ⟨e, le, me, t⟩ := w.eigen μ
    have : TendstoZeroL2 m fun t => (D 1).indicator (e (k t) <| p ·) :=
      ⟨_, le_rfl, fun t => ((me _).comp mp).indicator (mD 1), tendsto_nhds_bot_mono' (t.comp tk) fun t => (sq (mD 1) _).trans_le (inj _ ((me _).pow_const 2))⟩
    refine (((TendstoZeroL2.sum (s := O μ) fun y _ => (fades (pl y.out⁻¹)⁻¹).smul (pl y.out⁻¹)).add
      ((fades 1).mul (c := ‖ζ μ‖ₑ) enorm_ne_top)).add this).mono fun t x => ?_
    grw [← enorm_sum_le, ← enorm_mul, ← enorm_sub_le]
    simp only [F, inv_smul_smul, one_smul]
    by_cases d : x ∈ D (r t)
    · grw [Set.indicator_of_mem (sub t d), ← le (k t) (p x)]
      refine le_of_eq_of_le (congrArg _ ?_) (enorm_add_le _ _)
      simp only [d, ite_true, defect, Finset.sum_sub_distrib, equi]; ring
    simp only [d, ite_false, sub_zero, defect, le_self_add]
  refine pos.not_ge (ge_of_tendsto' ((h.add (shift tN (fades 1))).mono (e' := fun t => (D (r (t + N))).indicator (‖w.f (k (t + N)) <| p ·‖ₑ)) fun t x => ?_).tendsto
    fun t => (big _).trans (sq (mD _) _).ge)
  refine le_trans ?_ enorm_sub_le
  by_cases d : x ∈ D (r (t + N)) <;> simp [F, d]

end ArthurParameters.Change.Cusp
