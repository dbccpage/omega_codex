import Gln.AnabelianGeometry.RiemannExistence.Assembly.OneVariable.TraceTransfer

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric Filter Topology Set Polynomial
open scoped Classical

namespace WirtingerWeakHolomorphy

theorem bound3 {a b w A Aq C' X : ℝ} {dη dq : ℕ} (hb : 0 ≤ b) (hw : 0 ≤ w) (hA : 0 ≤ A)
    (hAq : 0 ≤ Aq) (hX : 1 ≤ X) (h1 : a ≤ A * X ^ dη) (h2 : b ≤ Aq * X ^ dq) (h3 : w ≤ C' * X) :
    a * b * w ≤ A * Aq * C' * X ^ (dη + dq + 1) := by
  have hX0 : 0 ≤ X := by linarith
  have hp1 : 0 ≤ A * X ^ dη := mul_nonneg hA (pow_nonneg hX0 _)
  have hp2 : 0 ≤ Aq * X ^ dq := mul_nonneg hAq (pow_nonneg hX0 _)
  calc a * b * w ≤ (A * X ^ dη) * (Aq * X ^ dq) * (C' * X) :=
        mul_le_mul (mul_le_mul h1 h2 hb hp1) h3 hw (mul_nonneg hp1 hp2)
    _ = A * Aq * C' * X ^ (dη + dq + 1) := by ring

theorem exists_function_on_cover_polynomial_growth {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S} (hc : Cov S Y p)
    (Z : Finset ℂ) (c : Y → ℂ) :
    ∃ f : Y → ℂ, IsHolomorphicOnCover p univ f ∧ (∀ y, ((p y : Base S) : ℂ) ∈ Z → f y = c y) ∧
      ∃ L : Set ℂ, IsCompact L ∧ (∀ z ∈ L, z ∉ S) ∧ ∃ δ > 0, (∀ s ∈ S, ∀ z ∈ ball s δ, z ∉ L) ∧
      ∃ B : ℝ, ∃ M : ℕ, ∀ y, ((p y : Base S) : ℂ) ∉ L →
        ‖f y‖ ≤ B * (1 + ‖((p y : Base S) : ℂ)‖) ^ M := by
  have hS := hc.fin
  have pc : Continuous (fun y => ((p y : Base S) : ℂ)) := continuous_subtype_val.comp hc.cov.continuous
  obtain ⟨Z', hZ'⟩ : ∃ Z' : Finset ℂ, Z' = Z.filter (fun z => z ∉ S) := ⟨_, rfl⟩
  have hZm : ∀ z, z ∈ Z' ↔ z ∈ Z ∧ z ∉ S := fun z => by rw [hZ', Finset.mem_filter]
  obtain ⟨η, hη⟩ : ∃ η : ℂ[X], η = ∏ s ∈ hS.toFinset, (X - C s) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ[X], q = ∏ w ∈ Z', (X - C w) := ⟨_, rfl⟩
  have hηe : ∀ z, η.eval z = ∏ s ∈ hS.toFinset, (z - s) := fun z => by
    rw [hη, eval_prod]; simp
  have hqe : ∀ z, q.eval z = ∏ w ∈ Z', (z - w) := fun z => by
    rw [hq, eval_prod]; simp
  have hη0 : ∀ z, z ∉ S → η.eval z ≠ 0 := by
    intro z hz
    rw [hηe]
    exact Finset.prod_ne_zero_iff.2 fun s hs => sub_ne_zero.2 fun h => hz (h ▸ hS.mem_toFinset.1 hs)
  have hq0 : ∀ z, q.eval z = 0 ↔ z ∈ Z' := by
    intro z
    rw [hqe, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨w, hw, h⟩; rw [sub_eq_zero.1 h]; exact hw
    · intro h; exact ⟨z, h, sub_self z⟩
  have hηroot : ∀ s ∈ S, η.IsRoot s := by
    intro s hs
    rw [IsRoot.def, hηe]
    exact Finset.prod_eq_zero (hS.mem_toFinset.2 hs) (sub_self s)
  obtain ⟨χ, hχ, hχs, hχZ⟩ := cutoff hc (↑Z' : Set ℂ) Z'.finite_toSet
    (Set.disjoint_left.2 fun z hz hzS => ((hZm z).1 (Finset.mem_coe.1 hz)).2 hzS)
    (fun y => c y / η.eval ((p y : Base S) : ℂ))
  have hloc : ∀ y, ((p y : Base S) : ℂ) ∈ Z' → ∀ᶠ y' in 𝓝 y, dbarOnCover p χ y' = 0 := by
    intro y hy
    filter_upwards [(hχZ y (Finset.mem_coe.2 hy)).eventually_nhds] with y' hy'
    exact dbarOnCover_eq_zero_of_eventually_const hc hy'
  obtain ⟨g, hgdef⟩ : ∃ g : Y → ℂ, g = fun y => dbarOnCover p χ y / q.eval ((p y : Base S) : ℂ) :=
    ⟨_, rfl⟩
  have hgq : ∀ y, g y * q.eval ((p y : Base S) : ℂ) = dbarOnCover p χ y := by
    intro y
    rw [hgdef]
    by_cases h : q.eval ((p y : Base S) : ℂ) = 0
    · rw [h, mul_zero, (hloc y ((hq0 _).1 h)).self_of_nhds]
    · exact div_mul_cancel₀ _ h
  have hgsupp : Function.support g ⊆ tsupport χ := by
    intro y hy
    by_contra hn
    apply hy
    rw [hgdef]
    show dbarOnCover p χ y / q.eval ((p y : Base S) : ℂ) = 0
    rw [(IneqAux.dzOnCover_and_dbarOnCover_eq_zero_of_notMem_tsupport hc hn).2, zero_div]
  have hgs : HasCompactSupport g := hχs.mono' hgsupp
  have htsg : tsupport g ⊆ tsupport χ := closure_minimal hgsupp (isClosed_tsupport _)
  have hgsm : SmoothY p g := by
    intro V s hs
    have hd := dbar_contDiffOn hs.1 (hχ V s hs)
    intro x hx
    refine ContDiffAt.contDiffWithinAt ?_
    have hgs_eq : ∀ z ∈ V, (g ∘ s) z = dbar (χ ∘ s) z / q.eval z := by
      intro z hz
      rw [Function.comp_apply, hgdef]
      show dbarOnCover p χ (s z) / q.eval ((p (s z) : Base S) : ℂ) = _
      rw [dbarOnCover_apply_section hc hs χ hz, hs.2.2.2 z hz]
    by_cases hqx : q.eval x = 0
    · have hxZ : ((p (s x) : Base S) : ℂ) ∈ Z' := by rw [hs.2.2.2 x hx]; exact (hq0 x).1 hqx
      have hcs : ContinuousAt s x := hs.2.2.1.continuousAt (hs.1.mem_nhds hx)
      have h0 : g ∘ s =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
        filter_upwards [hcs.eventually (hloc (s x) hxZ)] with z hz
        rw [Function.comp_apply, hgdef]
        show dbarOnCover p χ (s z) / _ = 0
        rw [hz, zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq h0
    · have hinv : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => (q.eval z)⁻¹) x :=
        (poly_contDiff q).contDiffAt.inv hqx
      have h1 : g ∘ s =ᶠ[𝓝 x] fun z => dbar (χ ∘ s) z * (q.eval z)⁻¹ := by
        filter_upwards [hs.1.mem_nhds hx] with z hz
        rw [hgs_eq z hz, div_eq_mul_inv]
      exact ((hd.contDiffAt (hs.1.mem_nhds hx)).mul hinv).congr_of_eventuallyEq h1

  obtain ⟨u, huloc, hui, hu⟩ := solve_dbar hc g hgsm hgs
  have hlocIntegrableDiff : LocIntY p univ (fun y => χ y - q.eval ((p y : Base S) : ℂ) * u y) := by
    intro V s hs hsW
    have h1 : LocallyIntegrableOn (χ ∘ s) V :=
      ((IneqAux.continuous_dzOnCover_and_dbarOnCover hc hχ).1.comp_continuousOn hs.2.2.1).locallyIntegrableOn hs.1.measurableSet
    have h2 := (huloc V s hs hsW).continuousOn_mul
      ((q.continuous.comp pc).comp_continuousOn hs.2.2.1) hs.1.isLocallyClosed
    exact h1.sub h2
  obtain ⟨F0, hF0, hyp152⟩ := weyl_Y hc univ isOpen_univ _ hlocIntegrableDiff
    (fun a ha has _ => weak_f0 hc q hχ hχs hgq hu a ha has)
  obtain ⟨W1, hW1⟩ : ∃ W1 : Set Y, W1 = (tsupport g)ᶜ := ⟨_, rfl⟩
  have hW1o : IsOpen W1 := by rw [hW1]; exact (isClosed_tsupport g).isOpen_compl
  have hUweak : ∀ a : Y → ℂ, SmoothY p a → HasCompactSupport a → tsupport a ⊆ W1 →
      ∫ z, fibreTrace₂ p (fun y => u y * dbarOnCover p a y) z = 0 := by
    intro a ha has hsub
    rw [hu a ha has]
    have h0 : (fun y => g y * a y) = fun _ => (0 : ℂ) := funext fun y => by
      by_cases hy : a y = 0
      · rw [hy, mul_zero]
      · have hyW : y ∈ W1 := hsub (subset_tsupport _ hy)
        rw [hW1] at hyW
        rw [image_eq_zero_of_notMem_tsupport hyW, zero_mul]
    rw [h0]
    simp [complexTrace_zero]
  obtain ⟨U, hU1, hUae⟩ := weyl_Y hc W1 hW1o u (fun V s hs _ => huloc V s hs (subset_univ _)) hUweak
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℂ, k0 ∉ S := hS.infinite_compl.nonempty
  obtain ⟨K, hK⟩ : ∃ K : Set ℂ, K = (fun y => ((p y : Base S) : ℂ)) '' tsupport χ ∪ {k0} := ⟨_, rfl⟩
  have hKc : IsCompact K := by rw [hK]; exact (hχs.isCompact.image pc).union isCompact_singleton
  have hK0 : K.Nonempty := ⟨k0, by rw [hK]; exact Or.inr rfl⟩
  have hKS : ∀ z ∈ K, z ∉ S := by
    rw [hK]
    rintro z (⟨y, -, rfl⟩ | hz)
    · exact (p y).2
    · rw [Set.mem_singleton_iff.1 hz]; exact hk0
  have hKχ : ∀ y, ((p y : Base S) : ℂ) ∉ K → y ∉ tsupport χ := fun y hy h => by
    rw [hK] at hy; exact hy (Or.inl ⟨y, h, rfl⟩)
  have hKW1 : ∀ y, ((p y : Base S) : ℂ) ∉ K → y ∈ W1 := fun y hy => by
    rw [hW1]; exact fun h => hKχ y hy (htsg h)
  have hWo : IsOpen {y : Y | ((p y : Base S) : ℂ) ∉ K} := hKc.isClosed.isOpen_compl.preimage pc
  have hu'hol : IsHolomorphicOnCover p {y : Y | ((p y : Base S) : ℂ) ∉ K} (fun y => if y ∈ W1 then U y else u y) :=
    isHolomorphicOnCover_congr (isHolomorphicOnCover_mono hU1 hWo fun y hy => hKW1 y hy) fun y hy => by
      show U y = if y ∈ W1 then U y else u y
      rw [if_pos (hKW1 y hy)]
  have hu'int : Integrable (fun z : ℂ =>
      trY p (fun y => ‖(if y ∈ W1 then U y else u y)‖ ^ 2) z / (1 + ‖(z : ℂ)‖ ^ 2)) := by
    refine hui.congr ?_
    filter_upwards [tr_transfer hc hW1o hUae] with z hz
    rw [hz]
  obtain ⟨C0, hC0⟩ := growth hc K hKc hK0 _ hu'hol hu'int
  have hUb : ∀ y, ((p y : Base S) : ℂ) ∉ K →
      ‖U y‖ * min 1 (infDist ((p y : Base S) : ℂ) (S ∪ K)) ≤ C0 * (1 + ‖((p y : Base S) : ℂ)‖) := by
    intro y hy
    have := hC0 y hy
    rwa [if_pos (hKW1 y hy)] at this
  have heqOutsideCompact : ∀ y, ((p y : Base S) : ℂ) ∉ K → F0 y = -(q.eval ((p y : Base S) : ℂ) * U y) := by
    intro y hy
    have := eq_of_sec hc q hW1o (isClosed_tsupport χ).isOpen_compl hF0 hU1 hyp152 hUae (κ := 0)
      (fun y' hy' => image_eq_zero_of_notMem_tsupport hy') (hKW1 y hy) (hKχ y hy)
    rw [this, zero_sub]
  refine ⟨fun y => η.eval ((p y : Base S) : ℂ) * F0 y, isHolomorphicOnCover_polynomial_mul hc η hF0, ?_, ?_⟩
  · intro y hy
    have hyZ' : ((p y : Base S) : ℂ) ∈ Z' := (hZm _).2 ⟨hy, (p y).2⟩
    obtain ⟨N, hNsub, hNo, hyN⟩ := eventually_nhds_iff.1 (hχZ y (Finset.mem_coe.2 hyZ'))
    have hy1 : y ∈ W1 := by
      rw [hW1, mem_compl_iff, notMem_tsupport_iff_eventuallyEq]
      filter_upwards [hloc y hyZ'] with y' hy'
      rw [hgdef]
      show dbarOnCover p χ y' / _ = 0
      rw [hy', zero_div]
    have := eq_of_sec hc q hW1o hNo hF0 hU1 hyp152 hUae hNsub hy1 hyN
    rw [(hq0 _).2 hyZ', zero_mul, sub_zero] at this
    show η.eval ((p y : Base S) : ℂ) * F0 y = c y
    rw [this, mul_div_assoc', mul_div_cancel_left₀ _ (hη0 _ (p y).2)]
  · obtain ⟨Aη, hAη0, hAη⟩ := poly_bound η η.natDegree le_rfl
    obtain ⟨Aq, hAq0, hAq⟩ := poly_bound q q.natDegree le_rfl
    have hAs : ∀ s : ℂ, ∃ A : ℝ, 0 ≤ A ∧
        ∀ z, ‖(η /ₘ (X - C s)).eval z‖ ≤ A * (1 + ‖z‖) ^ η.natDegree :=
      fun s => poly_bound _ _ (by rw [natDegree_divByMonic _ (monic_X_sub_C s)]; omega)
    choose As hAs0 hAs using hAs
    have hsum0 : 0 ≤ ∑ s ∈ hS.toFinset, As s := Finset.sum_nonneg fun s _ => hAs0 s
    have hε : ∀ s ∈ S, 0 < infDist s (K ∪ (S \ {s})) := by
      intro s hs
      refine ((hKc.isClosed.union (hS.subset diff_subset).isClosed).notMem_iff_infDist_pos
        (hK0.mono subset_union_left)).1 ?_
      rintro (h | h)
      · exact hKS s h hs
      · exact h.2 (Set.mem_singleton s)
    have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 / 2 ∧ ∀ s ∈ S, 2 * δ < infDist s (K ∪ (S \ {s})) := by
      refine (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)).and
        ((eventually_all_finite hS).2 fun s hs => ?_)
      have ht : Tendsto (fun δ : ℝ => 2 * δ) (𝓝 0) (𝓝 0) := by
        exact (continuous_const.mul continuous_id : Continuous fun δ : ℝ => 2 * δ).tendsto' 0 0 (by simp)
      exact ht.eventually (gt_mem_nhds (hε s hs))
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 2 ∧ ∀ s ∈ S, 2 * δ < infDist s (K ∪ (S \ {s})) :=
      nhdsWithin_le_nhds h1
    have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ, ⟨hδ1, hδS⟩, hδ0⟩ := (h2.and h3).exists
    obtain ⟨R1, hR1⟩ := (hS.isCompact.union hKc).isBounded.subset_closedBall (0 : ℂ)
    have hR1n : ∀ t ∈ S ∪ K, ‖t‖ ≤ R1 := fun t ht => by simpa using hR1 ht
    refine ⟨closedBall 0 (R1 + 1) ∩ ⋂ s ∈ S, {z : ℂ | δ ≤ ‖z - s‖},
      (isCompact_closedBall 0 (R1 + 1)).inter_right
        (isClosed_biInter fun s _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm),
      ?_, δ, hδ0, ?_, (Aη + ∑ s ∈ hS.toFinset, As s) * Aq * max C0 0,
      η.natDegree + q.natDegree + 1, ?_⟩
    · intro z hz hzS
      have h := mem_iInter₂.1 hz.2 z hzS
      simp only [mem_setOf_eq, sub_self, norm_zero] at h
      linarith
    · intro s hs z hz hzL
      have h := mem_iInter₂.1 hzL.2 s hs
      simp only [mem_setOf_eq] at h
      rw [mem_ball, dist_eq_norm] at hz
      linarith
    · intro y hyL
      obtain ⟨z, hz⟩ : ∃ z, ((p y : Base S) : ℂ) = z := ⟨_, rfl⟩
      have hKy : z ∉ K → ‖U y‖ * min 1 (infDist z (S ∪ K)) ≤ C0 * (1 + ‖z‖) := fun h => by
        rw [← hz] at h ⊢; exact hUb y h
      have hFy : z ∉ K → F0 y = -(q.eval z * U y) := fun h => by
        rw [← hz] at h ⊢; exact heqOutsideCompact y h
      show ‖η.eval ((p y : Base S) : ℂ) * F0 y‖ ≤ _
      rw [hz] at hyL ⊢
      have hX : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
      have hC'0 : 0 ≤ max C0 0 := le_max_right _ _
      have hB : ∀ A, A ≤ Aη + ∑ s ∈ hS.toFinset, As s →
          A * Aq * max C0 0 * (1 + ‖z‖) ^ (η.natDegree + q.natDegree + 1) ≤
          (Aη + ∑ s ∈ hS.toFinset, As s) * Aq * max C0 0 * (1 + ‖z‖) ^ (η.natDegree + q.natDegree + 1) :=
        fun A hA => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hA hAq0) hC'0) (pow_nonneg (by linarith) _)
      have hnotL : ¬ (‖z‖ ≤ R1 + 1 ∧ ∀ s ∈ S, δ ≤ ‖z - s‖) := by
        rintro ⟨h1, h2⟩
        exact hyL ⟨mem_closedBall_zero_iff.2 h1, mem_iInter₂.2 fun s hs => h2 s hs⟩
      by_cases norms_le_uniformBound : R1 + 1 < ‖z‖
      · have hzK : z ∉ K := fun h => by have := hR1n z (Or.inr h); linarith
        have hr : min 1 (infDist z (S ∪ K)) = 1 := min_eq_left
          ((le_infDist (hK0.mono subset_union_right)).2 fun t ht => by
            have := hR1n t ht
            rw [dist_eq_norm]
            linarith [norm_sub_norm_le z t])
        have hUy : ‖U y‖ ≤ max C0 0 * (1 + ‖z‖) := by
          have := hKy hzK
          rw [hr, mul_one] at this
          exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
        rw [hFy hzK, norm_mul, norm_neg, norm_mul, ← mul_assoc]
        exact (bound3 (norm_nonneg _) (norm_nonneg _) hAη0 hAq0 hX (hAη z) (hAq z) hUy).trans
          (hB Aη (le_add_of_nonneg_right hsum0))
      · push_neg at hnotL
        obtain ⟨s, hs, hzs⟩ := hnotL (le_of_not_gt norms_le_uniformBound)
        have hsS : s ∈ hS.toFinset := hS.mem_toFinset.2 hs
        have hfar : ∀ t ∈ K ∪ (S \ {s}), 2 * δ < dist s t := fun t ht =>
          (hδS s hs).trans_le (infDist_le_dist_of_mem ht)
        have hzK : z ∉ K := fun h => by
          have := hfar z (Or.inl h)
          rw [dist_comm, dist_eq_norm] at this
          linarith
        have hr : ‖z - s‖ ≤ min 1 (infDist z (S ∪ K)) := le_min (by linarith)
          ((le_infDist (hK0.mono subset_union_right)).2 fun t ht => by
            by_cases hts : t = s
            · rw [hts, dist_eq_norm]
            · have ht' : t ∈ K ∪ (S \ {s}) := by
                rcases ht with h | h
                · exact Or.inr ⟨h, fun h' => hts h'⟩
                · exact Or.inl h
              have h1 := hfar t ht'
              have h2 := dist_triangle s z t
              rw [dist_comm s z, dist_eq_norm z s] at h2
              linarith)
        have hUy : ‖U y‖ * ‖z - s‖ ≤ max C0 0 * (1 + ‖z‖) :=
          (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans ((hKy hzK).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [norm_nonneg z])))
        have hηs : η.eval z = (z - s) * (η /ₘ (X - C s)).eval z := by
          conv_lhs => rw [← mul_divByMonic_eq_iff_isRoot.2 (hηroot s hs)]
          rw [eval_mul, eval_sub, eval_X, eval_C]
        rw [hFy hzK, hηs]
        have hn : ‖(z - s) * (η /ₘ (X - C s)).eval z * -(q.eval z * U y)‖ =
            ‖(η /ₘ (X - C s)).eval z‖ * ‖q.eval z‖ * (‖U y‖ * ‖z - s‖) := by
          rw [norm_mul, norm_mul, norm_neg, norm_mul]; ring
        rw [hn]
        exact (bound3 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hAs0 s) hAq0 hX
          (hAs s z) (hAq z) hUy).trans (hB (As s)
            ((Finset.single_le_sum (fun t _ => hAs0 t) hsS).trans (le_add_of_nonneg_left hAη0)))

end WirtingerWeakHolomorphy

end NonPolarizableAndCovers

end
