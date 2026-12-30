import Gln.GaussianModel.FiniteCovers.Converse.Directions.RoundedCoordinates
import Gln.GaussianModel.FiniteCovers.Converse.Directions.LeafCoefficients

namespace FiniteCoverTheory.Converse.Coords
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Entropy Directions Filter Topology Real
open scoped Pointwise

variable {Z : Flow} {γ : Z →ₜ* GalQ} {Fr : Nat.Primes → Z → Prop} {K : Coords γ Fr} {L : Lin} [World L] {C : Constants L} {G : Gauss C}
  {ι : ℂˣ →ₜ* Z}

theorem Common.blindness {n ε l J step e φ} {M : Model G (K.Ω n)} (c : K.Common M ε l J step e φ) (large : 14 ≤ ε * √√n) :
    BlindNegFlagPairingRules (fun k => φ (M.neg k)) √n (ε * n) := by
  have key {y z : L.SubspaceFlag} {α : Type} {k : _ → α} (cy : y.In (C ·)) (oy : y.In (On G.sites ·)) (cz : z.In (C ·)) (oz : z.In (On G.sites ·))
      (d : d2 (y + z) (M.neg k) ≤ 7 * √√n) : φ y + φ z - ε * n ≤ φ (M.neg k) := by
    have a := c.le_add (fun t => ⟨cy t, oy t⟩) fun t => ⟨cz t, oz t⟩
    have b := c.lipschitz (fun t => ⟨cy.add cz (isLat_class _) (C.ample.closed _) t, oy.add oz (isLat_class _) (On.closed _ _) t⟩)
      fun t => ⟨M.const_neg k t, M.on_neg k t⟩
    grw [d] at b
    have : 14 * √√n * √n ≤ ε * n := by
      grw [large, mul_assoc ε, mul_self_sqrt (sqrt_nonneg _), mul_assoc, mul_self_sqrt n.cast_nonneg]
    linarith
  refine ⟨by rw [M.neg_of_injective Function.injective_id, c.zero], fun h => congrArg φ (M.neg_congr h), fun h => ?_, fun {_ _ _ k _ k₁} h => ?_⟩
  · exact key (M.const_neg _) (M.on_neg _) (M.const_neg _) (M.on_neg _)
      (by simpa [M.neg_of_injective Function.injective_id] using M.d2_neg_add_neg h)
  · linarith [c.positive k, key (k := k₁) (M.const_flag _) (M.on_flag _) (M.const_neg _) (M.on_neg _) (by simpa using M.d2_flag_add_neg h)]

theorem HasCommon.not_hasFrames (h : K.HasCommon G ι) {J e} (he : ‖e‖ = 1) {D : Set ℂ} (dense : Dense D)
    (frames : ∀ step ∈ D, ∀ θ, HasFrames (form K ι) K.m (J + 1) Prod.fst e (step, θ)) : False := by
  have pos : 0 < (20 * ((J + 1 : ℕ) + 1) : ℝ)⁻¹ := by positivity
  replace h := h (J + 1) e
  generalize (20 * ((J + 1 : ℕ) + 1) : ℝ)⁻¹ = r at h pos
  have op : IsOpen {s : ℂ | 0 < s.re ∧ ‖s‖ < r} :=
    (isOpen_lt continuous_const Complex.continuous_re).and (isOpen_lt continuous_norm continuous_const)
  obtain ⟨step₀, good, mem⟩ := dense.exists_mem_open op ⟨(r / 2 : ℝ), by simp [pos, abs_of_pos]⟩
  have cpt := Z.isCompact_preimage_pos (isCompact_Icc (a := -1) (b := 1))
  have := eventually_compact (l := atTop ×ˢ 𝓝 step₀) (Q := fun q θ => ∃ W c S, Directions.Frame (form K ι (q.2, θ)) K.m (J + 1) q.2 e q.1 W c S)
    (cpt.prod cpt) fun θ _ =>
      ((tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)).eventually (frames _ good θ)
  obtain ⟨B, near, hB⟩ := (this.curry.and (eventually_ge_atTop 0)).exists
  obtain ⟨O, sub, o, m⟩ := eventually_nhds_iff.1 (near.and (op.mem_nhds mem))
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt (one_half_pos (α := ℝ)) (2 * K.s + 6)
  have root : Tendsto (fun n : ℕ => √n) atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n, ⟨M, φ, z, g, step, hs, hz, c⟩, blind, large, hn⟩ := ((h O he o ⟨_, m⟩ (fun s m => (sub s m).2) ε hε).and <|
    (root.eventually (blind_eventually_le_fst_or_le_snd K.s K.m J.succ_pos hB)).and <|
      (((tendsto_sqrt_atTop.comp root).const_mul_atTop hε).eventually_ge_atTop 14).and (eventually_gt_atTop 0)).exists
  obtain ⟨W, v, S, F⟩ := (sub step hs).1 (z, g * Z.real (-Z.pos g)) ⟨abs_le.1 hz, by simp⟩
  have same (t) : z * (g * ι (expUnit t) * g⁻¹) = leaf ι (z, g * Z.real (-Z.pos g)) t := by
    rw [leaf, mul_assoc g (Z.real _), Z.real_comm]; group
  have := mul_lt_mul_of_pos_right small (Nat.cast_pos.2 hn)
  obtain l | l := blind (K.adic (γ (leaf ι (z, g * Z.real (-Z.pos g)) 0)⁻¹)) F (c.blindness large) (by positivity) fun k i lt h =>
    (neg_mul ..).ge.trans <| c.blind lt fun t a b => by unfold word; rw [same, adic_leaf]; exact h t a b
  · linarith [c.real]
  · linarith [c.adic]

theorem HasCommon.fewCharacters (h : K.HasCommon G ι) : K.FewCharacters ι := fun X H => by
  refine ⟨fun zero => not_lt.1 fun many => ?_, fun w eq => not_lt.1 fun many => ?_⟩
  · refine h.not_hasFrames norm_one (dense_steps (-{p ∈ X.toFinset | p.1 = p.2})) fun step inj θ =>
      hasFrames_of_zero (continuous_form K ι) continuous_fst ⟨0, (2 * ·.1), fun p m s => ?_⟩ norm_one (by rwa [Finset.card_neg]) (Nat.le_succ _) inj
        ((range_combo_mono (Finset.neg_subset_neg (Finset.filter_subset ..))).trans (range_le_realised H)) (by simpa)
    have : p.1 = p.2 := by simp_all
    rw [char, ← Complex.exp_add, div_one, Complex.re_eq_add_conj]
    congr 1; simp [this]; ring
  · refine h.not_hasFrames Complex.norm_I (dense_steps (-X.toFinset)) fun step inj θ =>
      hasFrames_of_all (continuous_form K ι) continuous_fst ⟨-w, fun p => (p.1 - p.2) * .I, fun p m s => ?_⟩ Complex.norm_I (by simpa)
        (Nat.le_succ _) inj (range_le_realised H) (dot_form_mem H)
    rw [char, ← Complex.exp_add, ← eq (-p) (by simpa using m)]
    congr 1; apply Complex.ext <;> simp <;> ring

end FiniteCoverTheory.Converse.Coords
