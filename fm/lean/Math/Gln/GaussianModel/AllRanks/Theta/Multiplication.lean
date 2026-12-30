import Gln.GaussianModel.AllRanks.Theta.MultiplicationAtPoint
import Gln.GaussianModel.AllRanks.SmallDirections.TranslationNorm
namespace Grand.FarHeight
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology 𝔸 Far Scalar Theta
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n N M : ℕ} [HasField n] {c R κ v δ : ℝ} (H : FarHeight W n) (w : Pos) (ψ : ContinuousProfile n)

noncomputable def mul : H.world.Map Unit Unit := Classical.epsilon fun f => H.limit.To (fun k => (H.mulTerm w ψ k).graph) f.graph

noncomputable abbrev polys (v : ℝ) : H.world.Sub Unit := H.model w (0, v)

theorem term_zero (v k) : H.term w 0 (0, v) k = (H.frame w k).polys Unit (v / w) := by
  rw [term, monomial, Acts.model_of_nonpos _ (by simp)]
  conv_lhs => rw [← H.image_change w k, Lin.Map.preimage_image, (Lin.Map.injective_iff _).1 (Auto.bijective _).1, sup_bot_eq]

theorem to_polys (v) : H.limit.To (fun k => (H.frame w k).polys Unit (v / w)) (H.polys w v) := (H.to_model w _).congr (.of_forall (H.term_zero w v))

theorem neutral_polys (v) : Neutral (H.polys w v) := neutral_iff_le.2 <| (H.to_polys w v).ht_le <| .of_forall fun k =>
  ((H.frame w k).neutral_polys (κ := Unit) (v := v / w)).imp_right fun e => by simp [e]

theorem rk_polys (p : 0 ≤ v) (l : v ≤ w) : rk (H.polys w v) = v / w := tendsto_nhds_unique (H.to_polys w v).tendsto_rk <|
  tendsto_const_nhds.congr fun k => ((H.frame w k).rk_polys (div_nonneg p w.2.le) (by simpa using (div_le_one w.2).2 l)).symm

variable {H ψ} {b : ∀ k, H.K k} {ψ' β : ContinuousProfile n} {σ φ : Test (Fin n) ℝ}

theorem to_ratioRel {K E : ℕ → L.Sub Unit} {f g : ℕ → L.Map Unit Unit} {K' E'} {f' g' : H.world.Map Unit Unit} (k : H.limit.To K K')
    (e : H.limit.To E E') (a : H.limit.To (fun k => (f k).graph) f'.graph) (b : H.limit.To (fun k => (g k).graph) g'.graph) :
    H.limit.To (fun k => ratioRel (K k) (E k) (f k) (g k)) (ratioRel K' E' f' g') := by
  simp only [ratioRel_eq]
  exact ModelUltralimit.to_relComp ((b.inf (e.comap _)).comap _) (ModelUltralimit.to_relComp
    (((ModelUltralimit.to_relImage a e).prod (ModelUltralimit.to_relImage b e)).inf (k.comap _)) (a.inf (e.comap _)))

variable (ψ) in
structure _root_.Grand.Far.ContinuousProfile.Fits : Prop where
  smooth : ∃ σ : Test (Fin n) ℝ, ∀ x, σ x = max (ψ x) 0
  lt : ∫ x, max (ψ x) 0 < w

variable [NeZero n] {w}

theorem _root_.Grand.Far.ContinuousProfile.Fits.to_mul (h : ψ.Fits w) (H : FarHeight W n) : H.limit.To (fun k => (H.mulTerm w ψ k).graph) (H.mul w ψ).graph := by
  refine Classical.epsilon_spec (p := fun f : H.world.Map Unit Unit => H.limit.To _ f.graph) ?_
  obtain ⟨σ, e⟩ := h.smooth
  obtain ⟨β, big⟩ : ∃ β : ContinuousProfile n, w < ∫ x, max (β x) 0 := by
    obtain ⟨f, c, p, z⟩ := exists_continuous_nonneg_pos (0 : Fin n → 𝔸)
    obtain ⟨m, l⟩ := exists_lt_nsmul (f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := MeasureTheory.volume) c p z) w.1
    refine ⟨(m : ℝ) • ⟨f, c⟩, l.trans_eq ?_⟩
    rw [nsmul_eq_mul, ← MeasureTheory.integral_const_mul]
    exact congrArg _ (funext fun x => (max_eq_left (mul_nonneg m.cast_nonneg (p x))).symm)
  obtain ⟨R, r, N, z, s⟩ := Height.exists_box (ψ.hasCompactSupport.union β.hasCompactSupport)
  obtain ⟨κ, p, le⟩ := (β.hasCompactSupport.isCompact_range β.continuous).isBounded.exists_pos_norm_le
  have sβ x (m : β x ≠ 0) := s (.inr (subset_tsupport _ m))
  have size := H.origin.hasSize_ratio_term w (ψ := ψ) (ψ' := 0) (σ := σ) (φ := 0) (δ := (1 + R) ^ (n + 1) * Test.cheb σ) (by simpa) h.lt (by simpa using w.2) r z
    (fun x m => s (.inl (subset_tsupport _ m))) (by simp) sβ p (fun x => le_of_abs_le (le _ ⟨x, rfl⟩)) w.2 (mul_ne_zero σ.level_ne_zero z) fun x m => by
      rw [sub_zero]
      exact ⟨Test.level_translate_dvd (by simp) (by
        rw [map_neg]; exact neg_mem (lattice_inv_le (dvd_mul_left ..) (mul_ne_zero σ.level_ne_zero z) (sβ x m).2)),
        by grw [Test.cheb_translate_le, map_neg, norm_neg, (sβ x m).1]⟩
  generalize (1 + 0 : ℝ) * _ = C at size
  obtain ⟨Z, lim⟩ := H.limit.exists_lim <| .of_ht_le <| (size.and <| ((H.tendsto_mass β).div_const w |>.const_mul C).eventually_le_const (lt_add_one _)).mono
    fun k h => (hasSize_zero.1 h.1).imp_right fun l => ((div_le_iff₀ (H.unit_pos k)).2 l).trans h.2
  replace lim := (ModelUltralimit.to_relComp (H.origin.neg.isNumber_scalar 0).to_number lim).congr (X' := fun k => (H.mulTerm w ψ k).graph) <| by
    filter_upwards [(H.tendsto_mass β).eventually_const_le big] with k l
    have bot : H.term w 0 (β, w) k = ⊥ := by
      rw [term, monomial, Acts.model, Acts.multiples_eq_bot _ (.model (by simp) _) ((div_le_div_of_nonneg_right l w.2.le).trans (sum_orders ..).ge)]
      exact (Lin.Map.injective_iff _).1 (Auto.bijective _).1
    have one : H.mulTerm w 0 k = 1 := by
      have v : vectors (H.pt k).g 0 = ∅ := by ext; simp
      have : (H.frame w k).cut Unit 1 = 1 := Lin.Map.ext fun x => (H.frame w k).mem_polys.1 (by simp [Acts.polys_eq_top])
      simp [mulTerm, mulMap, Far.degree, v, this, show H.equation w 0 k = fun _ => 1 by ext1; simp [equation, Width.equation, v]]
    exact Lin.Sub.rel_ext fun x y => by
      obtain ⟨y, rfl⟩ := (Auto.bijective (Grand.number W (H.scalarTerm (-0) 0 k))).2 y
      simp [bot, one, Acts.polys_eq_top, w.2.ne', sub_eq_zero, (Auto.bijective _).1.eq_iff]
  exact ⟨.ofGraph _ ((lim.map _).unique (by simpa using H.limit.to_top)) ((lim.comap _).unique (by simpa using H.limit.to_bot)), by rwa [Lin.Map.graph_ofGraph]⟩

omit [NeZero n] in
theorem image_mulTerm {k} (l : Far.degree (H.pt k).g ψ ≤ w) (p : 0 ≤ v) :
    (H.mulTerm w ψ k).image ((H.frame w k).polys Unit (v / w)) = H.term w 0 (ψ, v + Far.degree (H.pt k).g ψ) k := by
  have cut (a b) : ((H.frame w k).cut Unit a).image ((H.frame w k).polys Unit b) = (H.frame w k).polys Unit (min b a) := by
    rw [Acts.polys, ← Lin.Map.image_comp, min_comm]; exact congrArg (Lin.Map.image · ⊤) (Lin.Map.ext fun x => by rw [Lin.Map.comp_apply, Acts.cut_cut])
  have := (H.frame w k).multiples_eq (κ := Unit) (H.isMonic_equation w ψ k)
    (le_min (le_add_of_nonneg_left (div_nonneg p w.2.le)) ((div_le_one w.2).2 l)) (by simp)
  rw [Acts.multiples_min_one, ← min_sub_sub_right, add_sub_cancel_right, ← add_div] at this
  rw [mulTerm, mulMap, Lin.Map.mul_eq_comp, Lin.Map.mul_eq_comp, Lin.Map.mul_eq_comp, Lin.Map.image_comp, Lin.Map.image_comp, Lin.Map.image_comp, cut,
    image_change, ← this, Lin.Map.image, Auto.graph_inv, Lin.Sub.relImage_relSymm, term, Lin.Map.preimage]
  simp only [monomial, Acts.model, equation, Pi.zero_apply, zero_add]

theorem image_mul (h : ψ.Fits w) (p : 0 ≤ v) : (H.mul w ψ).image (H.polys w v) = H.model w (ψ, v + ∫ x, max (ψ x) 0) := by
  have d (a b k) : dist (H.term w 0 (ψ, a) k) (H.term w 0 (ψ, b) k) ≤ ‖a / w - b / w‖ := by
    rw [term, term]; refine (Lin.Map.dist_preimage_le ..).trans ?_
    rw [monomial, monomial]; exact (Acts.dist_model_le _ (by simp) ..).trans (by simp)
  exact (ModelUltralimit.to_relImage (h.to_mul H) (H.to_polys w v)).unique <| ((H.to_model w _).congr_dist <| squeeze_zero (fun _ => dist_nonneg) (fun k => d _ _ k)
    (tendsto_iff_norm_sub_tendsto_zero.1 (((H.tendsto_mass ψ).const_add v).div_const w))).congr <|
      ((H.tendsto_mass ψ).eventually_le_const h.lt).mono fun k l => (image_mulTerm l p).symm

theorem IsOffset.hasSize_ratioRel (o : H.IsOffset b c) (h : ψ.Fits w) (h' : ψ'.Fits w) (e : ∀ x, σ x = max (ψ x) 0 - max (ψ' x) 0)
    (r : 1 ≤ R) (z : N ≠ 0) (s : Function.support ψ ⊆ Scalar.box n R N) (s' : Function.support ψ' ⊆ Scalar.box n R N)
    (sβ : Function.support β ⊆ Scalar.box n R N) (p : 0 < κ) (le : ∀ x, β x ≤ κ) (q : 0 < v) (z' : M ≠ 0)
    (near : ∀ x, β x ≠ 0 → (Test.translate (-x) σ - φ).level ∣ M ∧ Test.cheb (Test.translate (-x) σ - φ) ≤ δ) :
    HasSize (ratioRel (H.kernel w b (β, w)) (H.polys w v) (H.mul w ψ) (H.mul w ψ' * H.scalar (-b) φ))
      ((1 + c) * (ratioConst n * (R * N) ^ (n + 1) * (v + κ) + chebConst n * M ^ (n + 1) * δ) * ((∫ x, max (β x) 0) / w)) 0 :=
  hasSize_zero.2 <| (to_ratioRel (g := fun k => H.mulTerm w ψ' k * (Grand.number W (H.scalarTerm (-b) φ k)).1) (o.to_kernel w _) (H.to_polys w v)
    (h.to_mul H) (by
    simp only [Lin.Map.mul_eq_comp, Lin.Map.graph_comp]
    exact ModelUltralimit.to_relComp (h'.to_mul H) (o.neg.isNumber_scalar φ).to_number)).ht_le_of_tendsto
      ((o.hasSize_ratio_term w e h.lt h'.lt r z s s' sβ p le q z' near).mono fun k h => (hasSize_zero.1 h).imp_right (div_le_iff₀ (H.unit_pos k)).2)
      (((H.tendsto_mass β).div_const _).const_mul _)

end Grand.FarHeight
