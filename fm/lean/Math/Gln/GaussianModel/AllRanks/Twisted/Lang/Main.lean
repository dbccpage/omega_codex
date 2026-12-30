import Gln.GaussianModel.AllRanks.Descent.StepCoordinates
import Gln.GaussianModel.AllRanks.Twisted.Defs
import Gln.GaussianModel.AllRanks.Twisted.Lang.DiagonalFactors

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Mirror Lin.Sub Far Function MeasureTheory ComplexConjugate Grand.Descent
open RankTwoForms.Planes hiding Frame
open scoped Pointwise
noncomputable section
set_option linter.unusedSectionVars false

variable {τ : Scale} {L Ω k : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] [NeZero n] (m : Mirror W n) [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor k] {P : Type}
  [MulAction (Addr n) P] [Points (Addr n) P] {C : Maass.Curve Ω (Addr n) P} [C.IsAdditive] {v : C.Var} {r δ ε : ℝ}

theorem hasPow_halves {b μ : Addr n → ℝ} {ψ ψ' : Profile (Addr n)} (ib : Integrable b) (iμ : Integrable μ) (z : ∀ ξ, 0 ≤ b ξ) (e : ψ.mass = ψ'.mass) (l : ℕ) :
    HasPow v (halves v b μ r δ) l (⇑ψ - ⇑ψ') (3 * (l * r) + 6 * (l * δ) + (∫ ξ, |l * μ ξ - (ψ ξ - ψ' ξ)|) + √l * ∫ ξ, b ξ) (13 * (l * δ)) := by
  have s := hasPow_small (v := v) (s := r) (δ := 2 * δ) l
  have := ((s.inv.mul (hasPow_spread (δ := 3 * δ) (ε := 4 * δ) ib iμ z e)).mul s).mul s
  rw [neg_zero, zero_add, add_zero, add_zero] at this
  exact this.mono (by linarith) (by linarith)

theorem residueOrderPolys_share {p} (𝕜 : Residue W p) (c : Crossing n p) {s} (z : 0 < s) (w : Pos) (ψ : Profile (Addr n)) (u) :
    (𝕜.frames.frame (w * (s * density c.g))).residueOrderPolys (u / w) (share c w ψ) = 𝕜.farModel c.g c.α s w ((ψ.about 0).divisorProfile, u) := by
  have := w.2; have := density_pos c.g
  rw [Residue.farModel, Ordinary.Frame.model_eq_residueOrderPolys _ (by rw [𝕜.frames.scale_width] <;> positivity) (a := res p c.α) fun _ _ => by simp [Residue.Has]]
  refine congrArg _ (funext fun j => ?_)
  rw [share, orders_eq_sum _ (S := vectors c.g (ψ.about 0).divisorProfile) (f := (ψ <| shift ·)) (by simp), Finset.sum_div]
  simp only [Divisor.divisorProfile_apply, about_shift, sub_zero]
  exact Finset.sum_congr rfl fun _ _ => (max_eq_left (div_nonneg (ψ.nonneg _) (by positivity))).symm

theorem residueOrderPolys_twisted {p} (𝕜 : Residue W p) (c : Crossing n p) (s w u : ℝ) (ψ : Profile (Addr n)) :
    (𝕜.frames.frame (w * (s * density c.twisted.g))).residueOrderPolys u (share c.twisted w ψ) = (𝕜.frames.frame (w * (s * density c.g))).residueOrderPolys u (share c w (dualProfile ψ)) := by
  rw [show share c.twisted w ψ = share c w (dualProfile ψ) from funext fun j => by
    simp only [share, orders, Crossing.twisted_g, density_twist_mul, address_mul]; rfl, Crossing.twisted_g, density_twist_mul]

theorem exists_blocks {S : Set Site} (c : S.Countable) : ∃ A : Set Site, A.Countable ∧ Disjoint S A ∧ ∀ {p} (𝕜 : Residue W p),
    ∃ (E : _) (Ψ : 𝕜.k.Map Unit (ZMod p)), On A E ∧ On A Ψ.graph ∧ Injective Ψ ∧ Ψ.range = Lin.Sub.pow _ E := by
  obtain ⟨A, cA, h⟩ := Mirror.exists_gather c
  refine ⟨A \ S, cA.mono Set.sdiff_subset, Set.disjoint_sdiff_right, fun {p} 𝕜 => ?_⟩
  obtain ⟨E, oE, rE⟩ := exists_rk_off (k := 𝕜.k) (ι := Unit) c (t := ((p : ℕ) : ℝ)⁻¹) (by simp) (by simpa using Nat.cast_inv_le_one _)
  have one : rk (E.pow (ZMod p)) = 1 := by simp [rE, NeZero.ne]
  obtain ⟨Ψ, oΨ, rΨ⟩ := exists_onto Unit c (Class.pow _ oE) (one.trans_le (by simp))
  obtain ⟨T, l, cT, oT⟩ := exists_sites_in oΨ
  obtain ⟨U, l', cU, oU⟩ := exists_sites_in oE
  obtain ⟨g, f, s⟩ := h _ (cT.union cU)
  replace s : g '' (T ∪ U) ⊆ A \ S := fun _ m => ⟨s m, by obtain ⟨x, m, rfl⟩ := m; exact fun h => Set.union_subset l l' m (g.injective (f _ h) ▸ h)⟩
  have e : ((perm g).onMap Ψ).range = (perm g E).pow _ := by simpa using congr(perm g $rΨ)
  exact ⟨_, (perm g).onMap Ψ, On.mono (On.image (On.inr oU) g) s, Hom.map_graph (f := Ψ) (perm g).toHom ▸ On.mono (On.image (On.inl oT) g) s,
    (Lin.Map.injective_iff _).2 (by simpa [e, rE, NeZero.ne] using ((perm g).onMap Ψ).rk_ker_add_range), e⟩

theorem exists_smul_frames {I : Type} [Finite I] {T U} (a : T ∈ C.frames) (b : U ∈ C.frames) (w : U.width = T.width) (t : T.K 0 = ⊤) (u : U.K 0 = ⊤)
    (E : I → Divisor (Addr n) P) (p : 0 < δ) : ∃ a : Auto Ω, ∀ i, dist (a • T.K (E i)) (U.K (E i)) ≤ δ := by
  have := (C.ground (Points.nonempty (Addr n)).some).nearIso_kernelAtInfty ⟨a, fun _ => trivial⟩ ⟨b, fun _ => trivial⟩ w E (fun _ => 0) (δ := δ / 6) (by positivity)
  simp only [Curve.kernelAtInfty_of_nonpos a le_rfl, Curve.kernelAtInfty_of_nonpos b le_rfl, t, u, inf_top_eq] at this
  obtain ⟨Θ, h, d⟩ := Maass.Descent.Limit.exists_turn this
  obtain ⟨a, rfl⟩ := Auto.exists_graph (G := Θ) (by
    have a : Θ.comap .inl = ⊥ := bot_unique fun x m => funext fun u => congr($(h.injective.le (mem_inf.2 ⟨mem_comap_inl.1 m, by simp⟩)) (.inl u))
    have b : Θ.comap .inr = ⊥ := bot_unique fun x m => funext fun u => congr($(h.functional.le (mem_inf.2 ⟨mem_comap_inr.1 m, by simp⟩)) (.inr u))
    exact ⟨rk_eq_card.1 (by simpa [a, b, h.target] using (rk_map_fst_add Θ).trans (rk_map_snd_add Θ).symm), a, h.target, b⟩)
  refine ⟨a, fun i => le_of_eq_of_le (congrArg (dist · _) (Lin.Sub.ext fun y => ?_)) ((d i).trans (by linarith))⟩
  simp [mem_turn, Auto.smul_unit, Unique.forall_iff, Lin.Map.mem_graph]

variable [IsRich L]

theorem frame_eq_residueOrderPolys (w : Pos) (ψ : Profile (Addr n)) (u) : (m.isGeneric.frame w).K (ψ.about 0) ⊓ m.isGeneric.line.KernelAtInfinity (m.isGeneric.frame w) (w - u) =
    ulim m.𝒰 fun i => ((m.𝕜 i).frames.frame (w * (m.scale i * density (m.c i).g))).residueOrderPolys (u / w) (share (m.c i) w ψ) := by
  simp only [residueOrderPolys_share _ _ (m.scale_pos _)]
  exact ((m.isGeneric.model_eq w _ u).trans (by rw [Divisor.divisor_profile_div])).symm

theorem move_eq_residueOrderPolys (w : Pos) (ψ : Profile (Addr n)) (σ) : perm σ ((m.isGeneric.frame w).K (ψ.about 0)) =
    ulim m.𝒰 fun i => (((m.𝕜 i).frames.frame (w * (m.scale i * density (m.c i).g))).move σ).residueOrderPolys 1 (share (m.c i) w ψ) := by
  rw [IsGeneric.frame_K, Crossings.model, ← ultralimit_perm]
  simp only [← residueOrderPolys_share _ _ (m.scale_pos _), div_self w.2.ne']
  exact congrArg _ (funext fun _ => (Acts.map_model ..).symm)

theorem exists_moved (j : SitedFieldEmbedding m.field Ω) (w : Pos) (σ) : ∃ T : Frame Ω (Addr n) (Addr n), (∃ U ∈ m.isGeneric.line.frames, T = U.map j) ∧ T.width = w ∧ T.unit = w.1⁻¹ ∧
    ∀ ψ, T.K ψ = j (ulim m.𝒰 fun i => (((m.𝕜 i).frames.frame (w * (m.scale i * density (m.c i).g))).move σ).residueOrderPolys 1 (share (m.c i) w ψ)) := by
  refine ⟨_, ⟨_, Curve.move_mem _ (m.isGeneric.frame_mem w) σ, rfl⟩, m.isGeneric.frame_width w, m.isGeneric.frame_unit w, fun ψ => ?_⟩
  rw [← move_eq_residueOrderPolys, show ψ.about (0 : Fin n → 𝔸) = ψ from Divisor.ext fun y => (about_shift ψ 0 y).trans congr(ψ (shift $(sub_zero y)))]; rfl

variable (x : m.symm.isGeneric.line.Ext C) (lies : IsOver x v) (base : v.base = x.pt 0) (full : C.IsFull)
include lies base full

theorem exists_graded (w : Pos) : ∃ S : Set Site, S.Countable ∧ ∀ A : Set Site, A.Countable → ∃ g : Graded v, g.T.width = w ∧ g.T.sites = S ∧ g.sites = A \ S ∧
    ∀ (ψ : Profile (Addr n)) u, g.T.K (ψ.about v.base) ⊓ g.polys u = x.emb (ulim m.𝒰 fun i =>
      ((m.𝕜 i).frames.frame (w * (m.scale i * density (m.c i).g * density (m.c i).h))).residueOrderPolys (u / w) (share (m.c i).swap w (dualProfile ψ))) := by
  have mem := m.symm.isGeneric.frame_mem w
  have width := (x.width_eq mem).trans (IsGeneric.frame_width ..)
  have mv := lies.frames _ mem
  refine ⟨_, Frame.countable _, fun A c => ⟨⟨_, fun u => C.KernelAtInfinity _ (w - u), _, mv, ?_, fun _ _ l => Curve.kernelAtInfty_antitone mv.1 (by linarith), fun {t} l => ?_,
    c.mono Set.sdiff_subset, Set.disjoint_sdiff_right⟩, width, rfl, rfl, fun ψ u => ?_⟩⟩
  · rw [← rk_eq_card, x.K_zero mem]; simp [Frame.rk_K, w.2.le, w.2.ne']
  · obtain ⟨U, ⟨V, n, c⟩, a, b, s, e, -⟩ := Curve.exists_subInf mv.1 (sub_nonneg.2 (l.trans_eq width))
    exact ⟨U, ⟨full V n U c, fun ψ => e _ ▸ Class.inf _ (mv.2 ψ) (Curve.Ground.const_kernelAtInfty mv _)⟩, by rw [a, width, sub_sub_cancel], b, s, e⟩
  dsimp only
  rw [base, x.K_about mem, x.kernelAtInfinity_frame_eq_emb mem, ← Hom.map_inf, frame_eq_residueOrderPolys]
  exact congrArg (x.emb <| ulim m.𝒰 ·) (funext fun i => residueOrderPolys_twisted (m.𝕜 i) (m.c i).swap ..)

theorem exists_setting (w w' : Pos) : ∃ s : Setting m.toCrossings v, s.g.T.width = w' ∧ s.T.width = w ∧ ∃ U ∈ m.isGeneric.line.frames, s.T = U.map x.emb := by
  obtain ⟨T, cT, h⟩ := exists_graded m x lies base full w'
  obtain ⟨S, cS, eS⟩ : ∃ S : Set Site, S.Countable ∧ ∀ i l, ((m.𝕜 i).frames.frame l).sites = S := ⟨_, (Residue.exists_frames W).choose_spec.1, fun i => (m.𝕜 i).sites_frames⟩
  obtain ⟨σ, -, d⟩ := exists_perm_disjoint Set.countable_empty cS (cS.union cT) (by simp)
  obtain ⟨A, cA, dA, k⟩ := exists_blocks (W := W) ((cS.union cT).union (cS.image σ))
  choose E Ψ oE oΨ inj range using fun i => k (m.𝕜 i)
  obtain ⟨g, width, eT, eA, K⟩ := h _ ((cS.union (cS.image σ)).union cA)
  have pos i := mul_pos w.2 (mul_pos (m.scale_pos i) (density_pos (m.c i).g))
  have pos' i := mul_pos w'.2 (mul_pos (mul_pos (m.scale_pos i) (density_pos (m.c i).g)) (density_pos (m.c i).h))
  obtain ⟨U, e, wU, uU, KU⟩ := exists_moved m x.emb w σ
  have scale i := (m.𝕜 i).frames.scale_width (pos i)
  have scale' i := (m.𝕜 i).frames.scale_width (pos' i)
  let B i : Board _ _ (m.𝕜 i) := ⟨⟨(m.𝕜 i).frames.frame (w' * (m.scale i * density (m.c i).g * density (m.c i).h)),
    ((m.𝕜 i).frames.frame (w * (m.scale i * density (m.c i).g))).move σ, by rw [Ordinary.Frame.sites_move, eS, eS]; exact d.mono_left Set.subset_union_left⟩,
    (pos i).trans_eq (scale i).symm, (pos' i).trans_eq (scale' i).symm, A, E i, Ψ i, by simp only [Ordinary.Frame.sites_move, eS]; clear * - dA; sites,
    oE i, oΨ i, inj i, range i⟩
  refine ⟨⟨x.emb, lies.const_eq.ge, _, _, B, g, U, w.2.trans_eq wU.symm, w'.2.trans_eq width.symm, by rw [uU, wU], fun i => ?_, fun i => ?_, fun i => ?_,
    fun ψ u => by rw [K, width], fun ψ => by rw [KU, wU]⟩, width, wU, e⟩
  · rw [scale, scale', width, wU]; field_simp [w.2.ne']
  all_goals simp only [B, Ordinary.Frame.sites_move, eS, eT, eA]; clear * - d dA; sites

theorem hasLang_of {A : Maass.Curve k (Addr n) (Fin n → 𝔸)} {j : SitedFieldEmbedding k m.field} (mem : ∀ T ∈ A.frames, T.map j ∈ m.isGeneric.line.frames) :
    HasLang v A (x.emb.comp j) := by
  refine fun ε p => ⟨ε / 41, by positivity, fun T mT whole => ⟨fun χ => 2 * χ.peak * (T.width⁻¹ * χ.mass), ?_⟩⟩
  rintro q l σ w ⟨⟨φ, e⟩, ⟨ψ, ψ', rfl, eψ⟩, pl, order, noise, mean⟩ I _ θ S fS mψ mβ mS δ₀ p₀
  have pw : 0 < q.width := add_pos q.ψ_pos q.β_pos
  obtain ⟨δ, pδ, one, l₀, lδ⟩ : ∃ δ > 0, δ ≤ 1 ∧ δ ≤ δ₀ / 27 ∧ δ ≤ ε / 41 / l := ⟨min 1 (min (δ₀ / 27) (ε / 41 / l)), by positivity, by simp⟩
  obtain ⟨r, pr, er⟩ : ∃ r > 0, l * r = 2 * (ε / 41) := ⟨2 * (ε / 41) / l, by positivity, by field_simp⟩
  obtain ⟨t, et⟩ : ∃ t, (∫ ξ, ‖hat q.κ ξ‖) + δ / 2 = t := ⟨_, rfl⟩
  obtain ⟨w', pw', lt, wide, low⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop t).and ((eventually_gt_atTop ((2 * (2 * r) + 2 * t) / δ)).and
    ((tendsto_id.atTop_div_const four_pos).eventually (fS.eventually_all.2 fun χ _ => χ.eventually_le))))).exists
  obtain ⟨s, ew, ws, U, mU, eU⟩ := exists_setting m x lies base full ⟨_, pw⟩ ⟨w', pw'⟩
  dsimp at ew ws; subst ew
  have lψ : q.ψ.mass < s.T.width := ws ▸ lt_add_of_pos_right _ q.β_pos
  have lβ : q.β.mass < s.T.width := ws ▸ lt_add_of_pos_left _ q.ψ_pos
  have mz i := IsRipple.mass_eq (χ := q.zeros.turn (θ i)) (β := q.ψ) (ν := q.κ) fun _ _ => rfl
  have mc i := IsRipple.mass_eq (χ := q.cell.turn (θ i)) (β := q.β) (ν := q.ν) fun _ _ => rfl
  have rE := s.rk_space (s.hasRank_rest lψ)
  have pE := rE ▸ sub_pos.2 ((div_lt_one s.pos).2 lψ)
  have ib := (integrable_hat_κ e).norm.const_mul 2
  have pow := (hasPow_halves (v := v) (r := 2 * r) (δ := δ) ib (integrable_mean e) (by simp) eψ l).mul
    (hasPow_halves (r := 2 * r) (δ := δ) (ψ := 0) ib (integrable_zero ..) (by simp) rfl l).inv
  simp only [sub_self, neg_zero, add_zero, Pi.zero_apply, mul_zero, abs_zero, integral_zero, integral_const_mul, ← mul_div_assoc, Pi.sub_apply] at pow mean
  rw [le_div_iff₀ (by positivity)] at lδ
  obtain ⟨α, pα, lα, lang, cross⟩ := (thin_mass_pos.and ((tendsto_mass_thin.eventually_le_const pw').and
    (((s.areJets (fS.sep (·.mass < s.T.width)) (fun _ => And.right) fun χ h => low χ h.1).isLang (ε := min δ₀ (δ * rk (s.space (s.rest q.ψ))) / 2) (by positivity)).and
      (Graded.exists_presents (ε := ε) (fun i => s.isCross (θ i) e ws pδ et lt pr (fun u => le_of_mul_le_mul_left (by linarith [order u]) (Nat.cast_pos.2 pl)) (low _ (mS i).1))
        s.fibre_space (mt rk_eq_zero.2 pE.ne') (s.fibre_mulFlat _) (s.injective_mulFlat lψ) pδ one ((div_lt_iff₀' pδ).1 wide) (pow.mono (by linarith) (by linarith)))))).exists
  obtain ⟨c, ic, dis⟩ := v.rich.exists_cancel (E' := ⊥) (Class.bot _) (s.g.polys_mem lα).1
    (Ne.bot_lt fun z => pα.ne' (by simpa [z, s.g.T.unit_pos.ne'] using s.g.rk_inf lα 0)) s.g.T.countable (Class.bot _) (s.g.polys_mem lα).2 s.g.countable
  replace lang := lang c ic dis
  rw [w, ← ws, ← s.unit_eq]
  refine ⟨_, lang.enlarge (ε := δ₀) (T' := T.map (x.emb.comp j)) fS (by positivity) (by grw [min_le_left]; linarith) (fun χ => ?_) fun ξ => ?_, fun Q iQ off => ?_⟩
  · exact mul_nonneg (by linarith [χ.peak_spec.1]) (mul_nonneg s.T.unit_pos.le (integral_nonneg fun _ => integral_nonneg (χ.nonneg _)))
  · have := fS.to_subtype
    obtain ⟨a, h⟩ := exists_smul_frames (mem T mT) mU ((congrArg Frame.width eU).symm.trans (ws.trans w.symm)) ((congrArg (j ·) whole).trans (by simp))
      (x.emb.isometry.injective ((congr(Frame.K $eU 0).symm.trans (s.areJets Set.finite_empty nofun nofun).whole).trans (by simp))) (fun χ : S => χ.1.profileAtFrequency ξ)
      (δ := min δ₀ (δ * rk (s.space (s.rest q.ψ))) / 2) (by positivity)
    exact ⟨Auto.hom x.emb.toHom a, Auto.graph_hom _ a ▸ lies.const_eq.ge ⟨_, trivial, rfl⟩, fun χ n => le_of_eq_of_le (by
      rw [eU, ← x.emb.dist_eq, Auto.hom_smul]; rfl) (h ⟨χ, n⟩)⟩
  have off' χ (h : χ ∈ S) (l : χ.mass < s.T.width) : Q.Off (Graded.kernel c (s.jets χ)) := by simpa only [l, ite_true] using off χ h
  simp only [Quad.cross, mz, mc, Setting.mass_flat, lψ, lβ, ite_true]
  refine (cross c ic dis ((lang.rk_le ⟨mψ, by rwa [Setting.mass_flat]⟩).trans ?_) (fun i => ?_) Q iQ fun i => ?_).imp fun a ⟨f, ⟨u, R, h₁, h₂, h₃, h₄, h⟩, d⟩ =>
    ⟨f, ⟨u, R, h₁, h₂, h₃, h₄, h.trans (mul_le_mul_of_nonneg_right (by linarith) (rk_nonneg _))⟩, d⟩
  · grw [Setting.mass_flat, max_eq_left (sub_nonneg.2 lψ.le), s.unit_eq, inv_mul_eq_div, ← one_sub_div s.pos.ne', ← rE, min_le_right]
    linarith [mul_pos pδ pE]
  swap
  · apply cross_mem <;> apply off' <;> simp only [mS, mψ, mβ, mz, mc, Setting.mass_flat, lψ, lβ]
  have key {χ χ' κ ν} (a : χ ∈ S) (b : χ' ∈ S) (h : IsRipple χ q.ψ κ (θ i)) (k : IsRipple χ' q.β ν (θ i)) (x : ∀ u, ‖κ u‖ ≤ q.ψ u) (y : ∀ u, ‖ν u‖ ≤ q.β u) :=
    (lang.rk_inf_le ⟨a, h.mass_eq ▸ lψ⟩ ⟨b, k.mass_eq ▸ lβ⟩ (fun ξ => disjoint_iff_inf_le.2 fun u => by
      have := q.disjoint.le_bot u
      exact min_le_iff.2 ((min_le_iff.1 this).imp (fun z => (h.le x ..).trans (mul_nonpos_of_nonneg_of_nonpos two_pos.le z))
        fun z => (k.le y ..).trans (mul_nonpos_of_nonneg_of_nonpos two_pos.le z))) (by rw [h.mass_eq, k.mass_eq, ws]; rfl)).trans
      ((mul_div_cancel₀ _ two_ne_zero).trans_le (min_le_right ..))
  have flat ψ : IsRipple (.flat ψ) ψ (0 : Addr n → ℂ) (θ i) := fun _ _ => by simp
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨key (mS i).1 (mS i).2 (fun _ _ => rfl) (fun _ _ => rfl) q.norm_κ q.norm_ν, key (mS i).1 mβ (fun _ _ => rfl) (flat _) q.norm_κ (by simp)⟩,
    key mψ (mS i).2 (flat _) (fun _ _ => rfl) (by simp) q.norm_ν, key mψ mβ (flat _) (flat _) (by simp) (by simp)⟩

end
end Grand.Twisted
