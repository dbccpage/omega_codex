import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.BadulescuRenardStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
section
open Matrix Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt starGL starGLHom)
variable {n : ℕ} {a b : Fin n} {f : GL (Fin n) ℝ → ℂ}
def rot (a b : Fin n) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (Real.cos θ - 1) • (single a a 1 + single b b 1) + Real.sin θ • (single a b 1 - single b a 1)
theorem rot_val (h : a ≠ b) {θ r} (hr : IsRot a b θ r) : r.val = rot a b θ := by
  ext i j
  rw [hr]
  simp only [rot, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, one_apply, single_apply, smul_eq_mul]
  grind
theorem rot_mul (h : a ≠ b) (s t : ℝ) : rot a b s * rot a b t = rot a b (s + t) := by
  simp only [rot, add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, single_mul_single_same, single_mul_single_of_ne _ _ _ _ h, single_mul_single_of_ne _ _ _ _ h.symm,
    Real.cos_add, Real.sin_add]
  module
theorem rot_zero : rot a b 0 = 1 := by simp [rot]
theorem rot_det (h : a ≠ b) (θ : ℝ) : (rot a b θ).det = 1 := by
  have h1 : (rot a b θ).det = (rot a b (θ / 2)).det ^ 2 := by rw [sq, ← det_mul, rot_mul h, add_halves]
  have h2 : rot a b (-θ) = (rot a b θ)ᵀ := by
    simp only [rot, Real.cos_neg, Real.sin_neg, transpose_add, transpose_smul, transpose_sub, transpose_one,
      transpose_single]; module
  have h3 : (rot a b θ).det * (rot a b θ).det = 1 := by
    nth_rw 2 [← det_transpose]; rw [← h2, ← det_mul, rot_mul h, add_neg_cancel, rot_zero, det_one]
  rcases mul_self_eq_one_iff.1 h3 with e | e
  · exact e
  · nlinarith [sq_nonneg (rot a b (θ / 2)).det]
theorem rot_star (h : a ≠ b) {θ r} (hr : IsRot b.rev a.rev (2 * Real.pi - θ) r) : IsRot a b θ (starGL r) := by
  have h' : b.rev ≠ a.rev := fun e => h (Fin.rev_injective e).symm
  have : (r⁻¹).val = rot b.rev a.rev (-(2 * Real.pi - θ)) := by
    rw [coe_units_inv, rot_val h' hr]
    exact inv_eq_right_inv (by rw [rot_mul h', add_neg_cancel, rot_zero])
  intro i j
  rw [SymplecticTransfer.starGL_val, this]
  simp only [rot, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, one_apply, single_apply, smul_eq_mul, Fin.rev_inj,
    Real.cos_neg, Real.sin_neg, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  grind
def Four (a b : Fin n) (k : ℕ) (f : GL (Fin n) ℝ → ℂ) : Prop := ∀ r : ℝ → GL (Fin n) ℝ, (∀ θ, IsRot a b θ (r θ)) →
  ∀ (m : ℤ) g, |m| ≤ k → ∫ θ in (0 : ℝ)..2 * Real.pi, f (r θ * g) * Complex.exp (-(m * θ * Complex.I)) = 0
variable {k : ℕ}
theorem four_lie (s : SmoothG f) (h : Four a b k f) (X) : Four a b k (lD X f) := fun r hr m g hm => by
  have rc : Continuous fun θ => (r θ).val := continuous_matrix fun i j => by
    simp only [hr _ i j]; split_ifs <;> fun_prop
  have ct : ∀ {f : GL (Fin n) ℝ → ℂ}, SmoothG f → Continuous fun p : ℝ × ℝ =>
      f (r p.2 * (g * matrixExpGL X p.1)) * Complex.exp (-(m * p.2 * Complex.I)) := fun s =>
    (smoothG_continuous_comp s fun i j => ((rc.comp continuous_snd).matrix_mul (continuous_const.matrix_mul
      (Units.continuous_val.comp ((continuous_expG X).comp continuous_fst)))).matrix_elem i j).mul (by fun_prop)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_uIcc (a := (0 : ℝ)) (b := 2 * Real.pi))
    ).exists_bound_of_continuousOn (ct (smoothG_lieDerivative s X)).continuousOn
  have := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := MeasureTheory.volume)
    (a := 0) (b := 2 * Real.pi) (bound := fun _ => B)
    (F := fun t θ => f (r θ * (g * matrixExpGL X t)) * Complex.exp (-(m * θ * Complex.I)))
    (F' := fun t θ => lD X f (r θ * (g * matrixExpGL X t)) * Complex.exp (-(m * θ * Complex.I)))
    (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
    (.of_forall fun t => ((ct s).comp (Continuous.prodMk_right t)).aestronglyMeasurable)
    (((ct s).comp (Continuous.prodMk_right 0)).intervalIntegrable _ _)
    ((ct (smoothG_lieDerivative s X)).comp (Continuous.prodMk_right 0)).aestronglyMeasurable
    (.of_forall fun θ hθ t ht => hB (t, θ) ⟨ht, Set.uIoc_subset_uIcc hθ⟩) intervalIntegrable_const
    (.of_forall fun θ _ t _ => ?_)).2
  · simp only [h r hr m _ hm, expG_zero, mul_one] at this
    exact this.unique (hasDerivAt_const _ _)
  refine HasDerivAt.mul_const ?_ _
  have h1 := hasDerivAt_lD_of_smoothG s X (r θ * (g * matrixExpGL X t))
  rw [← sub_self t] at h1
  refine (h1.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => congrArg f ?_)
  simp only [mul_assoc, ← expG_add, add_sub_cancel]
theorem four_bar (h : Four a b k f) : Four a b k (star f) := fun r hr m g hm => by
  have := congrArg (starRingEnd ℂ) (h r hr (-m) g (by rwa [abs_neg]))
  rw [map_zero, ← intervalIntegral.intervalIntegral_conj] at this
  simpa [← Complex.exp_conj] using this
theorem four_mul (hab : a ≠ b) (c : ℝ →* ℂ) (h : Four a b k f) : Four a b k (⇑(charCompDet c) * f) :=
  fun r hr m g hm => by
    simp only [Pi.mul_apply, map_mul, cdet_apply_eq_det c (r _), rot_val hab (hr _), rot_det hab, map_one, one_mul,
      mul_assoc (charCompDet c g), intervalIntegral.integral_const_mul, h r hr m g hm, mul_zero]
theorem four_star (hab : a ≠ b) (h : Four b.rev a.rev k f) : Four a b k (f ∘ starGL) := fun r hr m g hm => by
  have := h (fun θ => starGL (r (2 * Real.pi - θ))) (fun θ => rot_star (fun e => hab (Fin.rev_injective e).symm)
    (by simpa using hr _)) (-m) (starGL g) (by rwa [abs_neg])
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi) (fun θ =>
    (f ∘ starGL) (r θ * g) * Complex.exp (-(m * θ * Complex.I))) (2 * Real.pi)
  rw [sub_self, sub_zero] at e
  rw [← e, ← this]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Function.comp, SymplecticTransfer.starGL_mul]
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-m, ?_⟩
  push_cast; ring
def stdS (χ : Fin n → ℝ → ℂ) (Q : Fin n → Fin n → ℕ → Prop) : Set (GL (Fin n) ℝ → ℂ) :=
  {f | f ∈ principalSeriesKFinite χ ∧ ∀ a b k, a < b → Q a b k → Four a b k f}
def Qb (β : SymplecticTransfer.Blocks n) (φ : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (a b : Fin n) (k : ℕ) : Prop :=
  β.blk a = β.blk b ∧ ∃ c x, φ (β.blk a) = (.inr c, x) ∧ k = c.1
theorem realStandardModule_eq_span (β : SymplecticTransfer.Blocks n) (φ ε) : realStandardModule β φ ε = Submodule.span ℂ (stdS (realInducingCharacter β φ ε) (Qb β φ)) := by
  rw [realStandardModule]; congr 1; ext f
  exact and_congr_right fun _ => ⟨fun h a b k h1 ⟨h2, c, x, h3, e⟩ => e ▸ h a b c x h1 h2 h3,
    fun h a b c x h1 h2 h3 => h a b _ h1 ⟨h2, c, x, h3, rfl⟩⟩
variable {χ χ' : Fin n → ℝ → ℂ} {Q Q' : Fin n → Fin n → ℕ → Prop}
theorem isLieKModule_span_standard : IsGK (Submodule.span ℂ (stdS χ Q)) := isGK_span_of_stable fun _ h => ⟨h.1.1, h.1.2.1,
  fun _ hk => ⟨rightTranslate_mem_principalSeriesKFinite h.1 hk, fun a b k h1 h2 r hr m g hm => by
    simpa only [rt, mul_assoc] using h.2 a b k h1 h2 r hr m _ hm⟩,
  fun X => ⟨lie_lD_mem_prin h.1 X, fun a b k h1 h2 => four_lie h.1.1 (h.2 a b k h1 h2) X⟩⟩
variable {H H' : Type} [Group H] [Group H'] {V : Submodule ℂ (H → ℂ)} {V' : Submodule ℂ (H' → ℂ)}
  {j : GL (Fin n) ℝ →* H} {j' : GL (Fin n) ℝ →* H'}
theorem maps_span_standard_starGL (Θ : H' →* H) (hΘ : Function.Surjective Θ) (hj : ∀ g, Θ (j' g) = j (starGL g))
    (hV : ∀ φ ∈ V, φ ∘ Θ ∈ V') (e : ∀ a x, x ≠ 0 → χ a.rev x⁻¹ = χ' a x) (q : ∀ a b k, Q' a b k ↔ Q b.rev a.rev k)
    (h : Maps j (Submodule.span ℂ (stdS χ Q)) V) : Maps j' (Submodule.span ℂ (stdS χ' Q')) V' :=
  maps_aut starGLHom SymplecticTransfer.starGL_starGL (fun _ => starGL_mem_unitaryMaximalCompact) star_exp Θ hΘ hj hV
    (span_map (B := stdS χ Q) (LinearMap.funLeft ℂ ℂ starGL) fun f hf => ⟨mem_prin_congr (fun i x hx => by
      simp only [← e _ _ (inv_ne_zero hx), Fin.rev_rev, inv_inv]) (comp_starGL_mem_prin hf.1), fun a b k h1 h2 =>
        four_star h1.ne (hf.2 _ _ k (Fin.rev_lt_rev.2 h1) ((q _ _ _).2 (by simpa using h2)))⟩)
    (span_map (B := stdS χ' Q') (LinearMap.funLeft ℂ ℂ starGL) fun f hf => ⟨mem_prin_congr e (comp_starGL_mem_prin hf.1), fun a b k h1 h2 =>
        four_star h1.ne (hf.2 _ _ k (Fin.rev_lt_rev.2 h1) ((q _ _ _).1 h2))⟩) h
theorem maps_span_standard_conj {V' : Submodule ℂ (H → ℂ)} (hV : ∀ φ ∈ V, star φ ∈ V') (e : ∀ a x, x ≠ 0 → star (χ a x) = χ' a x)
    (h : Maps j (Submodule.span ℂ (stdS χ Q)) V) : Maps j (Submodule.span ℂ (stdS χ' Q)) V' :=
  maps_bar hV (span_map (B := stdS χ Q) (starLinearEquiv ℂ (A := _ → ℂ)).toLinearMap fun f hf => ⟨mem_prin_congr (fun i x hx => by
      simp only [← e _ _ hx, star_star]) (star_mem_prin hf.1), fun a b k h1 h2 => four_bar (hf.2 _ _ k h1 h2)⟩)
    (span_map (B := stdS χ' Q) (starLinearEquiv ℂ (A := _ → ℂ)).toLinearMap fun f hf => ⟨mem_prin_congr e (star_mem_prin hf.1),
      fun a b k h1 h2 => four_bar (hf.2 _ _ k h1 h2)⟩) h
theorem maps_span_standard_twist {V' : Submodule ℂ (H → ℂ)} (c c' : ℝ →* ℂ) (hc : ∀ x, x ≠ 0 → c x * c' x = 1)
    (s : ContDiffOn ℝ ∞ c {x | x ≠ 0}) (s' : ContDiffOn ℝ ∞ c' {x | x ≠ 0}) (C : H →* ℂ)
    (hj : ∀ g, C (j g) = c g.val.det) (hV : ∀ φ ∈ V, (C : H → ℂ) * φ ∈ V') (e : ∀ a x, x ≠ 0 → c x * χ a x = χ' a x)
    (h : Maps j (Submodule.span ℂ (stdS χ Q)) V) : Maps j (Submodule.span ℂ (stdS χ' Q)) V' :=
  maps_mul (charCompDet c) (charCompDet c') (fun g => hc _ g.det_ne_zero) (smoothG_cdet s') (smoothG_cdet s) C hj hV
    (fun f hf => (isLieKModule_span_standard f hf).1)
    (span_map (B := stdS χ Q) (mulFn _) fun f hf => ⟨mem_prin_congr (fun i x hx => by
      rw [← e _ _ hx, ← mul_assoc, mul_comm (c' x), hc x hx, one_mul]) (cdet_mul_mem_prin s' hf.1),
      fun a b k h1 h2 => four_mul h1.ne c' (hf.2 _ _ k h1 h2)⟩)
    (span_map (B := stdS χ' Q) (mulFn _) fun f hf => ⟨mem_prin_congr e (cdet_mul_mem_prin s hf.1),
      fun a b k h1 h2 => four_mul h1.ne c (hf.2 _ _ k h1 h2)⟩) h
end AutomorphicRepresentationsGL.Loc
end
end
section
open NumberField Matrix Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt starGL starGLHom)
open SymmetricPowerDeduction (RI)
theorem realChar_eq_complexChar (e : ℕ) (u : ℂ) (x : ℝ) : chR e u x = chC e (u / 2) x := by
  rw [chR, chC, zpow_natCast, mul_div_cancel₀ _ two_ne_zero, Complex.norm_real, Real.norm_eq_abs,
    ← Complex.ofReal_div]
  congr 3
  rcases lt_trichotomy x 0 with h | h | h
  · simp [h, abs_of_neg h, h.ne]
  · simp [h]
  · simp [h, abs_of_pos h, h.ne']
def realCharHom (e : ℕ) (u : ℂ) : ℝ →* ℂ := (complexCharHom e (u / 2)).comp Complex.ofRealHom
theorem realCharHom_apply (e u x) : realCharHom e u x = chR e u x := (realChar_eq_complexChar _ _ _).symm
theorem contDiffOn_realCharHom (e u) : ContDiffOn ℝ ∞ (realCharHom e u) {x | x ≠ 0} :=
  (contDiffOn_complexCharHom _ _).comp Complex.ofRealCLM.contDiff.contDiffOn fun _ hx => Complex.ofReal_ne_zero.2 hx
theorem chR_mul (e u e' u') {x : ℝ} (h : x ≠ 0) : chR e u x * chR e' u' x = chR (e + e') (u + u') x := by
  simp only [realChar_eq_complexChar, chC_mul _ _ _ _ (Complex.ofReal_ne_zero.2 h), add_div, Nat.cast_add]
theorem realChar_congr_mod_two {e e' : ℕ} {u u'} (he : e % 2 = e' % 2) (hu : u = u') {x : ℝ} (h : x ≠ 0) :
    chR e u x = chR e' u' x := by
  rw [chR, chR, hu]; congr 1
  rcases h.lt_or_gt with h | h
  · simp only [sign_neg h, SignType.coe_neg_one, Complex.ofReal_neg, Complex.ofReal_one]
    rw [neg_one_pow_eq_pow_mod_two, he, ← neg_one_pow_eq_pow_mod_two]
  · simp [h]
theorem realChar_inv (e u) {x : ℝ} (h : x ≠ 0) : chR e u x⁻¹ = chR e (-u) x := by
  have a := (realCharHom e u).map_mul x⁻¹ x
  have b := chR_mul e u e (-u) h
  rw [inv_mul_cancel₀ h, map_one, realCharHom_apply, realCharHom_apply] at a
  rw [realChar_congr_mod_two (e' := 0) (by omega) (add_neg_cancel u) h, show chR 0 0 x = 1 by simp [chR]] at b
  linear_combination -chR e (-u) x * a - chR e u x⁻¹ * b
theorem star_realChar (e u) (x : ℝ) : star (chR e u x) = chR e (star u) x := by
  simp only [chR, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]
  rw [Complex.cpow_conj _ _ (by simp [Complex.arg_ofReal_of_nonneg, Real.pi_ne_zero.symm]), Complex.conj_ofReal]
variable {n : ℕ}
theorem two {β : SymplecticTransfer.Blocks n} {i} (h : Fintype.card (β.B i) = 2) : ∃ x y : β.B i, x.1 < y.1 ∧ ∀ z, z = x ∨ z = y := by
  obtain ⟨x, y, h1, h2⟩ := Finset.card_eq_two.1 h
  have : ∀ z, z = x ∨ z = y := fun z => by simpa [h2] using Finset.mem_univ z
  rcases lt_or_gt_of_ne h1 with e | e
  exacts [⟨x, y, e, this⟩, ⟨y, x, e, fun z => (this z).symm⟩]
theorem two' {β : SymplecticTransfer.Blocks n} {a} (h : Fintype.card (β.B (β.blk a)) = 2) :
    (∃ b, a < b ∧ β.blk b = β.blk a) ↔ ¬ ∃ b, b < a ∧ β.blk b = β.blk a := by
  obtain ⟨x, y, h1, h2⟩ := two h
  have h3 : ∀ b, β.blk b = β.blk a ↔ b = x.1 ∨ b = y.1 := fun b =>
    ⟨fun e => (h2 ⟨b, e⟩).imp (congrArg Subtype.val) (congrArg Subtype.val), by
      rintro (rfl | rfl); exacts [x.2, y.2]⟩
  simp only [h3]
  rcases (h3 a).1 rfl with e | e <;> simp [and_or_left, exists_or, ← e] <;> omega
def blocksRev (β : SymplecticTransfer.Blocks n) : SymplecticTransfer.Blocks n :=
  ⟨β.r, fun a => (β.blk a.rev).rev, fun _ _ h => Fin.rev_le_rev.2 (β.mono (Fin.rev_le_rev.2 h)),
    Fin.rev_surjective.comp (β.surj.comp Fin.rev_surjective)⟩
def dd : RI → ℕ := Sum.elim (fun c => c.1.toNat) fun c => c.1 + 1
variable {H H' : Type} [Group H] [Group H'] {V : Submodule ℂ (H → ℂ)} {V' : Submodule ℂ (H' → ℂ)}
  {j : GL (Fin n) ℝ →* H} {j' : GL (Fin n) ℝ →* H'} {φ}
theorem parR_star (Θ : H' →* H) (hΘ : Function.Surjective Θ) (hj : ∀ g, Θ (j' g) = j (starGL g))
    (hV : ∀ φ ∈ V, φ ∘ Θ ∈ V') (h : HasRealParameter j V φ) : HasRealParameter j' V' (φ.map fun a => (a.1.dual, -a.2)) := by
  obtain ⟨β, a, ε, a0, a1, rfl, h⟩ := h
  refine ⟨blocksRev β, fun i => ((a i.rev).1.dual, -(a i.rev).2), fun i => ε i.rev + dd (a i.rev).1, fun i => ?_,
    fun i j hij => neg_le_neg (a1 (Fin.rev_le_rev.2 hij)), map_rev _ _, ?_⟩
  · refine (Fintype.card_congr (α := (blocksRev β).B i) (β := β.B (@Fin.rev β.r i)) (Equiv.subtypeEquiv Fin.revPerm fun x =>
      Fin.rev_eq_iff)).trans ((a0 _).trans ?_)
    exact (by rintro (c | c) <;> rfl : ∀ x : RI, x.dim = x.dual.dim) _
  rw [realStandardModule_eq_span] at h ⊢
  refine maps_span_standard_starGL Θ hΘ hj hV (fun i x hx => ?_) (fun i k m => ?_) h
  · have := a0 (β.blk i.rev)
    simp only [realInducingCharacter, blocksRev, Fin.rev_rev, Fin.rev_inj]
    rcases e : a (β.blk i.rev) with ⟨c | c, y⟩
    · simp only [RI.dual, Sum.map_inl, realChar_inv _ _ hx]
      exact realChar_congr_mod_two rfl (by push_cast; ring) hx
    · rw [e] at this
      have q : (∃ b, i < b ∧ β.blk b.rev = β.blk i.rev) ↔ ¬ ∃ b, i.rev < b ∧ β.blk b = β.blk i.rev := by
        rw [two' this, not_not]
        exact ⟨fun ⟨b, h1, h2⟩ => ⟨b.rev, Fin.rev_lt_rev.2 h1, h2⟩,
          fun ⟨b, h1, h2⟩ => ⟨b.rev, Fin.lt_rev_iff.1 h1, by rwa [Fin.rev_rev]⟩⟩
      simp only [RI.dual, Sum.map_inr, q, dd, Sum.elim_inr]
      by_cases z : ∃ b, i.rev < b ∧ β.blk b = β.blk i.rev <;>
        simp only [z, not_true, not_false_iff, if_true, if_false, realChar_inv _ _ hx] <;>
        exact realChar_congr_mod_two (by omega) (by push_cast; ring) hx
  · simp only [Qb, blocksRev, Fin.rev_rev, Fin.rev_inj]
    refine and_congr eq_comm (by rfl) |>.trans (and_congr_right fun e => ?_)
    rw [e]
    rcases a (β.blk i.rev) with ⟨c | c, y⟩ <;> simp [RI.dual]
theorem parR_bar {V' : Submodule ℂ (H → ℂ)} (hV : ∀ φ ∈ V, star φ ∈ V') (h : HasRealParameter j V φ) :
    HasRealParameter j V' (φ.map fun a => (a.1.dual, a.2)) := by
  obtain ⟨β, a, ε, a0, a1, rfl, h⟩ := h
  refine ⟨β, fun i => ((a i).1.dual, (a i).2), ε, fun i => ?_, a1, Multiset.map_map _ _ _, ?_⟩
  · rw [a0]; dsimp only; rcases (a i).1 with c | c <;> rfl
  rw [realStandardModule_eq_span] at h ⊢
  rw [show Qb β (fun i => ((a i).1.dual, (a i).2)) = Qb β a by
    ext i k m; simp only [Qb]; rcases a (β.blk i) with ⟨c | c, y⟩ <;> simp [RI.dual]]
  refine maps_span_standard_conj hV (fun i x hx => ?_) h
  simp only [realInducingCharacter]
  rcases a (β.blk i) with ⟨c | c, y⟩ <;> simp only [RI.dual, Sum.map_inl, Sum.map_inr]
  · rw [star_realChar]; exact realChar_congr_mod_two rfl (by simp) hx
  · split_ifs <;> rw [star_realChar] <;> exact realChar_congr_mod_two rfl (by simp) hx
theorem parR_mul {V' : Submodule ℂ (H → ℂ)} (e : Bool) (t x : ℝ) (C : H →* ℂ)
    (hj : ∀ g, C (j g) = chR e.toNat (x + t * Complex.I) g.val.det)
    (hV : ∀ φ ∈ V, (C : H → ℂ) * φ ∈ V') (h : HasRealParameter j V φ) :
    HasRealParameter j V' (SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) φ {(.inl (e, t), x)}) := by
  obtain ⟨β, a, ε, a0, a1, rfl, h⟩ := h
  let tw : RI → RI := Sum.map (fun c => (xor c.1 e, c.2 + t)) fun c => (c.1, c.2 + t)
  refine ⟨β, fun i => (tw (a i).1, (a i).2 + x), fun i => ε i + e.toNat, fun i => ?_,
    fun i j hij => add_le_add_left (a1 hij) _, ?_, ?_⟩
  · rw [a0]; dsimp only; rcases (a i).1 with c | c <;> rfl
  · refine (Multiset.bind_map _ _ _).trans ((Multiset.bind_congr fun i _ => ?_).trans
      (Multiset.bind_singleton _ _))
    refine (Multiset.singleton_bind _ _).trans ?_
    dsimp only
    rcases a i with ⟨c | c, y⟩ <;> rfl
  rw [realStandardModule_eq_span] at h ⊢
  rw [show Qb β (fun i => (tw (a i).1, (a i).2 + x)) = Qb β a by
    ext i k m; simp only [Qb]; rcases a (β.blk i) with ⟨c | c, y⟩ <;> simp [tw]]
  refine maps_span_standard_twist (realCharHom e.toNat (x + t * Complex.I)) (realCharHom e.toNat (-(x + t * Complex.I))) (fun y hy => ?_)
    (contDiffOn_realCharHom _ _) (contDiffOn_realCharHom _ _) C (fun g => (hj g).trans (realCharHom_apply _ _ _).symm) hV (fun i y hy => ?_) h
  · rw [realCharHom_apply, realCharHom_apply, chR_mul _ _ _ _ hy, realChar_congr_mod_two (e' := 0) (by omega) (add_neg_cancel _) hy]
    simp [chR]
  simp only [realInducingCharacter, realCharHom_apply]
  rcases a (β.blk i) with ⟨c | c, z⟩ <;> simp only [tw, Sum.map_inl, Sum.map_inr]
  · rw [chR_mul _ _ _ _ hy]
    exact realChar_congr_mod_two (by cases e <;> cases c.1 <;> rfl) (by push_cast; ring) hy
  · split_ifs <;> rw [chR_mul _ _ _ _ hy] <;> exact realChar_congr_mod_two (by omega) (by push_cast; ring) hy
theorem parR_cc (c : ℂ) (hV : ∀ φ ∈ V, ∀ g, φ (g * j (GeneralLinearGroup.scalar _ (-1))) = c * φ g)
    (h : HasRealParameter j V φ) : c = (-1) ^ (SymmetricPowerDeduction.detSign φ).val := by
  obtain ⟨β, a, ε, a0, -, rfl, T, t1, f, hf, t2⟩ := h
  obtain ⟨g, hg⟩ := Function.ne_iff.1 t2
  have d := congrFun ((t1 f hf).2.1 (GeneralLinearGroup.scalar _ (-1)) (mem_unitaryMaximalCompact.2 (by
    simp [GeneralLinearGroup.scalar]))) g
  rw [realStandardModule_eq_span] at hf
  rw [show rt (GeneralLinearGroup.scalar _ (-1)) f = (∏ i, realInducingCharacter β a ε i (-1 : ℝˣ)) • f from funext (span_scalar (fun _ h => h.1) hf (-1)), map_smul, rt, hV _ (t1 f
    (realStandardModule_eq_span β a ε ▸ hf)).1] at d
  rw [← mul_right_cancel₀ hg d, show SymmetricPowerDeduction.detSign _ = ((∑ i, dd (a i).1 : ℕ) : ZMod 2) by
    rw [SymmetricPowerDeduction.detSign, Multiset.map_map, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases e : (a i).1 with c | c <;> simp [dd, e], ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two,
    ← Finset.prod_pow_eq_pow_sum, ← Fintype.prod_fiberwise β.blk]
  refine Finset.prod_congr rfl fun i _ => ?_
  have m : ∀ e u, chR e u ((-1 : ℝˣ) : ℝ) = (-1) ^ e := fun e u => by simp [chR]
  have := a0 i
  rcases e : a i with ⟨c | c, y⟩ <;> rw [e] at this
  · rw [Finset.prod_congr rfl (g := fun _ => (-1) ^ c.1.toNat) fun x _ => by simp only [realInducingCharacter, x.2, e, m],
      Finset.prod_const, Finset.card_univ, this]; simp [dd, RI.dim]
  · obtain ⟨x, y, h1, h2⟩ := two this
    rw [Fintype.prod_eq_mul x y (fun z => h1.ne (congrArg _ z)) fun z hz => absurd (h2 z) (not_or.2 hz)]
    have hx : ∃ b, x.1 < b ∧ β.blk b = i := ⟨y, h1, y.2⟩
    have hy : ¬ ∃ b, y.1 < b ∧ β.blk b = i := by
      rintro ⟨b, b1, b2⟩
      rcases h2 ⟨b, b2⟩ with rfl | rfl
      exacts [lt_asymm h1 b1, lt_irrefl _ b1]
    simp only [realInducingCharacter, x.2, y.2, e, hx, hy, if_true, if_false, m, dd, Sum.elim_inr]
    rw [pow_add _ _ (ε i), mul_assoc, ← mul_pow]; simp
end AutomorphicRepresentationsGL.Loc
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt starGL starGLHom)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem adelicDet_realEmbedding (w : RP K) (g : GL (Fin n) ℝ) :
    adelicDet (jR w g) = adelicDet (jR w (GeneralLinearGroup.scalar (Fin 1) (GeneralLinearGroup.det g))) := by
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (by simp [adelicDet, jR])) (by simp [adelicDet, jR])
  by_cases e : w' = w
  · subst e; simp [adelicDet, jR]
  · simp [adelicDet, jR, e]
theorem jR_scalar_eq_scA_detA (w : RP K) (z : ℝˣ) :
    jR w (GeneralLinearGroup.scalar (Fin n) z) = scA (adelicDet (jR w (GeneralLinearGroup.scalar (Fin 1) z))) := by
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (by simp [adelicDet, jR, scA]; rfl)) (by simp [adelicDet, jR, scA])
  by_cases e : w' = w
  · subst e; simp [adelicDet, jR, scA]
  · simp [adelicDet, jR, e, scA]
theorem adelicStar_realEmbedding (w : RP K) (g : GL (Fin n) ℝ) : adelicOuterInvolution (jR w g) = jR w (starGL g) := by
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (by simp [adelicOuterInvolution, jR]; rfl)) (by simp [adelicOuterInvolution, jR])
  by_cases e : w' = w
  · subst e; simp [adelicOuterInvolution, jR]
  · simp [adelicOuterInvolution, jR, e]
theorem parR_iff (hF : FlathTheorem) (hL : Langlands) (hA : T.HeckeAbs) (hI : T.Inv) (π : Cusp K (Fin n)) (w) (φ) :
    HasRealParameter (jR w) π.1 φ ↔ φ = π.parR w := by
  classical
  obtain ⟨M, m1, m2⟩ := (hF K n π).re w
  have key : ∀ φ, HasRealParameter (jR w) π.1 φ ↔ HasRealParameter (MonoidHom.id _) M φ := fun φ =>
    exists₃_congr fun β a ε => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => by
    refine arch_core hA hI π (jR w) ?_ (StandardMaximalCompactAdelic K n ⊓ ((Pi.evalMonoidHom _ w).comp
      ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))).ker) (isCompact_adelicMaximalCompact₄.isClosed.inter
      (isClosed_eq (show Continuous fun g : GA K (Fin n) => g.1.1 w by fun_prop) continuous_const)) inf_le_left
      (fun g k hk => ?_) (fun k hk => ?_) (hF K n π).ne m1 m2 (realStandardModule_eq_span β a ε ▸ isLieKModule_span_standard)
    · refine ((continuous_pi fun w' => ?_).prodMk continuous_const).prodMk continuous_const
      by_cases e : w' = w
      · subst e; simpa using continuous_id'
      · simpa [e] using continuous_const
    · refine Prod.ext (Prod.ext (funext fun w' => ?_) (by simp [jR])) (by simp [jR])
      by_cases e : w' = w
      · subst e; simp [show k.1.1 w' = 1 from hk.2]
      · simp [jR, e]
    · refine ⟨_, (mem_adelicMaximalCompact.1 hk).1 w, (StandardMaximalCompactAdelic K n).mul_mem hk (inv_mem (mem_adelicMaximalCompact.2
        ⟨fun w' => ?_, fun _ => one_mem _, one_mem _⟩)), by simp [jR]⟩
      by_cases e : w' = w
      · subst e; simpa [jR] using (mem_adelicMaximalCompact.1 hk).1 w'
      · simp [jR, e]
  obtain ⟨φ0, a, b⟩ := (hL n).1.1 M m1
  have : π.parR w = φ0 :=
    b _ ((key _).1 (Classical.epsilon_spec ⟨φ0, (key _).2 a⟩ : HasRealParameter (jR w) π.1 (π.parR w)))
  rw [this, key]; exact ⟨b _, fun e => e ▸ a⟩
def cjA : (RP K → GL (Fin n) ℝ) × (CP K → GL (Fin n) ℂ) →* (RP K → GL (Fin n) ℝ) × (CP K → GL (Fin n) ℂ) :=
  MonoidHom.mk' (fun x => (x.1, fun w => cjG (x.2 w))) fun _ _ => Prod.ext rfl (funext fun _ => map_mul _ _ _)
theorem archimedeanConj_archimedeanConj (x) : cjA (K := K) (n := n) (cjA x) = x := Prod.ext rfl (funext fun _ => conjGL_conjGL₃ _)
theorem continuous_archimedeanConj : Continuous (cjA (K := K) (n := n)) := continuous_fst.prodMk (continuous_pi fun w =>
  (SymplecticTransfer.glMap_cont Complex.continuous_conj).comp (by fun_prop))
theorem apply_eq_archimedeanConj_of_along (hJ : T.Conj) [IsCMField K] {e : GA K (Fin n) ≃ₜ* GA K (Fin n)}
    (h : Along (IsCMField.complexConj K).toRingEquiv e) (x) : e (x, 1) = (cjA x, 1) := by
  obtain ⟨h1, c, c1, c2, c3⟩ := h
  have f1 : ∀ y, e (1, (e.symm (1, y)).2) = (1, y) := fun y => by
    have : (1, y) = e (1, GeneralLinearGroup.map c.symm.toRingHom y) := by
      rw [c3]; congr 1; ext a b; simp
    rw [this, e.symm_apply_apply]
  have f2 : ∀ y, (1, (e (1, y)).2) = e (1, y) := fun y => by rw [c3]
  let e0 : GA K (Fin n) ≃ₜ* GA K (Fin n) :=
    { toFun := fun x => (cjA x.1, (e (1, x.2)).2)
      invFun := fun x => (cjA x.1, (e.symm (1, x.2)).2)
      left_inv := fun x => by simp only [archimedeanConj_archimedeanConj, f2, e.symm_apply_apply]
      right_inv := fun x => by simp only [archimedeanConj_archimedeanConj, f1]
      map_mul' := fun x y => Prod.ext (map_mul _ _ _) (by
        show _ = (e (1, x.2) * e (1, y.2)).2
        rw [← map_mul]; simp)
      continuous_toFun := (continuous_archimedeanConj.comp continuous_fst).prodMk (by fun_prop)
      continuous_invFun := (continuous_archimedeanConj.comp continuous_fst).prodMk (by fun_prop) }
  have e1 : ∀ x, e0 (x, 1) = (cjA x, 1) := fun x => congrArg (Prod.mk _) (congrArg Prod.snd (map_one e))
  rw [(hJ K K _ n).1.unique ⟨h1, c, c1, c2, c3⟩ (y₂ := e0) ⟨fun γ => ?_, c, c1, c2, fun h => ?_⟩, e1]
  · rw [e1]
    refine congrArg (·, 1) (Prod.ext (funext fun w => absurd w.2 ?_) (funext fun w => ?_))
    · exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
    · ext a b
      exact (IsCMField.complexEmbedding_complexConj K _ _).symm
  · show (cjA 1, (e (1, h)).2) = _
    rw [map_one, c3]
end AutomorphicRepresentationsGL.Loc
namespace AutomorphicRepresentationsGL
open Loc SymplecticTransfer
theorem locInf (hF : FlathTheorem) (hL : Langlands) (hI : T.Inv) (hC : T.Cusps) (hA : T.HeckeAbs) : T.LocInf := by
  intro K _ _ n π
  obtain ⟨c1, -, -, c4, -⟩ := hC K n π
  have su : Function.Surjective (adelicStarHom (K := K) (n := n)) := Function.RightInverse.surjective Loc.adelicStar_adelicStar
  have d1 : ∀ φ ∈ π.1, φ ∘ adelicStarHom ∈ π.dual.1 := fun φ h => (orElse_val π c1).ge ⟨φ, h, rfl⟩
  have d2 : ∀ χ : Hecke K, ∀ φ ∈ π.1, ⇑((Units.coeHom ℂ).comp (χ.χ.comp Loc.adelicDetHom₂)) * φ ∈ (π.tw χ).1 :=
    fun χ φ h => (orElse_val π (c4 χ)).ge ⟨φ, h, rfl⟩
  refine ⟨fun w => ?_, fun w => ?_⟩
  · have R := fun π : Cusp K (Fin n) => parR_iff hF hL hA hI π w
    have h := (R π _).2 rfl
    refine ⟨R π, ((R _ _).1 (parR_star adelicStarHom su (adelicStar_realEmbedding w) d1 h)).symm, fun π' e =>
      ((R _ _).1 (parR_bar (fun φ h => e ▸ Loc.mem_conjSubmodule_iff.2 (by rwa [star_star])) h)).symm, fun χ e t x hχ =>
      ((R _ _).1 (parR_mul e t x _ (fun g => ?_) (d2 χ) h)).symm, fun ω hω => parR_cc _ (fun φ h g => ?_) h⟩
    · exact (congrArg (fun z => (χ.χ z : ℂ)) (adelicDet_realEmbedding w g)).trans (hχ _)
    · rw [jR_scalar_eq_scA_detA, Loc.mul_adelicScalar_comm, hω φ h]
  · have R := fun π : Cusp K (Fin n) => complexParameter_iff_eq₂ hF hL hA hI π w
    have h := (R π _).2 rfl
    refine ⟨R π, ((R _ _).1 (complexParameter_starGL adelicStarHom su (adelicStar_complexEmbedding w) d1 h)).symm, fun χ k u hχ =>
      ((R _ _).1 (complexParameter_twist₂ k u _ (fun g => ?_) (d2 χ) h)).symm, fun ω hω => centralCharacter_eq_of_complexParameter ((Units.coeHom ℂ).comp
        (ω.χ.comp (Loc.adelicDetHom₂.comp ((jC w).comp (GeneralLinearGroup.scalar (Fin 1)))))) (fun φ h z g => ?_) h⟩
    · exact (congrArg (fun z => (χ.χ z : ℂ)) (adelicDet_complexEmbedding w g)).trans (hχ _)
    · rw [jC_scalar_eq_scA_detA, Loc.mul_adelicScalar_comm, hω φ h]; rfl
theorem complexConjLocalComponents_of_flath (hF : FlathTheorem) (hL : Langlands) (hI : T.Inv) (hA : T.HeckeAbs) (hJ : T.Conj) : T.ComplexConjLocalComponents := by
  intro K _ _ _ n π w
  have ex := ((hJ K K (IsCMField.complexConj K).toRingEquiv n).2 π).exists
  obtain ⟨e, h1, h2⟩ : IsConj _ (π.cj (IsCMField.complexConj K).toRingEquiv) π := by
    rw [Cusp.cj, dif_pos ex]; exact ex.choose_spec
  refine ((complexParameter_iff_eq₂ hF hL hA hI _ w _).1 (complexParameter_conj e.toMulEquiv.toMonoidHom e.surjective (fun g => ?_)
    (fun φ h => h2.ge ⟨φ, h, rfl⟩) ((complexParameter_iff_eq₂ hF hL hA hI π w _).2 rfl))).symm
  refine (apply_eq_archimedeanConj_of_along hJ h1 _).trans (congrArg (·, 1) (Prod.ext rfl (funext fun w' => ?_)))
  by_cases e : w' = w
  · subst e; simp [cjA]
  · simp [cjA, e]
end AutomorphicRepresentationsGL
end
end
section
open Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.BadulescuRenardClassification
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL.Loc
theorem interp {X : Type} (W : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ W] :
    ∃ s : Finset (X × (X → ℂ)), (∀ t ∈ s, t.2 ∈ W) ∧ ∀ w ∈ W, w = ∑ t ∈ s, w t.1 • t.2 := by
  classical
  let ev : X → Module.Dual ℂ W := fun x => LinearMap.proj x ∘ₗ W.subtype
  have top : Submodule.span ℂ (Set.range ev) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range ev)),
      (Submodule.eq_bot_iff _).2 fun w hw => Subtype.ext (funext fun x =>
        (Submodule.mem_dualCoannihilator w).1 hw (ev x) (Submodule.subset_span (Set.mem_range_self x)))]
    simp
  let b := Module.finBasis ℂ W
  have hh (j : Fin _) : ∃ c : X →₀ ℂ, (c.sum fun x a => a • ev x) = b.coord j :=
    Finsupp.mem_span_range_iff_exists_finsupp.1 (top ▸ Submodule.mem_top)
  choose c hc using hh
  let S := Finset.univ.biUnion fun j => (c j).support
  let φ : X → X → ℂ := fun x => ∑ j, c j x • (b j).1
  refine ⟨S.map ⟨fun x => (x, φ x), fun _ _ h => (Prod.ext_iff.1 h).1⟩, fun t ht => ?_, fun w hw => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 ht
    show φ x ∈ W
    exact W.sum_mem fun j _ => W.smul_mem _ (b j).2
  · have e (j) : b.repr ⟨w, hw⟩ j = ∑ x ∈ S, c j x * w x := by
      have := LinearMap.congr_fun (hc j) ⟨w, hw⟩
      rw [Finsupp.sum_of_support_subset _ (s := S) (Finset.subset_biUnion_of_mem (fun j => (c j).support)
        (Finset.mem_univ j)) _ (by simp)] at this
      simpa [ev] using this.symm
    have := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
    simp only [e, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_smul] at this
    rw [Finset.sum_map]
    conv_lhs => rw [← this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    show _ = w x • φ x
    simp [φ, Finset.smul_sum, smul_smul, mul_comm]
theorem mem_span_prod_of_update_mem {r : ℕ} {X : Fin r → Type} (x₀ : ∀ i, X i) (W : ∀ i, Submodule ℂ (X i → ℂ))
    [∀ i, FiniteDimensional ℂ (W i)] (F : (∀ i, X i) → ℂ) (h : ∀ i x, (fun y => F (Function.update x i y)) ∈ W i) :
    F ∈ Submodule.span ℂ {G | ∃ φ : ∀ i, X i → ℂ, (∀ i, φ i ∈ W i) ∧ G = fun l => ∏ i, φ i (l i)} := by
  classical
  let A (S : Finset (Fin r)) := Submodule.span ℂ {G | ∃ (φ : ∀ i, X i → ℂ) (x : ∀ i, X i), (∀ i, φ i ∈ W i) ∧
    G = fun l => (∏ i ∈ S, φ i (l i)) * F (S.piecewise x l)}
  have key (S) : F ∈ A S := by
    induction S using Finset.induction_on with
    | empty => exact Submodule.subset_span ⟨0, x₀, fun _ => zero_mem _, by simp⟩
    | insert i S hi ih =>
      refine (Submodule.span_le.2 ?_ : A S ≤ _) ih
      rintro _ ⟨φ, x, hφ, rfl⟩
      obtain ⟨s, h1, h2⟩ := interp (W i)
      have : (fun l => (∏ j ∈ S, φ j (l j)) * F (S.piecewise x l)) = ∑ t ∈ s, fun l =>
          (∏ j ∈ insert i S, Function.update φ i t.2 j (l j)) *
            F ((insert i S).piecewise (Function.update x i t.1) l) := by
        funext l
        have := congrFun (h2 _ (h i (S.piecewise x l))) (l i)
        rw [← Finset.piecewise_eq_of_notMem S x l hi, Function.update_eq_self,
          Finset.piecewise_eq_of_notMem S x l hi] at this
        rw [this, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.prod_insert hi, Function.update_self, Finset.piecewise_insert, Function.update_self,
          Finset.prod_congr rfl (s₂ := S) (f := fun j => Function.update φ i t.2 j (l j)) (g := fun j => φ j (l j)) fun j hj => by
            rw [Function.update_of_ne (by rintro rfl; exact hi hj)],
          Finset.piecewise_congr (s := S) (f' := x) (g' := l) (fun j hj =>
            Function.update_of_ne (by rintro rfl; exact hi hj) _ _) fun _ _ => rfl]
        simp; ring
      rw [SetLike.mem_coe, this]
      refine Submodule.sum_mem _ fun t ht => Submodule.subset_span ⟨_, _, fun j => ?_, rfl⟩
      by_cases e : j = i
      · subst e; simpa using h1 t ht
      · rw [Function.update_of_ne e]; exact hφ j
  refine (Submodule.span_le.2 ?_ : A Finset.univ ≤ _) (key _)
  rintro _ ⟨φ, x, hφ, rfl⟩
  have := Submodule.smul_mem _ (F x) (Submodule.subset_span (R := ℂ) (s := {G | ∃ φ : ∀ i, X i → ℂ,
    (∀ i, φ i ∈ W i) ∧ G = fun l : ∀ i, X i => ∏ i, φ i (l i)}) ⟨φ, hφ, rfl⟩)
  rw [SetLike.mem_coe]
  convert this using 1
  funext l; simp [mul_comm]
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem exists_unitary_mul_upperTriangular_iwasawa (g : GL (Fin n) 𝕜) :
    ∃ k : GL (Fin n) 𝕜, k.val * k.valᴴ = 1 ∧ (g * k).val.IsUpperTriangular := by
  have hG := PosDef.conjTranspose_mul_self (g⁻¹).val (mulVec_injective_of_isUnit (g⁻¹).isUnit)
  have h1 := LDL.diag_eq_lowerInv_conj hG
  have hp : (LDL.diag hG).PosDef := by
    rw [h1]; exact hG.mul_mul_conjTranspose_same (vecMul_injective_of_invertible _)
  have hd : ∀ i, 0 < LDL.diagEntries hG i := fun i => by simpa [LDL.diag] using hp.diag_pos (i := i)
  set A := (LDL.lowerInv hG)ᴴ * Matrix.diagonal fun i => (((√(RCLike.re (LDL.diagEntries hG i)))⁻¹ : ℝ) : 𝕜) with hA
  have h : Aᴴ * ((g⁻¹).valᴴ * (g⁻¹).val) * A = 1 := by
    rw [hA, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (_ * _) _ᴴ, ← Matrix.mul_assoc (LDL.lowerInv hG), ← Matrix.mul_assoc (LDL.lowerInv hG), ← h1,
      LDL.diag, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    obtain ⟨a, b⟩ := RCLike.pos_iff.1 (hd i)
    have e : LDL.diagEntries hG i = (RCLike.re (LDL.diagEntries hG i) : ℝ) := RCLike.ext (by simp) (by rw [b, RCLike.ofReal_im])
    have h2 := Real.mul_self_sqrt a.le
    have h3 := Real.sqrt_pos.2 a
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_ofReal]
    conv_lhs => enter [2, 1]; rw [e]
    rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_one]
    congr 1; field_simp; linarith
  have hd : A.det ≠ 0 := fun h0 => by
    have := congrArg det h
    rw [det_mul, h0] at this; simp at this
  refine ⟨g⁻¹ * GeneralLinearGroup.mkOfDetNeZero A hd, ?_, ?_⟩
  · exact mul_eq_one_comm.1 (by
      rw [← h]; show ((g⁻¹).val * A)ᴴ * ((g⁻¹).val * A) = _
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc])
  · rw [mul_inv_cancel_left]
    intro a b (h : b < a)
    show A a b = 0
    rw [hA, mul_diagonal, conjTranspose_apply, LDL.isLowerTriangular_lowerInv hG (OrderDual.toDual_lt_toDual.2 h), star_zero, zero_mul]
theorem iwasawa_decomposition₂ (g : GL (Fin n) 𝕜) : ∃ b : GL (Fin n) 𝕜, ∃ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), b.val.BlockTriangular id ∧ g = b * k :=
  let ⟨k, a, b⟩ := exists_unitary_mul_upperTriangular_iwasawa g
  ⟨g * k, k⁻¹, inv_mem (mem_unitaryMaximalCompact.2 (mul_eq_one_comm.1 a)), b, by simp⟩
theorem finiteUnder_of_rightTranslate_mem {H : Type} [Group H] {S : Set H} {f : H → ℂ} (W : Submodule ℂ (H → ℂ)) [FiniteDimensional ℂ W]
    (h : ∀ k ∈ S, rt k f ∈ W) : IsRightTranslationFinite S f :=
  Submodule.finiteDimensional_of_le (Submodule.span_le.2 (by rintro _ ⟨k, a, rfl⟩; exact h k a))
theorem rightTranslate_mem_span_translates {H : Type} [Group H] {S : Set H} (f : H → ℂ) {k} (h : k ∈ S) :
    rt k f ∈ Submodule.span ℂ ((fun k => rt k f) '' S) := Submodule.subset_span ⟨k, h, rfl⟩
def PrincipalSeriesSubmodule₂ (χ : Fin n → 𝕜 → ℂ) : Submodule ℂ (GL (Fin n) 𝕜 → ℂ) where
  carrier := principalSeriesKFinite χ
  zero_mem' := ⟨smoothG_const 0, finiteUnder_of_rightTranslate_mem ⊥ fun _ _ => rfl, by simp⟩
  add_mem' := fun {f g} a b => ⟨smoothG_add₂ a.1 b.1, by
    have := a.2.1; have := b.2.1
    unfold IsRightTranslationFinite at *
    exact finiteUnder_of_rightTranslate_mem (_ ⊔ _) fun k hk => Submodule.add_mem_sup (rightTranslate_mem_span_translates f hk) (rightTranslate_mem_span_translates g hk), fun p x h => by simp only [Pi.add_apply, a.2.2 p x h, b.2.2 p x h, mul_add]⟩
  smul_mem' := fun c f a => ⟨smoothG_smul c a.1, by
    have := a.2.1
    unfold IsRightTranslationFinite at *
    exact finiteUnder_of_rightTranslate_mem _ fun k hk => Submodule.smul_mem _ c (rightTranslate_mem_span_translates f hk),
    fun p x h => by simp only [Pi.smul_apply, a.2.2 p x h, smul_eq_mul]; ring⟩
theorem span_principalSeriesKFinite (χ : Fin n → 𝕜 → ℂ) : Submodule.span ℂ (principalSeriesKFinite χ) = PrincipalSeriesSubmodule₂ χ := Submodule.span_eq (PrincipalSeriesSubmodule₂ χ)
end AutomorphicRepresentationsGL.BadulescuRenardClassification
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.BadulescuRenardClassification
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL.Loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i)
abbrev LeviProductGL (𝕜 : Type) [RCLike 𝕜] {r : ℕ} (m : Fin r → ℕ) := ∀ i, GL (Fin (m i)) 𝕜
def SigmaBlockEquiv : (Σ i, Fin (m i)) ≃ Fin n :=
  (Equiv.sigmaCongrRight fun i => (o i).toEquiv).trans (Equiv.sigmaFiberEquiv β.blk)
theorem sigmaBlockEquiv_apply (i a) : SigmaBlockEquiv o ⟨i, a⟩ = (o i a).1 := rfl
theorem ex_o (x : Fin n) : ∃ i a, x = (o i a).1 := let ⟨⟨i, a⟩, e⟩ := (SigmaBlockEquiv o).surjective x; ⟨i, a, e.symm⟩
theorem blk_o (i a) : β.blk (o i a).1 = i := (o i a).2
theorem sum_o {M : Type} [AddCommMonoid M] (f : Fin n → M) : ∑ x, f x = ∑ i, ∑ a, f (o i a).1 := by
  rw [← (SigmaBlockEquiv o).sum_comp, Fintype.sum_sigma]; rfl
theorem prod_o {M : Type} [CommMonoid M] (f : Fin n → M) : ∏ x, f x = ∏ i, ∏ a, f (o i a).1 := by
  rw [← (SigmaBlockEquiv o).prod_comp, Fintype.prod_sigma]; rfl
def lev : LeviProductGL 𝕜 m →* GL (Fin n) 𝕜 := (Units.map (((reindexRingEquiv 𝕜 (SigmaBlockEquiv o)).toRingHom.comp
  (blockDiagonal'RingHom (fun i => Fin (m i)) 𝕜)).toMonoidHom)).comp MulEquiv.piUnits.symm.toMonoidHom
theorem lev_val (l : LeviProductGL 𝕜 m) (x y) : (lev o l).val (SigmaBlockEquiv o x) (SigmaBlockEquiv o y) = blockDiagonal' (fun i => (l i).val) x y := by
  simp [lev, MulEquiv.piUnits]
theorem lev_same (l : LeviProductGL 𝕜 m) (i a b) : (lev o l).val (o i a).1 (o i b).1 = (l i).val a b :=
  (lev_val o l ⟨i, a⟩ ⟨i, b⟩).trans (blockDiagonal'_apply_eq _ _ _ _)
theorem lev_ne (l : LeviProductGL 𝕜 m) {x y} (h : β.blk x ≠ β.blk y) : (lev o l).val x y = 0 := by
  obtain ⟨i, a, rfl⟩ := ex_o o x
  obtain ⟨j, b, rfl⟩ := ex_o o y
  rw [blk_o, blk_o] at h
  exact (lev_val o l ⟨i, a⟩ ⟨j, b⟩).trans (blockDiagonal'_apply_ne _ _ _ h)
theorem lev_P (l : LeviProductGL 𝕜 m) : InP β o l (lev o l) := ⟨fun _ _ h => lev_ne o l h.ne', lev_same o l⟩
variable {o} {l l' : LeviProductGL 𝕜 m} {p p' : GL (Fin n) 𝕜}
theorem InP.mul (h : InP β o l p) (h' : InP β o l' p') : InP β o (l * l') (p * p') :=
  ⟨fun _ _ e => BlockTriangular.mul (b := β.blk) (fun _ _ => h.1 _ _) (fun _ _ => h'.1 _ _) e, fun i a b => by
    rw [Units.val_mul, mul_apply, sum_o o, Finset.sum_eq_single i]
    · simp [h.2, h'.2, mul_apply]
    · refine fun j _ e => Finset.sum_eq_zero fun c _ => ?_
      rcases lt_or_gt_of_ne e with e | e
      · rw [h.1 _ _ (by rwa [blk_o, blk_o]), zero_mul]
      · rw [h'.1 _ _ (by rwa [blk_o, blk_o]), mul_zero]
    · simp⟩
theorem InP.tri (h : InP β o l p) (t : ∀ i, (l i).val.BlockTriangular id) : p.val.BlockTriangular id :=
  fun x y (e : y < x) => by
    rcases (β.mono e.le).lt_or_eq with c | c
    · exact h.1 _ _ c
    obtain ⟨i, a, rfl⟩ := ex_o o x
    obtain ⟨j, b, rfl⟩ := ex_o o y
    obtain rfl : j = i := by rwa [blk_o, blk_o] at c
    rw [h.2]; exact t j ((o j).lt_iff_lt.1 e)
theorem ex_P (o : ∀ i, Fin (m i) ≃o β.B i) (h : p.val.BlockTriangular id) :
    ∃ l : LeviProductGL 𝕜 m, InP β o l p ∧ ∀ i, (l i).val.BlockTriangular id := by
  have t (i) : (of fun a b => p.val (o i a).1 (o i b).1).BlockTriangular id :=
    fun a b (e : b < a) => h ((o i).strictMono e : (o i b).1 < (o i a).1)
  refine ⟨fun i => GeneralLinearGroup.mkOfDetNeZero _ (?_ : (of fun a b => p.val (o i a).1 (o i b).1).det ≠ 0),
    ⟨fun a b e => h (β.mono.reflect_lt e), fun _ _ _ => rfl⟩, t⟩
  rw [det_of_isUpperTriangular (t i)]
  exact Finset.prod_ne_zero_iff.2 fun a _ => tri_ne h _
theorem lev_K (h : ∀ i, l i ∈ UnitaryMaximalCompact 𝕜 (Fin (m i))) : lev o l ∈ UnitaryMaximalCompact 𝕜 (Fin n) := mem_unitaryMaximalCompact.2 (by
  have e : (lev o l).valᴴ = (lev o l⁻¹).val := by
    ext x y
    obtain ⟨x, rfl⟩ := (SigmaBlockEquiv o).surjective x
    obtain ⟨y, rfl⟩ := (SigmaBlockEquiv o).surjective y
    rw [conjTranspose_apply, lev_val, lev_val, ← conjTranspose_apply, blockDiagonal'_conjTranspose]
    congr 1; funext i
    exact (left_inv_eq_right_inv (mem_unitaryMaximalCompact.1 (h i)) (l i).mul_inv)
  rw [e, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one])
theorem rhoB_eq_half_card_sub (a : Fin n) : rhoB n a = (((Finset.univ.filter (a < ·)).card : ℂ) - (Finset.univ.filter (· < a)).card) / 2 := by
  rw [Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio, rhoB,
    Nat.cast_sub (by omega), Nat.cast_sub a.pos]
  push_cast; ring
theorem card_o (i) (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q] (R : Fin (m i) → Prop) [DecidablePred R]
    (h1 : ∀ x, β.blk x ≠ i → (P x ↔ Q x)) (h2 : ∀ a, P (o i a).1 ↔ R a) (h3 : ∀ x, β.blk x = i → ¬ Q x) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card + (Finset.univ.filter R).card := by
  simp only [Finset.card_filter]
  rw [sum_o o, sum_o o, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    add_comm, Finset.sum_eq_zero (f := fun a => if Q (o i a).1 then 1 else 0) fun a _ => if_neg (h3 _ (blk_o o i a)), zero_add]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun a _ => if_congr (h1 _ (by
      rw [blk_o]; exact Finset.ne_of_mem_erase hj)) rfl rfl
  · exact Finset.sum_congr rfl fun a _ => if_congr (h2 a) rfl rfl
theorem rho_o (i a) : rhoB n (o i a).1 = β.rho i + rhoB (m i) a := by
  have hb := blk_o o i a
  rw [rhoB_eq_half_card_sub, rhoB_eq_half_card_sub, SymplecticTransfer.Blocks.rho,
    card_o (o := o) i ((o i a).1 < ·) (i < β.blk ·) (a < ·) (fun x h => ⟨fun e => lt_of_le_of_ne (hb ▸ β.mono e.le) h.symm,
      fun e => β.mono.reflect_lt (by rwa [hb])⟩) (fun _ => (o i).lt_iff_lt) fun _ h => h.not_gt,
    card_o (o := o) i (· < (o i a).1) (β.blk · < i) (· < a) (fun x h => ⟨fun e => lt_of_le_of_ne (hb ▸ β.mono e.le) h,
      fun e => β.mono.reflect_lt (by rwa [hb])⟩) (fun _ => (o i).lt_iff_lt) fun _ h => h.not_lt]
  push_cast; ring
theorem ofReal_cpow_eq_exp_log {x : ℝ} (h : 0 < x) (s : ℂ) : (x : ℂ) ^ s = Complex.exp (Real.log x * s) := by
  rw [Complex.cpow_def_of_ne_zero (by simpa using h.ne'), Complex.ofReal_log h.le]
theorem nu_pos (g : GL (Fin n) 𝕜) : 0 < nu g := pow_pos (norm_pos_iff.2 g.det_ne_zero) _
def nuCpow (s : ℂ) : GL (Fin n) 𝕜 →* ℂ where
  toFun g := (nu g : ℂ) ^ s
  map_one' := by simp [nu]
  map_mul' a b := by
    rw [← Complex.mul_cpow_ofReal_nonneg (nu_pos a).le (nu_pos b).le]; simp [nu, mul_pow]
theorem nuCpow_neg_mul (s : ℂ) (g : GL (Fin n) 𝕜) : nuCpow (-s) g * nuCpow s g = 1 := by
  simp only [nuCpow, MonoidHom.coe_mk, OneHom.coe_mk, ofReal_cpow_eq_exp_log (nu_pos g), ← Complex.exp_add]; simp
theorem detNormPow_eq_one_of_mem_maximalCompact (s : ℂ) {k : GL (Fin n) 𝕜} (h : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : nuCpow s k = 1 := by
  have := congrArg (fun x => ‖det x‖) (mem_unitaryMaximalCompact.1 h)
  simp only [det_mul, det_conjTranspose, norm_mul, norm_star, det_one, norm_one] at this
  have : ‖k.val.det‖ = 1 := by nlinarith [norm_nonneg k.val.det]
  simp [nuCpow, nu, this]
theorem smoothG_nuCpow (s : ℂ) : SmoothG (nuCpow (𝕜 := 𝕜) (n := n) s) :=
  ⟨fun x => Complex.exp (((Module.finrank ℝ 𝕜 * Real.log ‖(Matrix.of x).det‖ : ℝ) : ℂ) * s),
    (ContDiffOn.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul
      ((contDiff_det_matrixOf.contDiffOn.norm 𝕜 (s := InvertibleMatrixSet 𝕜 (Fin n)) fun _ h => h).log fun _ h => norm_ne_zero_iff.2 h))) contDiffOn_const).cexp,
    fun g => by simp only [nuCpow, MonoidHom.coe_mk, OneHom.coe_mk, ofReal_cpow_eq_exp_log (nu_pos g)]; rw [nu, Real.log_pow]; rfl⟩
def cB (χ : Fin n → 𝕜 → ℂ) (b : GL (Fin n) 𝕜) : ℂ :=
  ∏ a, χ a (b.val a a) * (‖b.val a a‖ : ℂ) ^ ((Module.finrank ℝ 𝕜 : ℂ) * rhoB n a)
theorem cB_eq_prod_of_inP (χ : Fin n → 𝕜 → ℂ) (h : InP β o l p) (t : ∀ i, (l i).val.BlockTriangular id) :
    cB χ p = ∏ i, nuCpow (β.rho i) (l i) * cB (fun a => χ (o i a).1) (l i) := by
  rw [cB, prod_o o]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e (a) := norm_pos_iff.2 (tri_ne (t i) a)
  have : nuCpow (β.rho i) (l i) = ∏ a, Complex.exp (Real.log ‖(l i).val a a‖ * (Module.finrank ℝ 𝕜 * β.rho i)) := by
    simp only [nuCpow, MonoidHom.coe_mk, OneHom.coe_mk, ofReal_cpow_eq_exp_log (nu_pos _)]
    rw [nu, Real.log_pow, tri_det (t i), norm_prod, Real.log_prod fun a _ => (e a).ne', ← Complex.exp_sum,
      ← Finset.sum_mul]
    push_cast; congr 1; ring
  rw [this, cB, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [h.2, ofReal_cpow_eq_exp_log (e a), ofReal_cpow_eq_exp_log (e a), rho_o, mul_add, mul_add, Complex.exp_add]; ring
end AutomorphicRepresentationsGL.BadulescuRenardClassification
end
end
section
open Matrix
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.BadulescuRenardClassification
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL.Loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i)
def dl (β : SymplecticTransfer.Blocks n) {m : Fin β.r → ℕ} (l : LeviProductGL 𝕜 m) : ℂ := ∏ i, nuCpow (β.rho i) (l i)
theorem leviModulus_mul (l l' : LeviProductGL 𝕜 m) : dl β (l * l') = dl β l * dl β l' := by simp [dl, Finset.prod_mul_distrib]
theorem leviModulus_mulSingle (i) (y : GL (Fin (m i)) 𝕜) : dl β (Pi.mulSingle i y : LeviProductGL 𝕜 m) = nuCpow (β.rho i) y := by
  rw [dl, Finset.prod_eq_single i (fun j _ e => by rw [Pi.mulSingle_eq_of_ne e, map_one]) (by simp), Pi.mulSingle_eq_same]
theorem nuCpow_ne_zero (s : ℂ) (g : GL (Fin n) 𝕜) : nuCpow s g ≠ 0 := right_ne_zero_of_mul_eq_one (nuCpow_neg_mul s g)
theorem leviModulus_ne_zero (l : LeviProductGL 𝕜 m) : dl β l ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => nuCpow_ne_zero _ _
def sl (i) (g : GL (Fin n) 𝕜) (f : GL (Fin n) 𝕜 → ℂ) (y : GL (Fin (m i)) 𝕜) : ℂ :=
  f (lev o (Pi.mulSingle i y) * g)
def IsLeftDefinedSpace {k : ℕ} (C : Submodule ℂ (GL (Fin k) 𝕜 → ℂ)) : Prop :=
  ∀ φ ∈ C, (∀ g, rt g φ ∈ C) ∧ ∀ s, ⇑(nuCpow s) * φ ∈ C
abbrev dd (χ : Fin n → 𝕜 → ℂ) (C : ∀ i, Submodule ℂ (GL (Fin (m i)) 𝕜 → ℂ)) (i : Fin β.r) : Md 𝕜 :=
  ⟨m i, PrincipalSeriesSubmodule₂ (fun a => χ (o i a).1) ⊓ C i⟩
variable {χ : Fin n → 𝕜 → ℂ} {C : ∀ i, Submodule ℂ (GL (Fin (m i)) 𝕜 → ℂ)} {f : GL (Fin n) 𝕜 → ℂ}
theorem leviTensor_apply_triangular_mul {F} (h : F ∈ leviTensor (dd o χ C)) {b : LeviProductGL 𝕜 m} (t : ∀ i, (b i).val.BlockTriangular id) (l : LeviProductGL 𝕜 m) :
    F (b * l) = (∏ i, cB (fun a => χ (o i a).1) (b i)) * F l := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨φ, h, rfl⟩ := h
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (h i).1.2.2 _ _ (t i)
  | zero => simp
  | add _ _ _ _ a b => simp only [Pi.add_apply, a, b, mul_add]
  | smul c _ _ a => simp only [Pi.smul_apply, a, smul_eq_mul]; ring
theorem mulSingle_slice_mem_of_mem_ten (hC : ∀ i, IsLeftDefinedSpace (C i)) {F} (h : F ∈ leviTensor (dd o χ C)) (i) (l : LeviProductGL 𝕜 m) :
    (fun y : GL (Fin (m i)) 𝕜 => F (Pi.mulSingle i y * l : LeviProductGL 𝕜 m)) ∈ C i := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨φ, h, rfl⟩ := h
    convert (C i).smul_mem (∏ j ∈ Finset.univ.erase i, φ j (l j)) ((hC i _ (h i).2).1 (l i)) using 1
    funext y
    simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Pi.mul_apply, Pi.mulSingle_eq_same, Pi.smul_apply,
      smul_eq_mul, rt]
    rw [mul_comm]; congr 1
    exact Finset.prod_congr rfl fun j e => by rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase e), one_mul]
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | smul c _ _ a => exact (C i).smul_mem c a
def IsInducedSection₂ (d : Fin β.r → Md 𝕜) (o : ∀ i, Fin (d i).1 ≃o β.B i) (f : GL (Fin n) 𝕜 → ℂ) : Prop :=
  SmoothG f ∧ IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) f ∧ ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∃ F ∈ leviTensor d,
    ∀ l p, InP β o l p → f (p * k) = dl β l * F l
theorem stage1 (hC : ∀ i, IsLeftDefinedSpace (C i)) (h : IsInducedSection₂ (dd o χ C) o f) : f ∈ principalSeriesKFinite χ ∧ ∀ i g, sl o i g f ∈ C i := by
  refine ⟨⟨h.1, h.2.1, fun b g hb => ?_⟩, fun i g => ?_⟩
  all_goals
    obtain ⟨p, k, hk, hp, rfl⟩ := iwasawa_decomposition₂ g
    obtain ⟨l, pl, -⟩ := ex_P o hp
    obtain ⟨F, hF, e⟩ := h.2.2 k hk
  · obtain ⟨l', pl', t⟩ := ex_P o hb
    rw [← mul_assoc, e _ _ (pl'.mul pl), e _ _ pl, leviModulus_mul, leviTensor_apply_triangular_mul o hF t]
    change _ = cB χ b * _
    rw [cB_eq_prod_of_inP χ pl' t, Finset.prod_mul_distrib, dl]; ring
  · convert (C i).smul_mem (dl β l) ((hC i _ (mulSingle_slice_mem_of_mem_ten o hC hF i l)).2 (β.rho i)) using 1
    funext y
    rw [sl, ← mul_assoc, e _ _ ((lev_P o _).mul pl), leviModulus_mul, leviModulus_mulSingle]
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
theorem single_tri {i} {y : GL (Fin (m i)) 𝕜} (h : y.val.BlockTriangular id) (j) :
    ((Pi.mulSingle i y : LeviProductGL 𝕜 m) j).val.BlockTriangular id := by
  by_cases e : j = i
  · subst e; rwa [Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne e]; exact blockTriangular_one
theorem borelChar_one (h : ∀ a, χ a 1 = 1) : cB χ 1 = 1 := by simp [cB, h]
theorem smoothG_comp_mul_right {k : ℕ} (h : SmoothG f) {θ : GL (Fin k) 𝕜 → GL (Fin n) 𝕜} (g) (hθ : ∀ a b,
    ∃ F : (Fin k → Fin k → 𝕜) → 𝕜, ContDiffOn ℝ ∞ F (InvertibleMatrixSet 𝕜 _) ∧ ∀ g, (θ g).val a b = F (ent g)) :
    SmoothG fun y => f (θ y * g) := by
  obtain ⟨F, h, e⟩ := smoothG_rightTranslate h g
  choose G h1 h2 using hθ
  refine ⟨fun x => F fun a b => G a b x, h.comp (contDiffOn_pi.2 fun a => contDiffOn_pi.2 (h1 a)) fun x hx => ?_,
    fun y => (e _).trans (by simp only [h2]; rfl)⟩
  have := ent_mem (θ (GeneralLinearGroup.mkOfDetNeZero _ hx))
  unfold ent at this
  simp only [h2] at this; exact this
theorem smoothG_blockSlice (h : SmoothG f) (i g) : SmoothG (sl o i g f) := by
  refine smoothG_comp_mul_right h (θ := fun y => lev o (Pi.mulSingle i y)) g fun a b => ?_
  by_cases e : β.blk a = β.blk b
  · obtain ⟨j, a, rfl⟩ := ex_o o a
    obtain ⟨j', b, rfl⟩ := ex_o o b
    obtain rfl : j = j' := by rwa [blk_o, blk_o] at e
    by_cases e : j = i
    · subst e
      exact ⟨fun x => x a b, by fun_prop, fun y => by rw [lev_same, Pi.mulSingle_eq_same]; rfl⟩
    · exact ⟨_, contDiffOn_const, fun y => by rw [lev_same, Pi.mulSingle_eq_of_ne e]⟩
  · exact ⟨_, contDiffOn_const, fun y => lev_ne o _ e⟩
theorem stage2 (h1 : ∀ a, χ a 1 = 1) (hC : ∀ i, IsLeftDefinedSpace (C i)) (h : f ∈ principalSeriesKFinite χ) (h' : ∀ i g, sl o i g f ∈ C i) :
    IsInducedSection₂ (dd o χ C) o f := by
  refine ⟨h.1, h.2.1, fun k hk => ⟨fun l => (dl β l)⁻¹ * f (lev o l * k), ?_, fun l p hp => ?_⟩⟩
  swap
  · have u : InP β o 1 (p * lev o l⁻¹) := by simpa using hp.mul (lev_P o l⁻¹)
    have t (i) : ((1 : LeviProductGL 𝕜 m) i).val.BlockTriangular id := blockTriangular_one
    have := h.2.2 _ (lev o l * k) (u.tri t)
    change _ = cB χ _ * _ at this
    rw [cB_eq_prod_of_inP χ u t] at this
    simp only [Pi.one_apply, map_one, borelChar_one fun a => h1 _, map_inv, mul_assoc, inv_mul_cancel_left] at this
    rw [this, mul_inv_cancel_left₀ (leviModulus_ne_zero l)]; simp
  have := h.2.1
  unfold IsRightTranslationFinite at this
  let L (i) : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] (GL (Fin (m i)) 𝕜 → ℂ) :=
    { toFun := fun φ => ⇑(nuCpow (-β.rho i)) * sl o i 1 φ
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _
      map_smul' := fun _ _ => funext fun _ => mul_left_comm _ _ _ }
  let U (i) := (Submodule.span ℂ ((fun k => rt k f) '' UnitaryMaximalCompact 𝕜 (Fin n))).map (L i)
  let S (i) (x : LeviProductGL 𝕜 m) (y : GL (Fin (m i)) 𝕜) := (dl β (Function.update x i y))⁻¹ * f (lev o (Function.update x i y) * k)
  have up (i) (x : LeviProductGL 𝕜 m) (y) : Function.update x i y = Pi.mulSingle i y * Function.update x i 1 := by
    funext j
    by_cases e : j = i
    · subst e; simp
    · simp [e]
  have hS (i x) : S i x = (dl β (Function.update x i 1))⁻¹ •
      (⇑(nuCpow (-β.rho i)) * sl o i (lev o (Function.update x i 1) * k) f) := funext fun y => by
    simp only [S, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, sl]
    rw [up i x y, leviModulus_mul, leviModulus_mulSingle, map_mul, mul_assoc, mul_inv, eq_inv_of_mul_eq_one_left (nuCpow_neg_mul _ y)]; ring
  have hU (i) (g) (x : LeviProductGL 𝕜 m) (hx : x i = 1) (hg : g ∈ UnitaryMaximalCompact 𝕜 (Fin n)) :
      ⇑(nuCpow (-β.rho i)) * sl o i (lev o x * g) f ∈ U i := by
    choose b c hc hb e using fun j => iwasawa_decomposition₂ (x j)
    let b' := Function.update b i 1
    have t (j) : (b' j).val.BlockTriangular id := by
      by_cases e : j = i
      · subst e; simp only [b', Function.update_self]; exact blockTriangular_one
      · simp only [b', Function.update_of_ne e]; exact hb j
    have kc : lev o (Function.update c i 1) ∈ UnitaryMaximalCompact 𝕜 (Fin n) := lev_K fun j => by
      by_cases e : j = i
      · subst e; simp only [Function.update_self]; exact one_mem _
      · simp only [Function.update_of_ne e]; exact hc j
    refine ⟨_, Submodule.smul_mem _ (cB χ (lev o b')) (rightTranslate_mem_span_translates f (mul_mem kc hg)), funext fun y => ?_⟩
    have : (Pi.mulSingle i y * x : LeviProductGL 𝕜 m) = b' * (Pi.mulSingle i y * Function.update c i 1) := by
      funext j
      by_cases e' : j = i
      · subst e'; simp [b', hx]
      · simp [b', e', e j]
    change _ * (_ * f _) = _ * f _
    rw [← mul_assoc (lev o _) (lev o x), ← map_mul, this, map_mul, mul_assoc (lev o b'),
      h.2.2 _ _ ((lev_P o b').tri t), map_mul, mul_one, mul_assoc]; rfl
  have hD (i) (x : LeviProductGL 𝕜 m) : S i x ∈ (dd o χ C i).2 ⊓ U i := by
    have u (x) : S i x ∈ U i := hS i x ▸ (U i).smul_mem _ (hU i k _ (by simp) hk)
    refine ⟨?_, u x⟩
    rw [hS]
    refine Submodule.smul_mem _ _ ⟨⟨smoothG_mul (smoothG_nuCpow _) (smoothG_blockSlice o h.1 _ _), finiteUnder_of_rightTranslate_mem (U i) fun c hc => ?_,
      fun b y hb => ?_⟩, (hC i _ (h' i _)).2 _⟩
    · convert hU i (lev o (Pi.mulSingle i c) * k) (Function.update x i 1) (by simp) (mul_mem (lev_K fun j => by
        by_cases e : j = i
        · subst e; rwa [Pi.mulSingle_eq_same]
        · rw [Pi.mulSingle_eq_of_ne e]; exact one_mem _) hk) using 1
      have : (Pi.mulSingle i c * Function.update x i 1 : LeviProductGL 𝕜 m) = Function.update x i 1 * Pi.mulSingle i c := by
        funext j
        by_cases e' : j = i
        · subst e'; simp
        · simp [e']
      funext y
      simp only [rt, Pi.mul_apply, sl, Pi.mulSingle_mul, map_mul, detNormPow_eq_one_of_mem_maximalCompact _ hc, mul_one]
      rw [← mul_assoc (lev o (Function.update x i 1)), ← map_mul (lev o) (Function.update x i 1), ← this, map_mul]
      simp only [mul_assoc]
    · have t := single_tri hb
      simp only [Pi.mul_apply, sl, Pi.mulSingle_mul, map_mul, mul_assoc]
      rw [h.2.2 _ _ ((lev_P o _).tri t)]
      change _ * (_ * (cB χ _ * _)) = cB _ _ * _
      rw [cB_eq_prod_of_inP χ (lev_P o _) t, Finset.prod_eq_single i (fun j _ e => by
        rw [Pi.mulSingle_eq_of_ne e, map_one, borelChar_one fun a => h1 _, one_mul]) (by simp), Pi.mulSingle_eq_same]
      linear_combination (cB (fun a => χ (o i a).1) b * nuCpow (-β.rho i) y *
        f (lev o (Pi.mulSingle i y) * (lev o (Function.update x i 1) * k))) * nuCpow_neg_mul (β.rho i) b
  refine Submodule.span_mono ?_ (mem_span_prod_of_update_mem (1 : LeviProductGL 𝕜 m) (fun i => (dd o χ C i).2 ⊓ U i) _ hD)
  rintro _ ⟨φ, a, rfl⟩
  exact ⟨φ, fun i => (a i).1, rfl⟩
theorem stage (h1 : ∀ a, χ a 1 = 1) (hC : ∀ i, IsLeftDefinedSpace (C i)) :
    ind β (dd o χ C) o = Submodule.span ℂ {f | f ∈ principalSeriesKFinite χ ∧ ∀ i g, sl o i g f ∈ C i} :=
  congrArg _ (Set.ext fun _ => ⟨stage1 o hC, fun h => stage2 o h1 hC h.1 h.2⟩)
end AutomorphicRepresentationsGL.BadulescuRenardClassification
end
end
section
open Matrix MeasureTheory
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.BadulescuRenardClassification
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL.Loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {P M V : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} {T}
theorem lieCompactModuleMap_lieDerivative (h : IsGKModuleMap (MonoidHom.id _) P V T) {f} (hf : f ∈ P) (X) : T (lD X f) = lD X (T f) :=
  funext fun g => (lD_eq_of_hasDerivAt ((h f hf).2.2 X g)).symm
theorem maps_le (h : IsGK P) (h0 : P ≠ ⊥) (e : P ≤ V) : Maps (MonoidHom.id _) P V :=
  ⟨LinearMap.id, fun f hf => ⟨e hf, fun _ _ => rfl, hasDerivAt_lD_of_smoothG (h f hf).1⟩, (Submodule.ne_bot_iff _).1 h0⟩
theorem maps_symm (hP : IsIrreducibleAdmissibleLieKModule P) (hM : IsIrreducibleAdmissibleLieKModule M) (h : Maps (MonoidHom.id _) P M) : Maps (MonoidHom.id _) M P := by
  obtain ⟨T, t, f, hf, f0⟩ := h
  have k : P ⊓ T.ker = ⊥ := (hP.2.2.1 _ inf_le_left fun x hx => ⟨(hP.1 x hx.1).1, (hP.1 x hx.1).2.1,
    fun k hk => ⟨(hP.1 x hx.1).2.2.1 k hk, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, (t x hx.1).2.1 k hk, show T x = 0 from hx.2]; rfl⟩,
    fun X => ⟨(hP.1 x hx.1).2.2.2 X, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, lieCompactModuleMap_lieDerivative t hx.1, show T x = 0 from hx.2]
      exact funext fun g => lD_eq_of_hasDerivAt (hasDerivAt_const _ _)⟩⟩).resolve_right fun e => f0 (e.ge hf).2
  have s : P.map T = M := (hM.2.2.1 _ (Submodule.map_le_iff_le_comap.2 fun x hx => (t x hx).1) (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hM.1 _ (t x hx).1).1, (hM.1 _ (t x hx).1).2.1,
      fun k hk => ⟨_, (hP.1 x hx).2.2.1 k hk, (t x hx).2.1 k hk⟩,
      fun X => ⟨_, (hP.1 x hx).2.2.2 X, lieCompactModuleMap_lieDerivative t hx X⟩⟩)).resolve_left fun e => f0 (e.le ⟨f, hf, rfl⟩)
  obtain ⟨g, hg⟩ := (T ∘ₗ P.subtype).exists_leftInverse_of_injective (
    (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext (k.le ⟨x.2, hx⟩))
  have e (x) (hx : x ∈ P) : (P.subtype ∘ₗ g) (T x) = x := congrArg Subtype.val (LinearMap.congr_fun hg ⟨x, hx⟩)
  refine ⟨P.subtype ∘ₗ g, fun y hy => ?_, T f, (t f hf).1, by rw [e f hf]; rintro rfl; exact f0 T.map_zero⟩
  obtain ⟨x, hx, rfl⟩ := s.ge hy
  refine ⟨by rwa [e x hx], fun k hk => ?_, fun X g => ?_⟩
  · rw [e x hx, ← show T (rt k x) = rt k (T x) from (t x hx).2.1 k hk, e _ ((hP.1 x hx).2.2.1 k hk)]; rfl
  · rw [e x hx, ← show T (lD X x) = lieDerivativeAlong _ X (T x) from lieCompactModuleMap_lieDerivative t hx X, e _ ((hP.1 x hx).2.2.2 X)]
    exact hasDerivAt_lD_of_smoothG (hP.1 x hx).1 X g
theorem Eqv.refl {x : Md 𝕜} (h : IsIrreducibleAdmissibleLieKModule x.2) : Eqv x x := ⟨_, _, _, rfl, rfl, maps_le h.1 h.2.1 le_rfl⟩
theorem Eqv.symm {x y : Md 𝕜} (hx : IsIrreducibleAdmissibleLieKModule x.2) (hy : IsIrreducibleAdmissibleLieKModule y.2) : Eqv x y → Eqv y x := by
  rintro ⟨m, P, P', rfl, rfl, h⟩; exact ⟨_, _, _, rfl, rfl, maps_symm hx hy h⟩
theorem Eqv.trans {x y z : Md 𝕜} (hy : IsIrreducibleAdmissibleLieKModule y.2) : Eqv x y → Eqv y z → Eqv x z := by
  rintro ⟨m, P, P', rfl, rfl, h⟩ ⟨m', Q, Q', e, rfl, h'⟩
  cases e; exact ⟨_, _, _, rfl, rfl, maps_comp hy h h'⟩
theorem eqv_iff : Eqv (⟨n, P⟩ : Md 𝕜) ⟨n, M⟩ ↔ Maps (MonoidHom.id _) P M :=
  ⟨fun ⟨_, _, _, a, b, h⟩ => by cases a; cases b; exact h, fun h => ⟨_, _, _, rfl, rfl, h⟩⟩
theorem maps_eig (h : Maps (MonoidHom.id _) P V) (D : (GL (Fin n) 𝕜 → ℂ) → GL (Fin n) 𝕜 → ℂ)
    (c : ∀ T, IsGKModuleMap (MonoidHom.id _) P V T → ∀ f ∈ P, T (D f) = D (T f)) {s s' : ℂ}
    (a : ∀ f ∈ P, D f = s • f) (b : ∀ f ∈ V, D f = s' • f) : s = s' := by
  obtain ⟨T, t, f, hf, f0⟩ := h
  have := c T t f hf
  rw [a f hf, b _ (t f hf).1, map_smul] at this
  exact smul_left_injective ℂ f0 this
theorem exp_sc (z : 𝕜) (t : ℝ) (u : 𝕜ˣ) (h : u.val = NormedSpace.exp (t * z)) :
    matrixExpGL (diagonal fun _ : Fin n => z) t = GeneralLinearGroup.scalar _ u := Units.ext (by
  rw [expG_val, ← diagonal_smul, exp_diagonal]
  ext i k; simp [h, GeneralLinearGroup.scalar, diagonal_apply, Pi.exp_def, RCLike.real_smul_eq_coe_mul])
theorem lD_diagonal_eq_smul_of_mem_prin {χ : Fin n → 𝕜 → ℂ} (z : 𝕜) {s : ℂ} (u : ℝ → 𝕜ˣ) (h : ∀ t, (u t).val = NormedSpace.exp (t * z))
    (e : ∀ t, ∏ a, χ a (u t) = Complex.exp (t * s)) {f} (hf : f ∈ principalSeriesKFinite χ) :
    lD (diagonal fun _ => z) f = s • f := funext fun g => lD_eq_of_hasDerivAt (by
  simp only [exp_sc z _ _ (h _), prin_apply_mul_scalar hf, e]
  simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const s).cexp).mul_const (f g))
def ue (𝕜 : Type) [RCLike 𝕜] (t : ℝ) : 𝕜ˣ := Units.mk0 ((Real.exp t : ℝ) : 𝕜) (by simp)
theorem unitExp_val (t : ℝ) : (ue 𝕜 t).val = NormedSpace.exp ((t : 𝕜) * 1) := by
  rw [mul_one, ue, Units.val_mk0, Real.exp_eq_exp_ℝ]; exact NormedSpace.algebraMap_exp_comm t
theorem InD.e_eq {e} (h : InD ⟨n, P⟩ e) {s : ℂ} (a : ∀ f ∈ P, lD (diagonal fun _ => 1) f = s • f) :
    s.re = n * Module.finrank ℝ 𝕜 * e := by
  obtain ⟨-, -, V, -, ⟨T, t, f, hf, f0⟩, v⟩ := h
  obtain ⟨g, hg⟩ := Function.ne_iff.1 f0
  have d := ((t f hf).2.2 (diagonal fun _ => 1) g).norm_sq
  have w (r : ℝ) : nu (GeneralLinearGroup.scalar (Fin n) (ue 𝕜 r)) ^ e = Real.exp (r * (n * Module.finrank ℝ 𝕜 * e)) := by
    simp [nu, GeneralLinearGroup.scalar, ue, ← Real.exp_nat_mul, ← Real.exp_mul]; ring
  rw [show lieDerivativeAlong _ _ f = _ from a f hf, map_smul] at d
  simp only [MonoidHom.id_apply, expG_zero, mul_one] at d
  simp only [exp_sc 1 _ _ (unitExp_val _), (v _ (t f hf).1).1, w] at d
  have := d.unique ((((hasDerivAt_id (0 : ℝ)).mul_const (n * Module.finrank ℝ 𝕜 * e)).exp.mul_const ‖T f g‖).pow 2)
  have p : 0 < ‖T f g‖ ^ 2 := pow_pos (norm_pos_iff.2 hg) 2
  have q : inner ℝ (T f g) ((s • T f) g) = s.re * ‖T f g‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [q] at this
  apply mul_right_cancel₀ p.ne'
  simp at this; linarith
theorem inD_chM_of_norm_eq (χ : 𝕜 →* ℂ) (sm : ContDiffOn ℝ ∞ χ {x | x ≠ 0}) {e : ℝ}
    (he : ∀ z : 𝕜ˣ, ‖χ z‖ = (‖z.val‖ ^ Module.finrank ℝ 𝕜) ^ e) : InD (chM χ) e := by
  have r0 : rhoB 1 0 = 0 := by simp [rhoB]
  have f0 : ⇑(charCompDet (n := 1) χ) ∈ principalSeriesKFinite fun _ => ⇑χ := by
    simpa using cdet_mul_mem_prin (n := 1) (χ := fun _ _ => 1) (f := 1) sm
      ⟨smoothG_const 1, finiteUnder_of_rightTranslate_mem (Submodule.span ℂ {1}) fun _ _ => Submodule.subset_span rfl, fun b g _ => by simp [r0]⟩
  have f1 (f) (h : f ∈ principalSeriesKFinite fun _ : Fin 1 => ⇑χ) : f = f 1 • ⇑(charCompDet (n := 1) χ) := funext fun g => by
    have := h.2.2 g 1 fun a b (c : b < a) => absurd (Subsingleton.elim b a) c.ne
    simpa [r0, cdet_apply_eq_det, det_unique, mul_comm] using this
  have n0 : PrincipalSeriesSubmodule₂ (fun _ : Fin 1 => ⇑χ) ≠ ⊥ := fun e => by simpa using congrFun (e.le f0) 1
  have gk : IsGK (PrincipalSeriesSubmodule₂ fun _ : Fin 1 => ⇑χ) := span_principalSeriesKFinite (fun _ : Fin 1 => ⇑χ) ▸ isGK_span_prin
  rw [chM, span_principalSeriesKFinite]
  refine ⟨one_pos, ⟨gk, n0, fun Q hQ _ => or_iff_not_imp_left.2 fun q => le_antisymm hQ fun f hf => ?_,
    fun W _ _ _ => ⟨Submodule.span ℂ {⇑(charCompDet χ)}, inferInstance, fun T a _ f hf => f1 _ (a f hf) ▸
      Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩⟩, _, gk, maps_le gk n0 le_rfl, fun φ hφ => ⟨fun z g => ?_, ?_⟩⟩
  · obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 q
    have x1 : x 1 ≠ 0 := fun e => x0 (by rw [f1 x (hQ hx), e, zero_smul])
    rw [f1 f hf, ← inv_smul_smul₀ x1 ⇑(charCompDet χ), ← f1 x (hQ hx)]
    exact Q.smul_mem _ (Q.smul_mem _ hx)
  · rw [prin_apply_mul_scalar hφ]; simp [he, nu, GeneralLinearGroup.scalar]
  have : G1 𝕜 1 = UnitaryMaximalCompact 𝕜 (Fin 1) := congrArg _ (Set.ext fun g => by
    have d : Module.finrank ℝ 𝕜 ≠ 0 := Module.finrank_pos.ne'
    simp only [Set.mem_ofPred_eq, nu, pow_eq_one_iff_of_nonneg (norm_nonneg _) d, det_unique, ← Matrix.ext_iff,
      Fin.forall_fin_one, mul_apply, Fin.sum_univ_one, conjTranspose_apply, one_apply_eq, RCLike.star_def,
      RCLike.conj_mul, Fin.default_eq_zero]
    norm_cast
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).symm)
  have : CompactSpace (G1 𝕜 1) := isCompact_iff_compactSpace.1 (this ▸ isCompact_unitaryMaximalCompact)
  borelize ↥(G1 𝕜 1)
  have c : Continuous fun g : G1 𝕜 1 => φ g := smoothG_continuous_comp hφ.1 fun a b =>
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem a b
  exact ⟨_, inferInstance, Measure.haar, inferInstance, c.memLp_of_hasCompactSupport (.of_compactSpace _)⟩
end AutomorphicRepresentationsGL.BadulescuRenardClassification
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.BadulescuRenardClassification
open AutomorphicRepresentationsGL.Loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {Λ : Type}
theorem InD.of_eqv {x y : Md 𝕜} {e} (hy : IsIrreducibleAdmissibleLieKModule y.2) (h' : Eqv y x) (h : InD x e) : InD y e := by
  obtain ⟨m, P, P', rfl, rfl, h'⟩ := h'
  obtain ⟨a, b, V, c, d, e⟩ := h
  exact ⟨a, hy, V, c, maps_comp b h' d, e⟩
theorem Eqv.dim {x y : Md 𝕜} : Eqv x y → x.1 = y.1 := by rintro ⟨m, P, P', rfl, rfl, -⟩; rfl
theorem ex_equiv {ι κ α : Type} [Fintype ι] [Fintype κ] (f : ι → α) (g : κ → α)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ e : ι ≃ κ, ∀ i, g (e i) = f i := by
  classical
  have : ∀ a, Nonempty ({i // f i = a} ≃ {j // g j = a}) := fun a => Fintype.card_eq.1 (by
    have := congrArg (Multiset.count a) h
    simpa [Multiset.count_map, Fintype.card_subtype, eq_comm, Finset.card] using this)
  exact ⟨Equiv.ofFiberEquiv fun a => (this a).some, Equiv.ofFiberEquiv_map _⟩
structure IndexedModuleFamily (E : Λ → ℕ → Md 𝕜) (ex : Λ → ℝ) (ε₀ : Λ → ℕ) : Prop where
  mem : ∀ c ε, ∃ e, InD (E c ε) e
  ex : ∀ c ε e, InD (E c ε) e → e = ex c
  all : ∀ x e, InD x e → ∃ c, Eqv x (E c (ε₀ c))
  inj : ∀ c ε c' ε', Eqv (E c ε) (E c' ε') → c = c'
def Par (E : Λ → ℕ → Md 𝕜) (ex : Λ → ℝ) (M : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) (φ : Multiset Λ) : Prop :=
  ∃ (β : SymplecticTransfer.Blocks n) (a : Fin β.r → Λ) (ε : Fin β.r → ℕ) (o : ∀ i, Fin (E (a i) (ε i)).1 ≃o β.B i),
    (Antitone fun i => ex (a i)) ∧ φ = Finset.univ.val.map a ∧
    Maps (MonoidHom.id _) (ind β (fun i => E (a i) (ε i)) o) M
variable {E : Λ → ℕ → Md 𝕜} {ex ε₀}
theorem IndexedModuleFamily.mem' (L : IndexedModuleFamily E ex ε₀) (c ε) : InD (E c ε) (ex c) := let ⟨_, h⟩ := L.mem c ε; L.ex _ _ _ h ▸ h
theorem IndexedModuleFamily.eqv (L : IndexedModuleFamily E ex ε₀) (c ε ε') : Eqv (E c ε) (E c ε') := by
  obtain ⟨c₁, h⟩ := L.all _ _ (L.mem' c ε)
  obtain ⟨c₂, h'⟩ := L.all _ _ (L.mem' c ε')
  obtain rfl := L.inj _ _ _ _ h
  obtain rfl := L.inj _ _ _ _ h'
  exact h.trans (L.mem' _ _).2.1 (h'.symm (L.mem' _ _).2.1 (L.mem' _ _).2.1)
theorem IndexedModuleFamily.class (L : IndexedModuleFamily E ex ε₀) (H : ArchimedeanLanglandsClassification₃ 𝕜) :
    (∀ M : Submodule ℂ (GL (Fin n) 𝕜 → ℂ), IsIrreducibleAdmissibleLieKModule M → ∃! φ, Par E ex M φ) ∧
    ∀ (M M' : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) φ, IsIrreducibleAdmissibleLieKModule M → IsIrreducibleAdmissibleLieKModule M' → Par E ex M φ → Par E ex M' φ →
      Maps (MonoidHom.id _) M M' := by
  obtain ⟨h1, h2, h3⟩ := H n
  refine ⟨fun M hM => existsUnique_of_exists_of_unique ?_ ?_, ?_⟩
  · obtain ⟨D, hD⟩ := h3 M hM
    obtain ⟨e, he, an⟩ := D.std
    choose c hc using fun i => L.all _ _ (he i)
    have q (i) := (hc i).symm (he i).2.1 (L.mem' _ _).2.1
    have an' : Antitone fun i => ex (c i) := by
      rwa [← funext fun i => L.ex _ _ _ ((he i).of_eqv (L.mem' _ _).2.1 (q i))]
    let D' : SD 𝕜 n := ⟨D.β, fun i => E (c i) (ε₀ (c i)), fun i => (Fin.castOrderIso (q i).dim).trans (D.o i),
      _, fun i => L.mem' _ _, an'⟩
    obtain ⟨M', hM', m⟩ := h1 D'
    exact ⟨_, D.β, c, _, D'.o, an', rfl, maps_comp hM' m ((h2 D' D M' M hM' hM m hD).2 ⟨.refl _, q⟩)⟩
  · rintro _ _ ⟨β, a, ε, o, an, rfl, m⟩ ⟨β', a', ε', o', an', rfl, m'⟩
    obtain ⟨σ, h⟩ := (h2 ⟨β, _, o, _, fun i => L.mem' _ _, an⟩ ⟨β', _, o', _, fun i => L.mem' _ _, an'⟩ M M hM hM
      m m').1 (maps_le hM.1 hM.2.1 le_rfl)
    rw [← Multiset.map_univ_val_equiv σ, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => L.inj _ _ _ _ (h i)
  · rintro M M' _ hM hM' ⟨β, a, ε, o, an, rfl, m⟩ ⟨β', a', ε', o', an', e, m'⟩
    obtain ⟨σ, h⟩ := ex_equiv _ _ e
    exact (h2 ⟨β, _, o, _, fun i => L.mem' _ _, an⟩ ⟨β', _, o', _, fun i => L.mem' _ _, an'⟩ M M' hM hM'
      m m').2 ⟨σ, fun i => by
        change Eqv (E (a i) _) (E (a' (σ i)) _); rw [h i]; exact L.eqv _ _ _⟩
theorem stage' {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i) {χ : Fin n → 𝕜 → ℂ}
    {C P : ∀ i, Submodule ℂ (GL (Fin (m i)) 𝕜 → ℂ)} (h1 : ∀ a, χ a 1 = 1) (hC : ∀ i, IsLeftDefinedSpace (C i))
    (hP : ∀ i, P i = PrincipalSeriesSubmodule₂ (fun a => χ (o i a).1) ⊓ C i) : ind β (fun i => ⟨m i, P i⟩) o =
      Submodule.span ℂ {f | f ∈ principalSeriesKFinite χ ∧ ∀ i g, sl o i g f ∈ C i} := by
  obtain rfl := funext hP; exact stage o h1 hC
def ComplexCharacterModule (a : ℤ × ℂ) (_ : ℕ) : Md ℂ := chM (chC a.1 a.2)
theorem lieDerivative_scalar_complexChar (k u) (z s : ℂ) (h : ∀ t : ℝ, chC k u (Complex.exp (t * z)) = Complex.exp (t * s)) :
    ∀ f ∈ Submodule.span ℂ (principalSeriesKFinite fun _ : Fin 1 => chC k u), lD (diagonal fun _ => z) f = s • f := fun f hf =>
  lD_diagonal_eq_smul_of_mem_prin (χ := fun _ => chC k u) z (fun t => Units.mk0 (Complex.exp (t * z)) (Complex.exp_ne_zero _))
    (fun t => by simp [Complex.exp_eq_exp_ℂ]) (fun t => by simpa using h t) (by rwa [span_principalSeriesKFinite] at hf)
theorem chC_one (k u) : ∀ f ∈ Submodule.span ℂ (principalSeriesKFinite fun _ : Fin 1 => chC k u),
    lD (diagonal fun _ => 1) f = (2 * u) • f := lieDerivative_scalar_complexChar k u 1 _ fun t => by
  rw [complexChar_eq_zpow_mul_exp _ _ (Complex.exp_ne_zero _)]; simp [Complex.norm_exp]
theorem lieDerivative_I_complexChar (k : ℤ) (u) : ∀ f ∈ Submodule.span ℂ (principalSeriesKFinite fun _ : Fin 1 => chC k u),
    lD (diagonal fun _ => Complex.I) f = (k * Complex.I) • f := lieDerivative_scalar_complexChar k u _ _ fun t => by
  rw [complexChar_eq_zpow_mul_exp _ _ (Complex.exp_ne_zero _), Complex.norm_exp_ofReal_mul_I]
  simp [← Complex.exp_int_mul]; ring_nf
theorem discreteSeries_list_complex (h : ComplexDiscreteSeriesClassification) : IndexedModuleFamily ComplexCharacterModule (·.2.re) 0 where
  mem c _ := ⟨c.2.re, inD_chM_of_norm_eq (complexCharHom c.1 c.2) (contDiffOn_complexCharHom _ _) fun z => by
    change ‖chC _ _ _‖ = _
    have := norm_pos_iff.2 z.ne_zero
    rw [chC, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos this, Complex.finrank_real_complex, ← Real.rpow_natCast,
      ← Real.rpow_mul this.le]
    simp [this.ne']⟩
  ex c _ e h := by
    have := InD.e_eq h (chC_one _ _)
    simp at this; exact this.symm
  all x e hx := let ⟨k, u, h⟩ := h x e hx; ⟨(k, u), h⟩
  inj c _ c' _ h := by
    have h := eqv_iff.1 h
    have a := maps_eig h _ (fun T t f hf => lieCompactModuleMap_lieDerivative t hf _) (chC_one _ _) (chC_one _ _)
    have b := maps_eig h _ (fun T t f hf => lieCompactModuleMap_lieDerivative t hf _) (lieDerivative_I_complexChar _ _) (lieDerivative_I_complexChar _ _)
    exact Prod.ext (by simpa using b) (by simpa using a)
theorem ind_C {β : SymplecticTransfer.Blocks n} (a : Fin β.r → ℤ × ℂ) (o : ∀ i, Fin 1 ≃o β.B i) :
    ind β (fun i => ComplexCharacterModule (a i) 0) o = Submodule.span ℂ (principalSeriesKFinite fun x => chC (a (β.blk x)).1 (a (β.blk x)).2) := by
  refine (stage' (m := fun _ => 1) o (χ := fun x => chC (a (β.blk x)).1 (a (β.blk x)).2) (C := fun _ => ⊤)
    (fun _ => by simp [chC]) (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩) fun i => ?_).trans (by simp)
  simp only [span_principalSeriesKFinite, inf_top_eq, (o i _).2]
theorem complexParameter_id_eq (M : Submodule ℂ (GL (Fin n) ℂ → ℂ)) : HasComplexParameter (MonoidHom.id _) M = Par ComplexCharacterModule (·.2.re) M := by
  ext φ
  constructor
  · rintro ⟨a, an, rfl, m⟩
    let β : SymplecticTransfer.Blocks n := ⟨n, id, monotone_id, Function.surjective_id⟩
    let o (i) : Fin 1 ≃o β.B i := monoEquivOfFin _ (Fintype.card_eq_one_iff.2 ⟨⟨i, rfl⟩, fun x => Subtype.ext x.2⟩)
    exact ⟨β, a, 0, o, an, rfl, (ind_C (β := β) a o).symm ▸ m⟩
  · rintro ⟨β, a, ε, o, an, rfl, m⟩
    have inj : Function.Injective β.blk := fun x y e => congrArg Subtype.val
      ((o (β.blk y)).symm.injective (a₁ := ⟨x, e⟩) (a₂ := ⟨y, rfl⟩) (Subsingleton.elim (α := Fin 1) _ _))
    refine ⟨fun x => a (β.blk x), an.comp_monotone β.mono, ?_, ind_C a o ▸ m⟩
    rw [← Multiset.map_univ_val_equiv (Equiv.ofBijective _ ⟨inj, β.surj⟩), Multiset.map_map]; rfl
end AutomorphicRepresentationsGL.BadulescuRenardClassification
end
end
section
open Matrix PowerSeries Finset
noncomputable section
namespace AutomorphicRepresentationsGL.ArchimedeanBaseChange
open BadulescuRenardClassification
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
def Rel (A : Matrix (Fin n) (Fin n) (Module.End ℂ V)) : Prop :=
  ∀ a b, Commute (diagonal (fun _ => A a b) - single b a 1) A
theorem Rel.pow {A : Matrix (Fin n) (Fin n) (Module.End ℂ V)} (h : Rel A) (k : ℕ) (a b c : Fin n) :
    A a c * (A ^ k) c b = (A ^ k) c b * A a c + (A ^ k) a b - if a = b then (A ^ k) c c else 0 := by
  have := congrFun (congrFun ((h a c).pow_right k).eq c) b
  simp only [sub_mul, mul_sub, Matrix.sub_apply, diagonal_mul, mul_diagonal, single_mul_apply_same, one_mul] at this
  rw [sub_eq_iff_eq_add] at this
  rw [this]
  by_cases e : a = b
  · subst e; simp; abel
  · rw [mul_single_apply_of_ne _ _ _ _ _ (Ne.symm e), if_neg e]; simp
variable {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i)
  {A : Matrix (Fin n) (Fin n) (Module.End ℂ V)} {K : Submodule ℂ V}
theorem up (h : Rel A) (hN : ∀ a b, β.blk a < β.blk b → ∀ v, A a b v ∈ K)
    (hS : ∀ a b, β.blk a = β.blk b → ∀ v ∈ K, A a b v ∈ K) (k : ℕ) :
    ∀ a b, β.blk a < β.blk b → ∀ v, (A ^ k) a b v ∈ K := by
  induction k with
  | zero => intro a b e v; rw [pow_zero, one_apply_ne (by rintro rfl; exact e.false)]; exact K.zero_mem
  | succ k ih =>
    intro a b e v
    rw [pow_succ', mul_apply, LinearMap.sum_apply]
    refine K.sum_mem fun c _ => ?_
    rcases lt_trichotomy (β.blk a) (β.blk c) with l | l | l
    · exact hN _ _ l _
    · exact hS _ _ l _ (ih _ _ (l ▸ e) _)
    · rw [h.pow, if_neg (by rintro rfl; exact e.false), sub_zero]
      exact K.add_mem (ih _ _ (l.trans e) _) (ih _ _ e _)
def shiftedDiagonalBlock (A : Matrix (Fin n) (Fin n) (Module.End ℂ V)) (i : Fin β.r) : Matrix (Fin (m i)) (Fin (m i)) (Module.End ℂ V) :=
  A.submatrix (fun a => (o i a).1) (fun a => (o i a).1) + ((univ.filter (β.blk · < i)).card : ℂ) • 1
theorem ind_tr (h : Rel A) (hN : ∀ a b, β.blk a < β.blk b → ∀ v, A a b v ∈ K)
    (hS : ∀ a b, β.blk a = β.blk b → ∀ v ∈ K, A a b v ∈ K) {v : V} (S : Fin β.r → ℂ⟦X⟧)
    (S0 : ∀ i, constantCoeff (S i) = 1)
    (hv : ∀ i j, K.mkQ ((shiftedDiagonalBlock o A i ^ j).trace v) = -coeff (j + 1) (S i) • K.mkQ v) (k : ℕ) :
    K.mkQ ((A ^ k).trace v) = -coeff (k + 1) (∏ i, S i) • K.mkQ v := by
  have z {x} (e : x ∈ K) : K.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero K).2 e
  have key (t : ℕ) (ht : t ≤ β.r) : ∀ k, ∑ c with (β.blk c).val < t, K.mkQ ((A ^ k) c c v) =
      -coeff (k + 1) (∏ i with i.val < t, S i) • K.mkQ v := by
    induction t with
    | zero => simp [coeff_one]
    | succ t ih =>
      replace ih := ih (by omega)
      let i : Fin β.r := ⟨t, ht⟩
      set P := ∏ i : Fin β.r with i.val < t, S i with hP
      have P0 : coeff 0 P = 1 := by simp [hP, map_prod, S0]
      have Y (k : ℕ) : ∀ a b, K.mkQ ((A ^ k) (o i a).1 (o i b).1 v) =
          K.mkQ ((∑ p ∈ antidiagonal k, coeff p.1 P • shiftedDiagonalBlock o A i ^ p.2) a b v) := by
        induction k with
        | zero => intro a b; simp [P0, one_apply, Subtype.val_inj]
        | succ k jh =>
          intro a b
          have e : ∑ p ∈ antidiagonal (k + 1), coeff p.1 P • shiftedDiagonalBlock o A i ^ p.2 =
              coeff (k + 1) P • 1 + shiftedDiagonalBlock o A i * ∑ p ∈ antidiagonal k, coeff p.1 P • shiftedDiagonalBlock o A i ^ p.2 := by
            rw [Nat.sum_antidiagonal_succ', mul_sum]; simp [pow_succ']
          set Z := ∑ p ∈ antidiagonal k, coeff p.1 P • shiftedDiagonalBlock o A i ^ p.2
          rw [e, pow_succ', mul_apply, LinearMap.sum_apply, map_sum,
            ← sum_filter_add_sum_filter_not univ (β.blk · < i), ← sum_filter_add_sum_filter_not (filter (¬ β.blk · < i) _) (β.blk · = i),
            sum_eq_zero (s := filter (¬ β.blk · = i) (filter (¬ β.blk · < i) univ))
              (f := fun c => K.mkQ ((A (o i a).1 c * (A ^ k) c (o i b).1) v)) fun c hc => z (hN _ _ (by
              simp only [mem_filter] at hc; rw [blk_o]; exact lt_of_le_of_ne (not_lt.1 hc.1.2) (Ne.symm hc.2)) _),
            sum_congr rfl (g := fun c => K.mkQ ((A ^ k) (o i a).1 (o i b).1 v) - if a = b then K.mkQ ((A ^ k) c c v) else 0)
              fun c hc => by
                rw [h.pow, LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add, Module.End.mul_apply,
                  z (up h hN hS k _ _ (by rw [blk_o]; exact (mem_filter.1 hc).2) _), zero_add]
                by_cases e : a = b <;> simp [e, Subtype.val_inj]]
          have e2 : ∑ c ∈ filter (β.blk · = i) (filter (¬ β.blk · < i) univ), K.mkQ ((A (o i a).1 c * (A ^ k) c (o i b).1) v) =
              ∑ c, K.mkQ (A (o i a).1 (o i c).1 (Z c b v)) := by
            symm
            refine sum_bij (fun c _ => (o i c).1) (fun c _ => by simp [blk_o]) (fun c _ d _ e => by
              simpa [Subtype.val_inj] using e) (fun c hc => ⟨(o i).symm ⟨c, (mem_filter.1 hc).2⟩, mem_univ _, by simp⟩)
              fun c _ => ?_
            refine (Submodule.Quotient.eq K).2 ?_
            rw [Module.End.mul_apply, ← map_sub]
            exact hS _ _ (by rw [blk_o, blk_o]) _ ((Submodule.Quotient.eq K).1 (jh c b).symm)
          rw [e2, sum_sub_distrib, sum_const, jh, sum_ite_irrel, show filter (β.blk · < i) univ = filter (fun c => (β.blk c).val < t) univ from rfl, ih]
          simp only [shiftedDiagonalBlock, add_mul, Matrix.add_apply, smul_mul_assoc, one_mul, Matrix.smul_apply, submatrix_apply, LinearMap.add_apply,
            LinearMap.smul_apply, LinearMap.sum_apply, map_add, map_smul, map_sum, Module.End.mul_apply]
          simp only [mul_apply, submatrix_apply, LinearMap.sum_apply, map_sum, Module.End.mul_apply, Nat.cast_smul_eq_nsmul,
            show filter (β.blk · < i) univ = filter (fun c => (β.blk c).val < t) univ from rfl]
          by_cases e : a = b
          · subst e; simp; abel
          · simp [e]; abel
      intro k
      have f1 : filter (fun j : Fin β.r => j.val < t + 1) univ = insert i (filter (fun j => j.val < t) univ) := by
        ext j; simp [i, Fin.ext_iff]; omega
      rw [f1, prod_insert (by simp [i]), ← hP, ← sum_filter_add_sum_filter_not _ (fun c => (β.blk c).val < t), filter_filter, filter_filter,
        filter_congr (q := fun c => (β.blk c).val < t) (fun c _ => by omega), ih]
      have e3 : ∑ c with (β.blk c).val < t + 1 ∧ ¬ (β.blk c).val < t, K.mkQ ((A ^ k) c c v) =
          ∑ c, K.mkQ ((A ^ k) (o i c).1 (o i c).1 v) := by
        symm
        refine sum_bij (fun c _ => (o i c).1) (fun c _ => by simp [blk_o, i]) (fun c _ d _ e => by
          simpa [Subtype.val_inj] using e) (fun c hc => ⟨(o i).symm ⟨c, Fin.ext (by
            have := (mem_filter.1 hc).2; simp only [i]; omega)⟩, mem_univ _, by simp⟩) fun c _ => rfl
      rw [e3, sum_congr rfl fun c _ => Y k c c, ← map_sum, ← LinearMap.sum_apply]
      change _ + K.mkQ ((∑ p ∈ antidiagonal k, coeff p.1 P • shiftedDiagonalBlock o A i ^ p.2).trace v) = _
      rw [trace_sum]
      simp only [trace_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hv, smul_smul]
      rw [mul_comm (S i), coeff_mul, Nat.sum_antidiagonal_succ', ← sum_smul, ← add_smul]
      simp [S0, add_comm]
  simpa [trace, LinearMap.sum_apply] using key β.r le_rfl k
end AutomorphicRepresentationsGL.ArchimedeanBaseChange
end
end
section
open Matrix PowerSeries Finset
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.ArchimedeanBaseChange
open BadulescuRenardClassification Loc
open SymplecticTransfer (rt)
section alg
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {n : ℕ}
theorem map_trace_pow_of_intertwining {A : Matrix (Fin n) (Fin n) (Module.End ℂ V)} {B : Matrix (Fin n) (Fin n) (Module.End ℂ V')}
    (L : V →ₗ[ℂ] V') (h : ∀ a b v, L (A a b v) = B a b (L v)) (k : ℕ) (v) :
    L ((A ^ k).trace v) = (B ^ k).trace (L v) := by
  have this (a b v) : L ((A ^ k) a b v) = (B ^ k) a b (L v) := by
    induction k generalizing a b with
    | zero => by_cases e : a = b <;> simp [one_apply, e]
    | succ k ih => simp [pow_succ', mul_apply, LinearMap.sum_apply, h, ih]
  simp [trace, LinearMap.sum_apply, this]
theorem tr_conj (A : Matrix (Fin n) (Fin n) (Module.End ℂ V)) (P Q : Matrix (Fin n) (Fin n) ℂ) (h : Q * P = 1) (k : ℕ) :
    (((algebraMap ℂ _).mapMatrix P * A * (algebraMap ℂ _).mapMatrix Q) ^ k).trace = (A ^ k).trace := by
  let u : (Matrix (Fin n) (Fin n) (Module.End ℂ V))ˣ := ⟨(algebraMap ℂ _).mapMatrix P, (algebraMap ℂ _).mapMatrix Q,
    by rw [← map_mul, mul_eq_one_comm.1 h, map_one], by rw [← map_mul, h, map_one]⟩
  have := Units.conj_pow u A k
  erw [this]
  have c (N : Matrix (Fin n) (Fin n) (Module.End ℂ V)) : (N * (algebraMap ℂ _).mapMatrix Q).trace =
      ((algebraMap ℂ _).mapMatrix Q * N).trace := by
    simp only [trace, Matrix.diag, mul_apply, RingHom.mapMatrix_apply, map_apply]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (Algebra.commutes _ _).symm
  erw [c, ← mul_assoc, u.inv_mul, one_mul]
theorem rel_of (F : Fin n → Fin n → Module.End ℂ V) (h : ∀ a b x y, F a b * F x y =
    (if b = x then F a y else 0) - (if y = a then F x b else 0) + F x y * F a b) (c : ℂ) : Rel (of F + c • 1) := fun a b => by
  have : diagonal (fun _ => (of F + c • 1 : Matrix _ _ (Module.End ℂ V)) a b) - single b a 1 = (diagonal (fun _ => F a b) - single b a 1) +
      (if a = b then c else 0) • 1 := by
    ext1 x y; by_cases e : x = y <;> by_cases e' : a = b <;> simp [e, e', diagonal_apply, one_apply] <;> abel
  rw [this]
  refine ((Commute.add_right ?_ ((Commute.one_right _).smul_right c)).add_left
    (((Commute.one_left _).smul_left _)))
  rw [commute_iff_eq, Matrix.sub_mul, Matrix.mul_sub]
  ext1 x y
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, of_apply]
  have e1 : (single b a 1 * of F : Matrix _ _ _) x y = if b = x then F a y else 0 := by
    by_cases e : b = x
    · subst e; simp
    · rw [single_mul_apply_of_ne _ _ _ _ _ (Ne.symm e), if_neg e]
  have e2 : (of F * single b a 1 : Matrix _ _ _) x y = if y = a then F x b else 0 := by
    by_cases e : y = a
    · subst e; simp
    · rw [mul_single_apply_of_ne _ _ _ _ _ e, if_neg e]
  rw [h, e1, e2]; abel
end alg
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {f : GL (Fin n) 𝕜 → ℂ}
theorem lieDerivative_lieDerivative_bracket (h : SmoothG f) (X Y : Matrix (Fin n) (Fin n) 𝕜) : lD Y (lD X f) = lD (Y * X - X * Y) f + lD X (lD Y f) := by
  obtain ⟨F, h, e⟩ := h
  have h' := ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_invertibleMatrixSet).1 h).2
  have two : ∀ (X Y : Matrix (Fin n) (Fin n) 𝕜) g, lD Y (lD X f) g = fderiv ℝ (fderiv ℝ F) (ent g) (fun a b => (g.val * Y) a b)
      (fun a b => (g.val * X) a b) + fderiv ℝ F (ent g) (fun a b => (g.val * (Y * X)) a b) := fun X Y g => by
    have d1 := ((h'.contDiffAt (isOpen_invertibleMatrixSet.mem_nhds (ent_mem g))).differentiableAt (by simp)).hasFDerivAt
    have d0 := ent_deriv g Y
    have d2 : HasDerivAt (fun t => fun a b => ((g * matrixExpGL Y t).val * X) a b) (fun a b => (g.val * (Y * X)) a b) 0 :=
      hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => by
        rw [← Matrix.mul_assoc]
        simp only [mul_apply (M := _) (N := X)]
        exact HasDerivAt.fun_sum fun c _ => (hasDerivAt_pi.1 (hasDerivAt_pi.1 d0 a) c).mul_const _
    have := (d1.comp_hasDerivAt_of_eq 0 d0 (by simp [expG_zero])).clm_apply d2
    simp only [Function.comp, expG_zero, mul_one] at this
    exact lD_eq_of_hasDerivAt (this.congr_of_eventuallyEq (.of_forall fun t => lD_eq_of_hasDerivAt (hasDerivAt_mul_expG_fderiv h e X _)))
  funext g
  have s := ((h.contDiffAt (isOpen_invertibleMatrixSet.mem_nhds (ent_mem g))).isSymmSndFDerivAt (by simp)).eq
    (fun a b => (g.val * Y) a b) (fun a b => (g.val * X) a b)
  rw [Pi.add_apply, two, two, s, lD_eq_of_hasDerivAt (hasDerivAt_mul_expG_fderiv h e _ g), Matrix.mul_sub]
  have := (fderiv ℝ F (ent g)).map_sub (fun a b => (g.val * (Y * X)) a b) (fun a b => (g.val * (X * Y)) a b)
  exact eq_add_of_sub_eq ((this.trans (by ring)).symm)
structure ComplexifiedSimpleFactor (𝕜 : Type) [RCLike 𝕜] where
  α : ℂ
  γ : ℂ
  τ : 𝕜 →+* ℂ
  h1 : ∀ c : 𝕜, α * (RCLike.re c : ℝ) + γ * (RCLike.re (c * RCLike.I) : ℝ) = τ c * α
  h2 : ∀ c : 𝕜, α * (RCLike.im c : ℝ) + γ * (RCLike.im (c * RCLike.I) : ℝ) = τ c * γ
  h3 : α + γ * τ RCLike.I = 1
  h4 : α * Module.finrank ℝ 𝕜 = 1
def Cl (V : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) : Prop := ∀ f ∈ V, SmoothG f ∧ ∀ X, lD X f ∈ V
theorem isLieStable_smooth : Cl (SmS 𝕜 (Fin n)) := fun _ h => ⟨h, smoothG_lieDerivative h⟩
theorem isLieStable_of_isLieKModule {V : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} (h : IsGK V) : Cl V := fun f hf => ⟨(h f hf).1, (h f hf).2.2.2⟩
variable (τ : ComplexifiedSimpleFactor 𝕜) {V V' : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} (hV : Cl V)
def op (X : Matrix (Fin n) (Fin n) 𝕜) : Module.End ℂ V :=
  (lL X ∘ₗ Submodule.inclusion (fun f hf => (hV f hf).1)).codRestrict V fun f => (hV f.1 f.2).2 X
theorem op_val (X) (v : V) : (op hV X v).1 = lD X v.1 := rfl
theorem op_add (X Y) : op hV (X + Y) = op hV X + op hV Y :=
  LinearMap.ext fun v => Subtype.ext ((lX (hV _ v.2).1).map_add X Y)
theorem op_smul (c : 𝕜) (X) : op hV (c • X) = ((RCLike.re c : ℝ) : ℂ) • op hV X +
    ((RCLike.im c : ℝ) : ℂ) • op hV ((RCLike.I : 𝕜) • X) := LinearMap.ext fun v => Subtype.ext (by
  have : c • X = RCLike.re c • X + RCLike.im c • (RCLike.I : 𝕜) • X := by
    conv_lhs => rw [← RCLike.re_add_im c]
    rw [add_smul, mul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have e := (lX (hV _ v.2).1).map_add (RCLike.re c • X) (RCLike.im c • (RCLike.I : 𝕜) • X)
  rw [map_smul, map_smul, ← this] at e
  exact e)
theorem op_mul_eq_bracket_add (X Y) : op hV X * op hV Y = op hV (X * Y - Y * X) + op hV Y * op hV X :=
  LinearMap.ext fun v => Subtype.ext (lieDerivative_lieDerivative_bracket (hV _ v.2).1 Y X)
def D : Matrix (Fin n) (Fin n) 𝕜 →ₛₗ[τ.τ] Module.End ℂ V where
  toFun X := τ.α • op hV X + τ.γ • op hV ((RCLike.I : 𝕜) • X)
  map_add' X Y := by simp only [smul_add, op_add]; abel
  map_smul' c X := by
    rw [smul_smul, mul_comm, op_smul, op_smul hV (c * _)]
    simp only [smul_add, smul_smul, ← τ.h1, ← τ.h2, add_smul]; abel
theorem D_ap (X) : D τ hV X = τ.α • op hV X + τ.γ • op hV ((RCLike.I : 𝕜) • X) := rfl
theorem D_mul_eq_bracket_add (X Y) : D τ hV X * D τ hV Y = D τ hV (X * Y - Y * X) + D τ hV Y * D τ hV X := by
  have a (X Y) : op hV X * D τ hV Y = D τ hV (X * Y - Y * X) + D τ hV Y * op hV X := by
    simp only [D_ap, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, op_mul_eq_bracket_add hV X, smul_add, smul_sub]; abel
  rw [D_ap τ hV X, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, a, a, smul_mul_assoc, mul_smul_comm (RCLike.I : 𝕜),
    ← smul_sub, map_smulₛₗ, mul_smul_comm, mul_smul_comm]
  conv_rhs => rw [← one_smul ℂ (D τ hV (X * Y - Y * X)), ← τ.h3]
  simp only [smul_add, add_smul, mul_smul]; abel
def ShiftedGeneratorMatrix (c : ℂ) : Matrix (Fin n) (Fin n) (Module.End ℂ V) := of (fun a b => D τ hV (single a b 1)) + c • 1
theorem Em_ap (c a b) : ShiftedGeneratorMatrix τ hV c a b = D τ hV (single a b 1) + if a = b then c • 1 else 0 := by
  simp [ShiftedGeneratorMatrix, one_apply]
theorem Em_rel (c) : Rel (ShiftedGeneratorMatrix τ hV c) := rel_of _ (fun a b x y => by
  rw [D_mul_eq_bracket_add, map_sub]
  congr 2
  · by_cases e : b = x
    · subst e; simp
    · rw [single_mul_single_of_ne _ _ _ _ e, if_neg e, map_zero]
  · by_cases e : y = a
    · subst e; simp
    · rw [single_mul_single_of_ne _ _ _ _ e, if_neg e, map_zero]) c
theorem Em_map {m : ℕ} {W : Submodule ℂ (GL (Fin m) 𝕜 → ℂ)} (hW : Cl W) (L : V →ₗ[ℂ] W) (j : Fin m → Fin n)
    (hj : Function.Injective j) (h : ∀ a b z v, L (op hV (single (j a) (j b) z) v) = op hW (single a b z) (L v)) (c a b v) :
    L (ShiftedGeneratorMatrix τ hV c (j a) (j b) v) = ShiftedGeneratorMatrix τ hW c a b (L v) := by
  by_cases e : a = b <;> simp [Em_ap, D_ap, h, e, hj.eq_iff, smul_single]
def rightTranslateSmooth (g : GL (Fin n) 𝕜) : SmS 𝕜 (Fin n) →ₗ[ℂ] SmS 𝕜 (Fin n) := (rtL g).restrict fun _ h => smoothG_rightTranslate h g
theorem rightTranslate_trace_shiftedGenerator_pow (g : GL (Fin n) 𝕜) (c k v) : rightTranslateSmooth g ((ShiftedGeneratorMatrix τ isLieStable_smooth c ^ k).trace v) = (ShiftedGeneratorMatrix τ isLieStable_smooth c ^ k).trace (rightTranslateSmooth g v) := by
  rw [← tr_conj (ShiftedGeneratorMatrix τ isLieStable_smooth c) (τ.τ.mapMatrix g.val)ᵀ (τ.τ.mapMatrix (g⁻¹).val)ᵀ (by
    rw [← transpose_mul, ← map_mul, Units.mul_inv, map_one, transpose_one]) k (V := SmS 𝕜 (Fin n))]
  nth_rw 1 [tr_conj _ _ _ (by rw [← transpose_mul, ← map_mul, Units.mul_inv, map_one, transpose_one])]
  refine map_trace_pow_of_intertwining _ (fun a b v => ?_) k v
  have e (X v) : rightTranslateSmooth g (D τ isLieStable_smooth X v) = D τ isLieStable_smooth (g.val * X * (g⁻¹).val) (rightTranslateSmooth g v) := by
    have this (X v) : rightTranslateSmooth g (op isLieStable_smooth X v) = op isLieStable_smooth (g.val * X * (g⁻¹).val) (rightTranslateSmooth g v) := Subtype.ext (rt_lD_eq_lD_conj X g)
    simp [D_ap, this]
  have e2 : g.val * single a b 1 * (g⁻¹).val = ∑ x, ∑ y, (g.val x a * (g⁻¹).val b y) • single x y 1 := by
    conv_lhs => rw [matrix_eq_sum_single (g.val * single a b 1 * (g⁻¹).val)]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [smul_single, smul_eq_mul, mul_one, mul_apply, sum_eq_single b (fun z _ e => by
      rw [mul_single_apply_of_ne _ _ _ _ _ e, zero_mul]) (by simp)]; simp
  rw [ShiftedGeneratorMatrix, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, ← map_mul, ← transpose_mul, ← map_mul, Units.inv_mul,
    map_one, transpose_one, map_one]
  simp only [Matrix.add_apply, LinearMap.add_apply, map_add, of_apply, e, e2, map_sum, map_smulₛₗ]
  congr 1
  · rw [sum_comm]
    simp [mul_apply, Algebra.algebraMap_eq_smul_one, sum_mul, smul_smul, mul_comm, LinearMap.sum_apply, smul_sum]
  · by_cases e : a = b <;> simp [e, one_apply]
def EigenvalueProductSeries (U : Multiset ℂ) : ℂ⟦X⟧ := (U.map fun μ => 1 - X * PowerSeries.mk (μ ^ ·)).prod
def Inf (M : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) (U : Multiset ℂ) : Prop := ∀ v : SmS 𝕜 (Fin n), v.1 ∈ M → ∀ c k,
  (ShiftedGeneratorMatrix τ isLieStable_smooth c ^ k).trace v = -coeff (k + 1) (EigenvalueProductSeries (U.map (· + (c + ((n : ℂ) - 1) / 2)))) • v
variable {τ} {T : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] (GL (Fin n) 𝕜 → ℂ)}
theorem tr_map (hT : ∀ f ∈ V, SmoothG (T f) ∧ ∀ X, T (lD X f) = lD X (T f)) (c k) (v : V) :
    T ((ShiftedGeneratorMatrix τ hV c ^ k).trace v).1 = ((ShiftedGeneratorMatrix τ isLieStable_smooth c ^ k).trace ⟨T v, (hT _ v.2).1⟩).1 :=
  congrArg Subtype.val (map_trace_pow_of_intertwining ((T ∘ₗ V.subtype).codRestrict (SmS 𝕜 (Fin n)) fun v => (hT _ v.2).1)
    (Em_map τ hV isLieStable_smooth _ id Function.injective_id (fun _ _ _ v => Subtype.ext ((hT _ v.2).2 _)) c) k v)
theorem tr_id (c k) (v : V) : ((ShiftedGeneratorMatrix τ hV c ^ k).trace v).1 = ((ShiftedGeneratorMatrix τ isLieStable_smooth c ^ k).trace ⟨v, (hV _ v.2).1⟩).1 :=
  tr_map hV (T := LinearMap.id) (fun f hf => ⟨(hV f hf).1, fun _ => rfl⟩) c k v
theorem Inf.mono {U} (h : Inf τ V' U) (e : V ≤ V') : Inf τ V U := fun v hv => h v (e hv)
theorem Inf.maps {U} (h : Inf τ V U) (g : IsGK V) (i : IsIrreducibleAdmissibleLieKModule V') (m : Maps (MonoidHom.id _) V V') : Inf τ V' U := by
  obtain ⟨T, t, f, hf, f0⟩ := m
  have s : V.map T = V' := (i.2.2.1 _ (Submodule.map_le_iff_le_comap.2 fun x hx => (t x hx).1) (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(i.1 _ (t x hx).1).1, (i.1 _ (t x hx).1).2.1, fun k hk => ⟨_, (g x hx).2.2.1 k hk, (t x hx).2.1 k hk⟩,
      fun X => ⟨_, (g x hx).2.2.2 X, lieCompactModuleMap_lieDerivative t hx X⟩⟩)).resolve_left fun e => f0 (e.le ⟨f, hf, rfl⟩)
  rintro ⟨v, sv⟩ hv c k
  obtain ⟨x, hx, rfl⟩ := s.ge hv
  refine Subtype.ext ?_
  rw [← tr_map (isLieStable_of_isLieKModule g) (fun f hf => ⟨(i.1 _ (t f hf).1).1, lieCompactModuleMap_lieDerivative t hf⟩) c k ⟨x, hx⟩, tr_id, h _ hx]
  exact map_smul T _ _
theorem Inf.inj {U} (h : Inf τ V' U) (g : IsGK V) (s : ∀ f ∈ V', SmoothG f) (t : IsGKModuleMap (MonoidHom.id _) V V' T)
    (i : Set.InjOn T V) : Inf τ V U := by
  rintro ⟨v, sv⟩ hv c k
  refine Subtype.ext ?_
  rw [← tr_id (isLieStable_of_isLieKModule g) c k ⟨v, hv⟩]
  refine i (Subtype.prop _) (V.smul_mem _ hv) ?_
  rw [tr_map (isLieStable_of_isLieKModule g) (fun f hf => ⟨s _ (t f hf).1, lieCompactModuleMap_lieDerivative t hf⟩), h _ (t v hv).1]
  exact (map_smul T _ _).symm
end AutomorphicRepresentationsGL.ArchimedeanBaseChange
end
end
section
open Matrix MeasureTheory Complex
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.BadulescuRenardClassification
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL.Loc
theorem cauchy1 {A B : ℂ} (h : ‖A‖ < ‖B‖) {p : ℕ} {m : ℤ} (hm : m ≤ p) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ((A * exp (θ * I) + B * exp (-(θ * I))) ^ (p + 1))⁻¹ * exp (-(m * θ * I)) = 0 := by
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hm)
  have ne (w : ℂ) (hw : ‖w‖ ≤ 1) : A * w ^ 2 + B ≠ 0 := fun e => by
    have : ‖B‖ = ‖A‖ * ‖w‖ ^ 2 := by rw [← neg_eq_of_add_eq_zero_right e]; simp
    nlinarith [norm_nonneg A, pow_le_one₀ (norm_nonneg w) hw (n := 2)]
  have d : DifferentiableOn ℂ (fun w : ℂ => -I * w ^ j * ((A * w ^ 2 + B) ^ (p + 1))⁻¹) (Metric.closedBall 0 1) :=
    DifferentiableOn.mul (by fun_prop) (DifferentiableOn.inv (by fun_prop) fun w hw => pow_ne_zero _ (ne w (by simpa using hw)))
  rw [← closure_ball _ one_ne_zero] at d
  rw [← d.diffContOnCl.circleIntegral_eq_zero zero_le_one, circleIntegral]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have e : exp (-(m * θ * I)) = exp (θ * I) ^ j / exp (θ * I) ^ p := by
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_sub]; congr 1
    have : (j : ℂ) = p - m := by exact_mod_cast hj.symm
    rw [this]; ring
  have n1 := ne (exp (θ * I)) (norm_exp_ofReal_mul_I θ).le
  have n2 := exp_ne_zero (θ * I)
  simp only [deriv_circleMap, circleMap, ofReal_one, zero_add, one_mul, smul_eq_mul, e, exp_neg]
  rw [show A * exp (θ * I) + B * (exp (θ * I))⁻¹ = (A * exp (θ * I) ^ 2 + B) / exp (θ * I) by field_simp, div_pow]
  field_simp
  rw [I_sq]; ring
theorem cauchy2 {A B : ℂ} (h : ‖A‖ ≠ ‖B‖) {p : ℕ} {m : ℤ} (hm : |m| ≤ p) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ((A * exp (θ * I) + B * exp (-(θ * I))) ^ (p + 1))⁻¹ * exp (-(m * θ * I)) = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact cauchy1 h (le_of_abs_le hm)
  have q (f : ℝ → ℂ) : ∫ θ in (0 : ℝ)..2 * Real.pi, f θ = ∫ θ in (0 : ℝ)..2 * Real.pi, f (2 * Real.pi - θ) := by
    rw [intervalIntegral.integral_comp_sub_left]; simp
  rw [← cauchy1 h (neg_le.2 (neg_le_of_abs_le hm)), q]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have e (k : ℤ) : exp (k * ((2 * Real.pi - θ : ℝ) : ℂ) * I) = exp (-(k * θ * I)) := by
    rw [← mul_one (exp (-_)), ← exp_int_mul_two_pi_mul_I k, ← exp_add]; congr 1; push_cast; ring
  have e1 := e 1; have e2 := e (-1); have e3 := e (-m)
  simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul, neg_neg] at e1 e2 e3 ⊢
  rw [e1, e2, e3, add_comm]
def bottomRowComplex (g : GL (Fin 2) ℝ) : ℂ := g.val 1 1 + g.val 1 0 * I
theorem zz_ne_zero₃ (g : GL (Fin 2) ℝ) : bottomRowComplex g ≠ 0 := fun e => g.det_ne_zero (by
  have := Complex.ext_iff.1 e
  simp [bottomRowComplex] at this
  simp [det_fin_two, this])
def fm (ε : ℕ) (α : ℂ) (m : ℤ) (u : ℂ) (g : GL (Fin 2) ℝ) : ℂ := charCompDet (realCharHom ε α) g * complexCharHom m u (bottomRowComplex g)
theorem rt_fm_of_mem_KU (ε α m u) {k} (hk : k ∈ UnitaryMaximalCompact ℝ (Fin 2)) :
    rt k (fm ε α m u) = fm ε α m u k • fm ε α m u ∨ rt k (fm ε α m u) = fm ε α m u k • fm ε α (-m) u := by
  have h := mem_unitaryMaximalCompact.1 hk
  have h1 := congrFun₂ h 0 0; have h2 := congrFun₂ h 1 1; have h3 := congrFun₂ h 0 1
  simp [mul_apply] at h1 h2 h3
  have : (k.val 0 0 * k.val 1 1 - k.val 0 1 * k.val 1 0) ^ 2 = 1 := by
    linear_combination (k.val 0 1 * k.val 0 1 + k.val 1 1 * k.val 1 1) * h1 + h2 -
      (k.val 0 0 * k.val 0 1 + k.val 1 0 * k.val 1 1) * h3
  rcases sq_eq_one_iff.1 this with d | d
  · have a : k.val 0 0 = k.val 1 1 := by nlinarith [sq_nonneg (k.val 0 0 - k.val 1 1), sq_nonneg (k.val 0 1 + k.val 1 0)]
    have b : k.val 0 1 = -k.val 1 0 := by nlinarith [sq_nonneg (k.val 0 0 - k.val 1 1), sq_nonneg (k.val 0 1 + k.val 1 0)]
    refine .inl (funext fun g => ?_)
    have : bottomRowComplex (g * k) = bottomRowComplex g * bottomRowComplex k := by
      simp [bottomRowComplex, mul_apply, a, b]; linear_combination (-(g.val 1 0 * k.val 1 0 : ℂ)) * I_sq
    simp only [rt, fm, this, map_mul, Pi.smul_apply, smul_eq_mul]; ring
  · have a : k.val 0 0 = -k.val 1 1 := by nlinarith [sq_nonneg (k.val 0 0 + k.val 1 1), sq_nonneg (k.val 0 1 - k.val 1 0)]
    have b : k.val 0 1 = k.val 1 0 := by nlinarith [sq_nonneg (k.val 0 0 + k.val 1 1), sq_nonneg (k.val 0 1 - k.val 1 0)]
    refine .inr (funext fun g => ?_)
    have : bottomRowComplex (g * k) = starRingEnd ℂ (bottomRowComplex g) * bottomRowComplex k := by
      simp [bottomRowComplex, mul_apply, a, b]; linear_combination ((g.val 1 0 * k.val 1 0 : ℂ)) * I_sq
    have c : complexCharHom m u (starRingEnd ℂ (bottomRowComplex g)) = complexCharHom (-m) u (bottomRowComplex g) := chC_conj _ _ (zz_ne_zero₃ g)
    simp only [rt, fm, this, map_mul, Pi.smul_apply, smul_eq_mul, c]; ring
variable {ε₁ ε₂ p : ℕ} {α₁ α₂ : ℂ}
theorem fm_mem_prin (hα : α₁ - α₂ = p) {m : ℕ} (hm : (ε₁ + m) % 2 = ε₂ % 2) :
    fm ε₁ (α₁ + 1 / 2) m (-(p + 1) / 2) ∈ principalSeriesKFinite ![chR ε₁ α₁, chR ε₂ α₂] := by
  have := FiniteDimensional.span_of_finite ℂ (Set.toFinite
    {fm ε₁ (α₁ + 1 / 2) m (-(p + 1) / 2), fm ε₁ (α₁ + 1 / 2) (-m) (-(p + 1) / 2)})
  have o := Complex.ofRealCLM.contDiff (n := ∞)
  refine ⟨smoothG_mul (smoothG_cdet (contDiffOn_realCharHom _ _)) ⟨fun x => complexCharHom m _ (x 1 1 + x 1 0 * I), (contDiffOn_complexCharHom _ _).comp
    (ContDiff.contDiffOn ((o.comp (by fun_prop)).add ((o.comp (by fun_prop)).mul contDiff_const))) fun x hx => zz_ne_zero₃ (GeneralLinearGroup.mkOfDetNeZero _ hx), fun _ => rfl⟩,
    finiteUnder_of_rightTranslate_mem (Submodule.span ℂ {fm ε₁ (α₁ + 1 / 2) m (-(p + 1) / 2), fm ε₁ (α₁ + 1 / 2) (-m) (-(p + 1) / 2)})
      fun k hk => ?_, fun b g hb => ?_⟩
  · rcases rt_fm_of_mem_KU ε₁ (α₁ + 1 / 2) m (-(p + 1) / 2) hk with e | e <;> rw [e] <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have z : bottomRowComplex (b * g) = b.val 1 1 * bottomRowComplex g := by
    simp [bottomRowComplex, mul_apply, show b.val 1 0 = 0 from hb (by decide)]; ring
  have c (x : ℝ) (s : ℂ) : ((‖x‖ : ℝ) : ℂ) ^ s = chR 0 s x := by simp [chR]
  have n0 := tri_ne hb 0; have n1 := tri_ne hb 1
  have e : complexCharHom m (-(p + 1) / 2) (b.val 1 1) = chR m (-(p + 1)) (b.val 1 1) := (realChar_eq_complexChar _ _ _).symm
  simp only [fm, z, map_mul, cdet_apply_eq_det _ b, tri_det hb, Fin.prod_univ_two, e, c, realCharHom_apply, cons_val_zero,
    cons_val_one, chR_mul _ _ _ _ n0, chR_mul _ _ _ _ n1]
  rw [realChar_congr_mod_two (e := ε₁ + 0) (e' := ε₁) (u' := α₁ + 1 / 2) rfl (by simp [rhoB]; norm_num) n0,
    realChar_congr_mod_two (e := ε₂ + 0) (e' := ε₁ + m) (u' := α₁ + 1 / 2 + -(p + 1)) hm.symm
      (by simp [rhoB]; linear_combination -hα) n1, ← chR_mul _ _ _ _ n1]
  ring
theorem zz_mul_of_isRot {θ r} (h : IsRot 0 1 θ r) (g : GL (Fin 2) ℝ) :
    bottomRowComplex (r * g) = Real.cos θ * bottomRowComplex g - Real.sin θ * (g.val 0 1 + g.val 0 0 * I) ∧ (r * g).val.det = g.val.det := by
  refine ⟨?_, by rw [Units.val_mul, det_mul, rot_val (by decide) h, rot_det (by decide), one_mul]⟩
  simp [bottomRowComplex, mul_apply, h 1 0, h 1 1]; ring
theorem four_fm_succ (ε α) : Four 0 1 p (fm ε α (p + 1 : ℕ) (-(p + 1) / 2)) := fun r hr m g hm => by
  let w₂ := starRingEnd ℂ (bottomRowComplex g); let w₁ : ℂ := g.val 0 1 - g.val 0 0 * I
  rw [← mul_zero (realCharHom ε α g.val.det), ← cauchy2 (A := (w₂ + I * w₁) / 2) (B := (w₂ - I * w₁) / 2) (fun e => ?_) hm,
    ← intervalIntegral.integral_const_mul]
  · refine intervalIntegral.integral_congr fun θ _ => ?_
    have n := zz_ne_zero₃ (r θ * g)
    have : complexCharHom (p + 1 : ℕ) (-(p + 1) / 2) (bottomRowComplex (r θ * g)) = (starRingEnd ℂ (bottomRowComplex (r θ * g)) ^ (p + 1))⁻¹ := by
      change chC _ _ _ = _
      unfold chC
      have n' : ((‖bottomRowComplex (r θ * g)‖ : ℝ) : ℂ) ≠ 0 := by simpa using n
      rw [show 2 * (-((p : ℂ) + 1) / 2) = -((p + 1 : ℕ) : ℂ) by push_cast; ring, cpow_neg, cpow_natCast, zpow_natCast,
        ← inv_pow, ← mul_pow, ← inv_pow]
      congr 1
      refine eq_inv_of_mul_eq_one_left ?_
      field_simp
      rw [mul_conj, normSq_eq_norm_sq]; simp
    simp only [fm, cdet_apply_eq_det, (zz_mul_of_isRot (hr θ) g).2, this, mul_assoc]
    congr 4
    rw [(zz_mul_of_isRot (hr θ) g).1, ← neg_mul, exp_mul_I, exp_mul_I]
    simp [w₁, w₂, ← ofReal_cos, ← ofReal_sin]
    linear_combination (-(Real.sin θ : ℂ) * w₁) * I_sq
  · have : normSq _ = normSq _ := (normSq_eq_norm_sq _).trans ((congrArg (· ^ 2) e).trans (normSq_eq_norm_sq _).symm)
    simp only [normSq_div, normSq_apply (_ + _), normSq_apply (_ - _)] at this
    simp [w₁, w₂, bottomRowComplex] at this
    exact g.det_ne_zero (by rw [det_fin_two]; linarith)
theorem not_four_fm_of_le (ε α u) {m : ℕ} (h : m ≤ p) : ¬ Four 0 1 p (fm ε α m u) := fun e => by
  have := e CM.rot CM.isRot (-m) 1 (by simpa using h)
  rw [intervalIntegral.integral_congr (g := fun _ => 1) fun θ _ => ?_] at this
  · simp at this
  have z : bottomRowComplex (CM.rot θ * 1) = exp (-(θ * I)) := by
    rw [(zz_mul_of_isRot (CM.isRot θ) 1).1, ← neg_mul, exp_mul_I]; simp [bottomRowComplex]; ring
  have n : ‖exp (-(θ * I))‖ = 1 := by simpa using norm_exp_ofReal_mul_I (-θ)
  simp only [fm, cdet_apply_eq_det, (zz_mul_of_isRot (CM.isRot θ) 1).2, z]
  change _ * chC _ _ _ * _ = _
  unfold chC
  simp [n, ← exp_nat_mul, ← exp_add, mul_assoc]
end AutomorphicRepresentationsGL.BadulescuRenardClassification
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.BadulescuRenardClassification
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL.Loc
open SymmetricPowerDeduction (RI)
variable {n : ℕ}
theorem four_int {a b : Fin n} {f} (h : SmoothG f) {r : ℝ → GL (Fin n) ℝ} (hr : ∀ θ, IsRot a b θ (r θ)) (m : ℤ) (g) :
    IntervalIntegrable (fun θ : ℝ => f (r θ * g) * Complex.exp (-(m * θ * Complex.I))) MeasureTheory.volume 0
      (2 * Real.pi) :=
  ((smoothG_continuous_comp (smoothG_rightTranslate h g) fun i j => by simp only [hr _ i j]; split_ifs <;> fun_prop).mul (by fun_prop)).intervalIntegrable _ _
def FourierConditionSubmodule (n k : ℕ) : Submodule ℂ (GL (Fin n) ℝ → ℂ) where
  carrier := {f | SmoothG f ∧ ∀ a b, a < b → Four a b k f}
  zero_mem' := ⟨smoothG_const 0, fun _ _ _ _ _ _ _ _ => by simp⟩
  add_mem' := fun h h' => ⟨smoothG_add₂ h.1 h'.1, fun a b e r hr m g hm => by
    simp only [Pi.add_apply, add_mul]
    rw [intervalIntegral.integral_add (four_int h.1 hr m g) (four_int h'.1 hr m g), h.2 a b e r hr m g hm,
      h'.2 a b e r hr m g hm, add_zero]⟩
  smul_mem' := fun c _ h => ⟨smoothG_smul c h.1, fun a b e r hr m g hm => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc c, intervalIntegral.integral_const_mul, h.2 a b e r hr m g hm,
      mul_zero]⟩
theorem lft_FS (k : ℕ) : IsLeftDefinedSpace (FourierConditionSubmodule n k) := fun _ h => ⟨fun x => ⟨smoothG_rightTranslate h.1 x, fun a b e r hr m g hm => by
    simpa only [rt, mul_assoc] using h.2 a b e r hr m _ hm⟩,
  fun s => ⟨smoothG_mul (smoothG_nuCpow s) h.1, fun a b e r hr m g hm => by
    have this (θ : ℝ) : nuCpow s (r θ) = 1 := by simp [nuCpow, nu, rot_val e.ne (hr _), rot_det e.ne]
    simp only [Pi.mul_apply, map_mul, this, one_mul, mul_assoc (nuCpow s g), intervalIntegral.integral_const_mul,
      h.2 a b e r hr m g hm, mul_zero]⟩⟩
def chE : RI × ℝ → ℕ → ℕ → ℝ → ℂ
  | (.inl c, x), _, _ => chR c.1.toNat (x + c.2 * Complex.I)
  | (.inr c, x), ε, a => if a = 0 then chR ((c.1 : ℕ) + 1 + ε) (x + c.2 * Complex.I + ((c.1 : ℕ) : ℂ) / 2)
      else chR ε (x + c.2 * Complex.I - ((c.1 : ℕ) : ℂ) / 2)
def kE : RI → ℕ := Sum.elim 0 (·.1)
def PrincipalSeriesFourierSubmodule (c : RI × ℝ) (ε m : ℕ) := PrincipalSeriesSubmodule₂ (fun a : Fin m => chE c ε a) ⊓ FourierConditionSubmodule m (kE c.1)
def RealParameterModule (c : RI × ℝ) (ε : ℕ) : Md ℝ := ⟨c.1.dim, PrincipalSeriesFourierSubmodule c ε _⟩
theorem ER_inl_eq_chM_chR (c x ε) : RealParameterModule (.inl c, x) ε = chM (chR c.1.toNat (x + c.2 * Complex.I)) := by
  rw [chM, span_principalSeriesKFinite]
  exact congrArg (Sigma.mk 1) (inf_eq_left.2 fun f h => ⟨h.1, fun a b e => absurd (Subsingleton.elim (α := Fin 1) a b) e.ne⟩)
theorem chE_inr_eq_PR_chR (c x ε) : PrincipalSeriesSubmodule₂ (fun a : Fin 2 => chE (.inr c, x) ε a) = PrincipalSeriesSubmodule₂ ![chR ((c.1 : ℕ) + 1 + ε)
    (x + c.2 * Complex.I + ((c.1 : ℕ) : ℂ) / 2), chR ε (x + c.2 * Complex.I - ((c.1 : ℕ) : ℂ) / 2)] := by
  congr 1; funext a; fin_cases a <;> rfl
theorem eta_eq_principalSeries_inf_fourierCondition {ε₁ ε₂ p : ℕ} {α₁ α₂ : ℂ} (hp : 0 < p) (hα : α₁ - α₂ = p) (he : ε₁ % 2 = (ε₂ + p + 1) % 2)
    (h : IsIrreducibleAdmissibleLieKModule (eta ε₁ α₁ ε₂ α₂).2) : eta ε₁ α₁ ε₂ α₂ = ⟨2, PrincipalSeriesSubmodule₂ ![chR ε₁ α₁, chR ε₂ α₂] ⊓ FourierConditionSubmodule 2 p⟩ := by
  have gk : IsGK (PrincipalSeriesSubmodule₂ ![chR ε₁ α₁, chR ε₂ α₂] ⊓ FourierConditionSubmodule 2 p) := fun f h => ⟨h.1.1, h.1.2.1,
    fun k hk => ⟨rightTranslate_mem_principalSeriesKFinite h.1 hk, (lft_FS p f h.2).1 k⟩,
    fun X => ⟨lie_lD_mem_prin h.1 X, smoothG_lieDerivative h.1.1 X, fun a b e => four_lie h.1.1 (h.2.2 a b e) X⟩⟩
  refine congrArg (Sigma.mk 2) ((h.2.2.1 _ (le_sSup ⟨?_, gk⟩) gk).resolve_left fun e => ?_).symm
  · rw [span_principalSeriesKFinite]
    exact lt_of_le_of_ne inf_le_left fun e => not_four_fm_of_le _ _ _ (Nat.sub_le p 1)
      ((e.ge (fm_mem_prin hα (m := p - 1) (by omega))).2.2 0 1 (by decide))
  · have f := fm_mem_prin hα (m := p + 1) (ε₁ := ε₁) (ε₂ := ε₂) (by omega)
    have := congrFun (e.le ⟨f, f.1, fun a b h => by
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by revert a b; decide
      exact four_fm_succ _ _⟩) 1
    have z : bottomRowComplex 1 = 1 := by simp [bottomRowComplex]
    change charCompDet _ 1 * complexCharHom _ _ (bottomRowComplex 1) = 0 at this
    rw [z, map_one, map_one] at this
    simp at this
theorem realChar_unitExp (e u t) : chR e u (ue ℝ t).val = Complex.exp (t * u) := CM.realChar_exp e u t
theorem lieDerivative_one_realChar (e u) : ∀ f ∈ Submodule.span ℂ (principalSeriesKFinite fun _ : Fin 1 => chR e u), lD (diagonal fun _ => 1) f = u • f :=
  fun f hf => lD_diagonal_eq_smul_of_mem_prin (χ := fun _ => chR e u) 1 (ue ℝ) unitExp_val (fun t => by simp [realChar_unitExp]) (by rwa [span_principalSeriesKFinite] at hf)
theorem lieDerivative_one_rank_two (c x ε) : ∀ f ∈ PrincipalSeriesFourierSubmodule (.inr c, x) ε 2, lD (diagonal fun _ => 1) f = (2 * (x + c.2 * Complex.I)) • f :=
  fun f hf => lD_diagonal_eq_smul_of_mem_prin 1 (ue ℝ) unitExp_val (fun t => by
    simp only [Fin.prod_univ_two, cons_val_zero, cons_val_one, realChar_unitExp, ← Complex.exp_add]; congr 1; ring)
    (chE_inr_eq_PR_chR c x ε ▸ hf.1 :)
theorem casimir_eigenvalue_gl_two (c x ε) : ∀ f ∈ PrincipalSeriesFourierSubmodule (.inr c, x) ε 2, CM.CasimirGL2 f = ((((c.1 : ℕ) : ℂ) / 2) ^ 2 - 1 / 4) • f := fun f hf => by
  rw [CM.cas_eq_smul_of_mem_prin (e := ![(c.1 : ℕ) + 1 + ε, ε]) (u := ![x + c.2 * Complex.I + ((c.1 : ℕ) : ℂ) / 2,
    x + c.2 * Complex.I - ((c.1 : ℕ) : ℂ) / 2]) (mem_prin_congr (fun a => by fin_cases a <;> exact fun _ _ => rfl) hf.1)]
  simp
theorem discreteSeries_list_real (h : RealDiscreteSeriesClassification) : IndexedModuleFamily RealParameterModule (·.2) (fun c => kE c.1 + 1) := by
  have ei (c : ℕ+ × ℝ) (x : ℝ) (ε) := h.1 ((c.1 : ℕ) + 1 + ε) (x + c.2 * Complex.I + ((c.1 : ℕ) : ℂ) / 2) ε
    (x + c.2 * Complex.I - ((c.1 : ℕ) : ℂ) / 2) c.1 c.1.pos (by ring) (by omega)
  have mem (c ε) : ∃ e, InD (RealParameterModule c ε) e := by
    rcases c with ⟨c | c, x⟩
    · rw [ER_inl_eq_chM_chR]
      exact ⟨x, (funext (realCharHom_apply _ _) :) ▸ inD_chM_of_norm_eq (realCharHom _ _) (contDiffOn_realCharHom _ _) fun z => by
        have := abs_pos.2 z.ne_zero
        rw [realCharHom_apply, chR, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos this]
        rcases z.ne_zero.lt_or_gt with e | e <;> simp [e]⟩
    · obtain ⟨e, he⟩ := ei c x ε
      rw [eta_eq_principalSeries_inf_fourierCondition c.1.pos (by ring) (by omega) he.2.1, ← chE_inr_eq_PR_chR] at he
      exact ⟨e, he⟩
  refine ⟨mem, ?_, fun y e hy => ?_, ?_⟩
  · rintro ⟨c | c, x⟩ ε e h
    · rw [ER_inl_eq_chM_chR] at h; simpa [eq_comm] using InD.e_eq h (lieDerivative_one_realChar _ _)
    · simpa [eq_comm] using InD.e_eq (n := 2) h (lieDerivative_one_rank_two _ _ _)
  · rcases h.2 y e hy with ⟨ε, α, q⟩ | ⟨α₁, α₂, p, hp, hα, q⟩
    · exact ⟨(.inl (ε, α.im), α.re), by rwa [ER_inl_eq_chM_chR, Complex.re_add_im]⟩
    obtain ⟨e', he⟩ := h.1 0 α₁ (p + 1) α₂ p hp hα (by omega)
    rw [eta_eq_principalSeries_inf_fourierCondition hp hα (by omega) he.2.1] at q
    refine ⟨(.inr (⟨p, hp⟩, ((α₁ + α₂) / 2).im), ((α₁ + α₂) / 2).re), ?_⟩
    convert q using 1
    refine congrArg (Sigma.mk 2) (congrArg (· ⊓ FourierConditionSubmodule 2 p) ((chE_inr_eq_PR_chR _ _ _).trans ?_))
    have a : ∀ (i : Fin 2) (x : ℝ), x ≠ 0 → ![chR (p + 1 + (p + 1)) ((α₁ + α₂) / 2 + p / 2),
        chR (p + 1) ((α₁ + α₂) / 2 - p / 2)] i x = ![chR 0 α₁, chR (p + 1) α₂] i x := fun i x hx => by
      fin_cases i
      · exact realChar_congr_mod_two (by omega) (by linear_combination -hα / 2) hx
      · exact realChar_congr_mod_two rfl (by linear_combination hα / 2) hx
    rw [Complex.re_add_im]
    exact Submodule.ext fun f => ⟨mem_prin_congr a, mem_prin_congr fun i x hx => (a i x hx).symm⟩
  · rintro ⟨c | c, x⟩ ε ⟨c' | c', x'⟩ ε' q
    · rw [ER_inl_eq_chM_chR, ER_inl_eq_chM_chR] at q
      have q := eqv_iff.1 q
      have a := Complex.ext_iff.1 (maps_eig q _ (fun T t f hf => lieCompactModuleMap_lieDerivative t hf _) (lieDerivative_one_realChar _ _) (lieDerivative_one_realChar _ _))
      have s (e u) : ∀ f ∈ Submodule.span ℂ (principalSeriesKFinite fun _ : Fin 1 => chR e u),
          rt (GeneralLinearGroup.scalar _ (-1)) f = ((-1 : ℂ) ^ e) • f := fun f hf => funext fun g => by
        rw [rt, span_scalar (fun _ h => h) hf]; simp [chR]
      have b := maps_eig q _ (fun T t f hf => (t f hf).2.1 _ (mem_unitaryMaximalCompact.2 (by simp [GeneralLinearGroup.scalar]))) (s _ _) (s _ _)
      obtain ⟨c, t⟩ := c; obtain ⟨c', t'⟩ := c'
      simp at a
      cases c <;> cases c' <;> simp [a] at b ⊢ <;> norm_num at b
    · exact absurd q.dim (by decide : (1 : ℕ) ≠ 2)
    · exact absurd q.dim (by decide : (2 : ℕ) ≠ 1)
    · have q := (eqv_iff (n := 2)).1 q
      obtain ⟨e, -, ⟨gk, -⟩, -⟩ := mem (.inr c, x) ε
      have a := Complex.ext_iff.1 (maps_eig q _ (fun T t f hf => lieCompactModuleMap_lieDerivative t hf _) (lieDerivative_one_rank_two _ _ _) (lieDerivative_one_rank_two _ _ _))
      have b := maps_eig q _ (fun T t f hf => by
        have this (X Y : CM.M2) : T (CM.LieDerivativeGL X (CM.LieDerivativeGL Y f)) = CM.LieDerivativeGL X (CM.LieDerivativeGL Y (T f)) :=
          (lieCompactModuleMap_lieDerivative t ((gk f hf).2.2.2 Y) X).trans (congrArg _ (lieCompactModuleMap_lieDerivative t hf Y))
        simp only [CM.CasimirGL2, map_add, map_smul, this]) (casimir_eigenvalue_gl_two _ _ _) (casimir_eigenvalue_gl_two _ _ _)
      have b' : ((c.1 : ℕ) : ℂ) ^ 2 = ((c'.1 : ℕ) : ℂ) ^ 2 := by linear_combination 4 * b
      have b'' : (c.1 : ℕ) = c'.1 := Nat.pow_left_injective two_ne_zero
        (Nat.cast_injective (R := ℂ) (by simpa only [Nat.cast_pow] using b'))
      simp at a
      rw [a.1, Prod.ext (PNat.eq b'') a.2]
end AutomorphicRepresentationsGL.BadulescuRenardClassification
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.BadulescuRenardClassification
open AutomorphicRepresentationsGL.Loc
open SymmetricPowerDeduction (RI)
variable {n : ℕ} {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i)
theorem o_inj {i} {a b : Fin (m i)} : (o i a).1 = (o i b).1 ↔ a = b := Subtype.val_inj.trans (o i).apply_eq_iff_eq
theorem o_ne {i j} (h : j ≠ i) (a : Fin (m i)) (b : Fin (m j)) : (o j b).1 ≠ (o i a).1 := fun e =>
  h (by rw [← blk_o o j b, e, blk_o])
theorem rot_lev {i} {a b : Fin (m i)} {θ r} (h : IsRot a b θ r) :
    IsRot (o i a).1 (o i b).1 θ (lev o (Pi.mulSingle i r)) := fun x y => by
  obtain ⟨j, c, rfl⟩ := ex_o o x
  obtain ⟨j', d, rfl⟩ := ex_o o y
  by_cases e : j = j'
  · subst e
    rw [lev_same]
    by_cases e : j = i
    · subst e; simp only [Pi.mulSingle_eq_same, o_inj, h c d]
    · simp [Pi.mulSingle_eq_of_ne e, o_ne o e, o_inj, one_apply]
  · rw [lev_ne o _ (by rwa [blk_o, blk_o]), if_neg, if_neg, if_neg (o_ne o e _ _)]
    all_goals
      rintro ⟨p, q⟩
      exact e (by rw [← blk_o o j c, ← blk_o o j' d, p, q, blk_o, blk_o])
theorem ex_rot {a b : Fin n} (h : a ≠ b) (θ) : ∃ r, IsRot a b θ r :=
  ⟨GeneralLinearGroup.mkOfDetNeZero (rot a b θ) (by rw [rot_det h]; exact one_ne_zero), fun i j => by
    change rot a b θ i j = _
    simp only [rot, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, one_apply, single_apply, smul_eq_mul]
    grind⟩
theorem ind_R (φ : Fin β.r → RI × ℝ) (ε) (hm : ∀ i, m i = (φ i).1.dim) :
    ind β (fun i => ⟨m i, PrincipalSeriesFourierSubmodule (φ i) (ε i) (m i)⟩) o = realStandardModule β φ ε := by
  have c (i) (a : Fin (m i)) : realInducingCharacter β φ ε (o i a).1 = chE (φ i) (ε i) a := by
    have := hm i
    have q : (∃ b, (o i a).1 < b ∧ β.blk b = i) ↔ a.val + 1 < m i := ⟨fun ⟨b, p, q⟩ => by
      have : a < (o i).symm ⟨b, q⟩ := (o i).lt_symm_apply.2 p
      omega, fun h => ⟨_, (o i).strictMono (show a < ⟨_, h⟩ from Nat.lt_succ_self _), blk_o o _ _⟩⟩
    simp only [realInducingCharacter, blk_o, q]
    rcases e : φ i with ⟨c | c, x⟩
    · rfl
    · rw [e] at this
      exact if_congr (by change _ = 2 at this; omega) rfl rfl
  have := stage' o (χ := realInducingCharacter β φ ε) (C := fun i => FourierConditionSubmodule (m i) (kE (φ i).1)) (P := fun i => PrincipalSeriesFourierSubmodule (φ i) (ε i) (m i)) (fun a => by
    obtain ⟨i, a, rfl⟩ := ex_o o a
    rw [c]; rcases φ i with ⟨c | c, x⟩ <;> simp only [chE] <;> try split_ifs
    all_goals simp [chR]) (fun _ => lft_FS _) fun i => by simp only [c, PrincipalSeriesFourierSubmodule]
  rw [realStandardModule_eq_span]
  refine this.trans (congrArg _ (Set.ext fun f => and_congr_right fun hf => ⟨fun h a b k ab q R hR s g hs => ?_,
    fun h i g => ⟨smoothG_blockSlice o hf.1 i g, fun a b ab r hr s x hs => ?_⟩⟩))
  · obtain ⟨i, a, rfl⟩ := ex_o o a
    obtain ⟨j, b, rfl⟩ := ex_o o b
    obtain ⟨q, c, x, e, rfl⟩ := q
    obtain rfl : i = j := by rwa [blk_o, blk_o] at q
    rw [blk_o] at e
    have ab' : a < b := (o i).lt_iff_lt.1 ab
    choose r hr using ex_rot ab'.ne
    have := (h i g).2 a b ab' r hr s 1 (by rwa [e])
    simpa only [sl, mul_one, ← fun θ => Units.ext ((rot_val ab.ne (hR θ)).trans
      (rot_val ab.ne (rot_lev o (hr θ))).symm)] using this
  · have := h _ _ (kE (φ i).1) ((o i).strictMono ab) ⟨by rw [blk_o, blk_o], by
      rw [blk_o]
      have := hm i
      rcases e : φ i with ⟨c | c, x⟩
      · rw [e] at this; change _ = 1 at this; omega
      · exact ⟨c, x, rfl, rfl⟩⟩ _ (fun θ => rot_lev o (hr θ)) s (lev o (Pi.mulSingle i x) * g) hs
    simpa only [sl, Pi.mulSingle_mul, map_mul, mul_assoc] using this
theorem parR_eq (M : Submodule ℂ (GL (Fin n) ℝ → ℂ)) : HasRealParameter (MonoidHom.id _) M = Par RealParameterModule (·.2) M := by
  ext φ
  constructor
  · rintro ⟨β, a, ε, h, an, rfl, q⟩
    exact ⟨β, a, ε, fun i => monoEquivOfFin _ (h i), an, rfl, (ind_R _ a ε fun _ => rfl).symm ▸ q⟩
  · rintro ⟨β, a, ε, o, an, rfl, q⟩
    exact ⟨β, a, ε, fun i => (Fintype.card_congr (o i).toEquiv).symm.trans (Fintype.card_fin _), an, rfl,
      ind_R o a ε (fun _ => rfl) ▸ q⟩
end AutomorphicRepresentationsGL.BadulescuRenardClassification
namespace AutomorphicRepresentationsGL
open BadulescuRenardClassification
theorem langlands_of (hR : ArchimedeanLanglandsClassification₃ ℝ) (hC : ArchimedeanLanglandsClassification₃ ℂ) (h1 : ComplexDiscreteSeriesClassification) (h2 : RealDiscreteSeriesClassification) : Langlands := fun n => by
  simp only [parR_eq, complexParameter_id_eq]
  exact ⟨(discreteSeries_list_real h2).class hR, (discreteSeries_list_complex h1).class hC⟩
theorem langlands (h : ArchimedeanGLClassification) : Langlands := langlands_of h.1 h.2.1 h.2.2.1 h.2.2.2
end AutomorphicRepresentationsGL
end
end
