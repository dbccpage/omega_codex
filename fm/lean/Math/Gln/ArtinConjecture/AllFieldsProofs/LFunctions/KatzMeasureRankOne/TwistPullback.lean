import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsLemmas.KatzMeasureTwistPullback
open ArtinSoluble ArtinSoluble.Z Polynomial Filter

variable {p : ℕ} [Fact p.Prime] {G : Subgroup GQ} {S T : Set QPlace} {χ ψ f : GQ → ℂ_[p]}

theorem char_ne (h : IsChar G S χ) {g : GQ} (hg : g ∈ G) : χ g ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := χ g⁻¹) (by rw [← h.mul _ hg _ (inv_mem hg), mul_inv_cancel, h.one])

theorem char_mul (h : IsChar G S χ) (k : IsChar G S ψ) : IsChar G S (χ * ψ) :=
  ⟨h.cont.mul k.cont, by simp [h.one, k.one], fun a x b y => by simp [h.mul a x b y, k.mul a x b y]; ring,
    fun v n i x y => by simp [h.unr v n i x y, k.unr v n i x y]⟩

theorem char_inv (h : IsChar G S χ) : IsChar G S χ⁻¹ :=
  ⟨h.cont.inv₀ fun _ x => char_ne h x, by simp [h.one], fun a x b y => by simp [h.mul a x b y, mul_comm],
    fun v n i x y => by simp [h.unr v n i x y]⟩

theorem fn_mul (h : IsChar G S χ) (hf : IsFn G S f) : IsFn G S (χ * f) := by
  refine ⟨h.cont.mul hf.cont, fun g hg a ha b hb => ?_, fun v hv g hg i hi hI => ?_⟩
  · simp only [Pi.mul_apply, hf.comm g hg a ha b hb]
    rw [h.mul g hg _ (mul_mem ha hb), h.mul g hg _ (mul_mem hb ha), h.mul a ha b hb, h.mul b hb a ha, mul_comm (χ a)]
  · simp only [Pi.mul_apply, hf.unr v hv g hg i hi hI, h.mul g hg i hi, h.unr v hv i hi hI, mul_one]

theorem char_norm (c : IsCompact (G : Set GQ)) (h : IsChar G S χ) {g : GQ} (hg : g ∈ G) : ‖χ g‖ = 1 := by
  obtain ⟨C, hC⟩ := c.exists_bound_of_continuousOn h.cont
  have pw (x : GQ) (hx : x ∈ G) (n : ℕ) : χ (x ^ n) = χ x ^ n := by
    induction n with
    | zero => simp [h.one]
    | succ n ih => rw [pow_succ, h.mul _ (pow_mem hx n) _ hx, ih, pow_succ]
  have le (x : GQ) (hx : x ∈ G) : ‖χ x‖ ≤ 1 := by
    refine not_lt.1 fun lt => ?_
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C lt
    refine absurd (hC _ (pow_mem hx n)) (not_le.2 ?_)
    rw [pw x hx n, norm_pow]; exact hn
  refine le_antisymm (le g hg) ?_
  have e : χ g * χ g⁻¹ = 1 := by rw [← h.mul _ hg _ (inv_mem hg), mul_inv_cancel, h.one]
  have := congrArg norm e
  rw [norm_mul, norm_one] at this
  nlinarith [le g⁻¹ (inv_mem hg), norm_nonneg (χ g)]

theorem form_compact (π : Form) : IsCompact (π.G : Set GQ) :=
  (IntermediateField.fixingSubgroup_isClosed π.K).isCompact

section
variable {π π' π'' : Form} {ι : ℂ →+* ℂ_[p]}

theorem isPadicAvatar_one_of_trivial (h : ArtinAllFieldsProofs.Z.G.IsTriv π) : π.IsPadicAvatar ι 1 :=
  ⟨h.1, ⟨continuousOn_const, rfl, fun _ _ _ _ => by simp, fun _ _ _ _ _ => rfl⟩,
    Filter.Eventually.of_forall fun v φ _ => by simp [Form.H, h.2 v]⟩

theorem alg_inv (hL : LocalCorrespondence.LLC) (hTr : ArtinAllFieldsProofs.C.KatzMeasureRankOne.TrivExists) (hDv : ArtinAllFieldsProofs.C.KatzMeasureRankOne.PadicAvatarDiv) {α : Form}
    (hα : α.IsPadicAvatar ι χ) : ∃ β : Form, β.G = α.G ∧ β.IsPadicAvatar ι χ⁻¹ := by
  obtain ⟨π₀, e, t⟩ := hTr hL α hα.rank
  obtain ⟨β, eb, hb⟩ := hDv hL ι π₀ α 1 χ e (isPadicAvatar_one_of_trivial t) hα
  exact ⟨β, eb.trans e, by rwa [one_div] at hb⟩

theorem alg_mul (hL : LocalCorrespondence.LLC) (hTr : ArtinAllFieldsProofs.C.KatzMeasureRankOne.TrivExists) (hDv : ArtinAllFieldsProofs.C.KatzMeasureRankOne.PadicAvatarDiv) {α β : Form}
    (e : α.G = β.G) (hα : α.IsPadicAvatar ι χ) (hβ : β.IsPadicAvatar ι ψ) : ∃ γ : Form, γ.G = α.G ∧ γ.IsPadicAvatar ι (χ * ψ) := by
  obtain ⟨β', e', hb⟩ := alg_inv hL hTr hDv hβ
  obtain ⟨γ, eg, hg⟩ := hDv hL ι α β' χ ψ⁻¹ (e.trans e'.symm) hα hb
  exact ⟨γ, eg, by rwa [div_inv_eq_mul] at hg⟩

theorem trans (hL : LocalCorrespondence.LLC) (hTr : ArtinAllFieldsProofs.C.KatzMeasureRankOne.TrivExists) (hDv : ArtinAllFieldsProofs.C.KatzMeasureRankOne.PadicAvatarDiv)
    (t : π.IsTwist ι χ π') (t₁ : π'.IsTwist ι ψ π'') : π.IsTwist ι (χ * ψ) π'' := by
  obtain ⟨α, ea, ha⟩ := t.alg
  obtain ⟨β, eb, hb⟩ := t₁.alg
  obtain ⟨γ, eg, hg⟩ := alg_mul hL hTr hDv (ea.trans (t.field.symm.trans eb.symm)) ha hb
  refine ⟨t₁.field.trans t.field, ⟨γ, eg.trans ea, hg⟩, ?_⟩
  filter_upwards [t.frob, t₁.frob] with v a b φ f
  rw [b φ (by rwa [t.field]), a φ f, Polynomial.comp_assoc]
  simp [mul_assoc]

theorem cancel (hL : LocalCorrespondence.LLC) (hTr : ArtinAllFieldsProofs.C.KatzMeasureRankOne.TrivExists) (hDv : ArtinAllFieldsProofs.C.KatzMeasureRankOne.PadicAvatarDiv) {S : Set QPlace}
    (c : IsChar π.G S χ) (t : π.IsTwist ι χ π') (t₁ : π.IsTwist ι ψ π'') : π'.IsTwist ι (χ⁻¹ * ψ) π'' := by
  obtain ⟨α, ea, ha⟩ := t.alg
  obtain ⟨β, eb, hb⟩ := t₁.alg
  obtain ⟨α', ea', ha'⟩ := alg_inv hL hTr hDv ha
  obtain ⟨γ, eg, hg⟩ := alg_mul hL hTr hDv ((ea'.trans ea).trans eb.symm) ha' hb
  refine ⟨t₁.field.trans t.field.symm, ⟨γ, eg.trans ((ea'.trans ea).trans t.field.symm), hg⟩, ?_⟩
  filter_upwards [t.frob, t₁.frob] with v a b φ f
  rw [t.field] at f
  rw [b φ f, a φ f, Polynomial.comp_assoc]
  simp only [Polynomial.mul_comp, C_comp, X_comp, Pi.mul_apply, Pi.inv_apply]
  rw [← mul_assoc, ← map_mul, ← mul_assoc, mul_inv_cancel₀ (char_ne c f.1), one_mul]

end

section
variable {B : Base p} {star : Bool} {π π' : Form} {θ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}

theorem katz_push (hL : LocalCorrespondence.LLC) (hTr : ArtinAllFieldsProofs.C.KatzMeasureRankOne.TrivExists) (hDv : ArtinAllFieldsProofs.C.KatzMeasureRankOne.PadicAvatarDiv)
    (c : IsChar π.G S χ) (t : π.IsTwist B.ι χ π') (k : B.IsKatz star π S T θ) :
    B.IsKatz star π' S T (θ.comp (LinearMap.mulLeft ℂ_[p] χ)) := by
  constructor
  · intro f hf r hr
    rw [t.field] at hf hr
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    exact k.bound _ (fn_mul c hf) r fun g hg => by
      simpa [Pi.mul_apply, char_norm (form_compact π) c hg] using hr g hg
  · intro ψ π'' hψ t₁ cr
    rw [t.field] at hψ
    simpa using k.val _ π'' (char_mul c hψ) (trans hL hTr hDv t t₁) cr

theorem katz_pull (hL : LocalCorrespondence.LLC) (hTr : ArtinAllFieldsProofs.C.KatzMeasureRankOne.TrivExists) (hDv : ArtinAllFieldsProofs.C.KatzMeasureRankOne.PadicAvatarDiv)
    (c : IsChar π.G S χ) (t : π.IsTwist B.ι χ π') (k : B.IsKatz star π' S T θ) :
    B.IsKatz star π S T (θ.comp (LinearMap.mulLeft ℂ_[p] χ⁻¹)) := by
  constructor
  · intro f hf r hr
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    refine k.bound _ (by rw [t.field]; exact fn_mul (char_inv c) hf) r fun g hg => ?_
    rw [t.field] at hg
    simpa [Pi.mul_apply, char_norm (form_compact π) c hg] using hr g hg
  · intro ψ π'' hψ t₁ cr
    simpa using k.val _ π'' (by rw [t.field]; exact char_mul (char_inv c) hψ) (cancel hL hTr hDv c t t₁) cr

end
end ArtinAllFieldsLemmas.KatzMeasureTwistPullback
