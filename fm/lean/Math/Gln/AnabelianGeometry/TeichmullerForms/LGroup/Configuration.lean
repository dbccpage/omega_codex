import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Tower

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

open Tower

variable {g n N : ℕ}

namespace Configuration
variable (h : n ≤ N)

def innerBraid : SurfaceGroup g N →* BraidGroup g h := MulAut.conj.codRestrict _ (conj_mem h)

@[simp] theorem coe_innerBraid (x : SurfaceGroup g N) : (innerBraid h x).1 = MulAut.conj x := rfl

@[simp] theorem fibre_η (x : SurfaceGroup g N) : fibre h (η x) = η (innerBraid h x) := hat_η ..

def action : ConfigurationGroup g h →ₜ* Aut (ProSurface g N) :=
  Completion.lift (hatAut.comp (BraidGroup g h).subtype)

@[simp] theorem action_η (f : BraidGroup g h) : action h (η f) = hatAut f.1 := Completion.lift_η ..

@[simp] theorem action_fibre : ∀ x : ProSurface g N, action h (fibre h x) = inn x := Completion.ext (by simp)

theorem fibre_action (x : ProSurface g N) : ∀ γ, fibre h (action h γ x) = γ * fibre h x * γ⁻¹ := by
  refine Completion.ext fun f => ?_
  revert x
  refine Completion.ext fun x => ?_
  have : innerBraid h (f.1 x) = f * innerBraid h x * f⁻¹ := by ext; simp
  simp [this]

theorem mem_braids {p} : p ∈ braids g h ↔ ∃ γ, action h γ = p := by
  rw [← Set.mem_range, action, range_lift, ← MonoidHom.coe_range, MonoidHom.range_comp, Subgroup.range_subtype]
  rfl

theorem mem_inertia_of_conj (hyp : 2 < 2 * g + (N + 1)) {d : ProSurface g (N + 1)}
    (hd : d * η (c (.last N)) * d⁻¹ = η (c (.last N))) : d ∈ inertia g (.last N) := by
  have mem : η (c (.last N)) ∈ inertia g (.last N) := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  refine (inertia_malnormal hyp (fun h => ?_) mem (hd.symm ▸ mem)).2
  have := power_c_injective hyp (.last N) (a₁ := η (.ofAdd 1)) (a₂ := 1) (by simpa using h)
  have := congrArg (power (Multiplicative.ofAdd (1 : ZMod 2))) this
  simp at this

def Forgets (f : MulAut (SurfaceGroup g (N + 1))) (f₀ : MulAut (SurfaceGroup g N)) : Prop :=
  ∃ d, f (c (.last N)) = d * c (.last N) * d⁻¹ ∧
    ∀ x, fillLast (f x) = fillLast d * f₀ (fillLast x) * (fillLast d)⁻¹

theorem Forgets.unique (hyp : 2 < 2 * g + (N + 1)) {f} {f₀ f₁ : MulAut (SurfaceGroup g N)}
    (h₀ : Forgets f f₀) (h₁ : Forgets f f₁) : f₀ = f₁ := by
  obtain ⟨d, hd, h₀⟩ := h₀
  obtain ⟨d', hd', h₁⟩ := h₁
  obtain ⟨t, rfl⟩ := mul_left_surjective d d'
  obtain ⟨k, rfl⟩ := mem_zpowers_of_mem_inertia hyp (x := t) <| mem_inertia_of_conj hyp <| by
    simpa [mul_assoc] using congrArg (fun x => η (d⁻¹ * x * d)) (hd'.symm.trans hd)
  exact MulEquiv.ext ((fill_surjective (N.le_add_right 1)).forall.2 fun x => by simpa [h₀] using h₁ x)

theorem exists_forget (hyp : 2 < 2 * g + n) :
    ∃ ν : BraidGroup g (h.trans (N.le_add_right 1)) →* BraidGroup g h,
      (∀ f, Forgets f.1 (ν f).1) ∧ Surjective ν ∧ ν.ker = (innerBraid _).range := by
  have H (f : BraidGroup g (h.trans (N.le_add_right 1))) : ∃ f₀ : BraidGroup g h, Forgets f.1 f₀.1 := by
    obtain ⟨d, hd⟩ := isConj_iff.1 (f.2.1 (.last N))
    obtain ⟨f₀, h₀, H⟩ := exists_fill_braid h f.2
    exact ⟨innerBraid h (fillLast d)⁻¹ * ⟨f₀, h₀⟩, d, hd.symm, by simp [H, mul_assoc]⟩
  choose ν hν using H
  have eq {f} {f₀ : BraidGroup g h} (H : Forgets (Subtype.val f) f₀.1) : ν f = f₀ :=
    Subtype.ext ((hν f).unique (by omega) H)
  refine ⟨.mk' ν fun f f' => eq ?_, hν, fun f₀ => ?_, le_antisymm (fun f (hf : ν f = 1) => ?_) ?_⟩
  · obtain ⟨d, hd, H⟩ := hν f
    obtain ⟨d', hd', H'⟩ := hν f'
    exact ⟨f.1 d' * d, by simp [hd, hd', mul_assoc], by simp [H, H', mul_assoc]⟩
  · obtain ⟨f, hf, hc, H⟩ := exists_lift_braid f₀.2
    exact ⟨⟨f, hf⟩, eq ⟨1, by simpa using hc, by simpa using H⟩⟩
  · obtain ⟨d, hd, H⟩ := hν f
    obtain ⟨k, hk⟩ := eq_conj_of_fill_eq (by omega) ((innerBraid _ d)⁻¹ * f).2.1 (by simp [hd, mul_assoc])
      (by simp [H, hf, mul_assoc])
    exact ⟨d * c (.last N) ^ k, (map_mul ..).trans (eq_inv_mul_iff_mul_eq.1 (Subtype.ext hk.symm))⟩
  · rintro _ ⟨d, rfl⟩
    exact eq ⟨d, rfl, by simp⟩

theorem mulExact_hat {G H L : Type} [Group G] [Group H] [Group L] {u : G →* H} {v : H →* L}
    (hv : Surjective v) (h : v.ker = u.range) : MulExact (hat u) (hat v) := fun x => by
  rw [hat_eq_one_iff hv, hat, range_lift, ← MonoidHom.coe_range, MonoidHom.range_comp, h]
  rfl

theorem action_injective (hyp : 2 < 2 * g + n) : Injective (action (g := g) h) := by
  have key {N} (h : n ≤ N) (H : ∀ γ, action (g := g) h γ = 1 → ∃ x, fibre h x = γ) :
      Injective (action (g := g) h) := (injective_iff_map_eq_one _).2 fun γ hγ => by
    obtain ⟨x, rfl⟩ := H γ hγ
    rw [innerAut_injective (by omega) (a₁ := x) (a₂ := 1) (by simpa using hγ), map_one]
  induction N, h using Nat.le_induction with
  | base =>
    exact key _ fun γ _ => hat_surjective (f := innerBraid le_rfl)
      (fun f => (braidGroup_self f.2).imp fun _ => Subtype.ext) γ
  | succ N h ih =>
    obtain ⟨ν, hν, onto, ker⟩ := exists_forget h hyp
    refine key _ fun γ hγ => (mulExact_hat onto ker γ).1 (ih ?_)
    obtain ⟨d, hd, H⟩ : ∃ d, action _ γ (η (c (.last N))) = d * η (c (.last N)) * d⁻¹ ∧ ∀ x,
        hat fillLast (action _ γ (η x)) =
          hat fillLast d * action h (hat ν γ) (η (fillLast x)) * (hat fillLast d)⁻¹ := by
      refine denseRange_η.induction_on γ (isClosed_exists (.and (isClosed_eq (by fun_prop) (by fun_prop))
        (isClosed_forall fun x => isClosed_eq (by fun_prop) (by fun_prop)))) fun f => ?_
      obtain ⟨d, hd, H⟩ := hν f
      exact ⟨η d, by simp [hd], by simp [H]⟩
    obtain ⟨m, rfl⟩ := mem_inertia.1 (mem_inertia_of_conj (d := d) (by omega) (by simpa [hγ] using hd.symm))
    have one : ∀ m, power (1 : ProSurface g N) m = 1 := Completion.ext (by simp)
    exact Aut.ext (Completion.ext ((fill_surjective (N.le_add_right 1)).forall.2 fun x => by
      simpa [hγ, one] using (H x).symm))

end Configuration

theorem fibre_injective (hyp : 2 < 2 * g + n) (h : n ≤ N) : Injective (fibre (g := g) h) :=
  fun x y e => innerAut_injective (by omega) (by simpa using congrArg (Configuration.action h) e)

open HyperbolicCurveLGroup.Configuration

theorem centralizer_fibre (hyp : 2 < 2 * g + n) (h : n ≤ N) :
    Subgroup.centralizer (Set.range (fibre (g := g) h)) = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun γ hγ => action_injective h hyp <| Aut.ext fun x =>
    fibre_injective hyp h (by simp [fibre_action, ← hγ _ ⟨x, rfl⟩])

theorem exists_fibration (hyp : 2 < 2 * g + n) (h : n ≤ N) :
    ∃ p : ConfigurationGroup g (h.trans (N.le_add_right 1)) →ₜ* ConfigurationGroup g h,
      Surjective p ∧ MulExact (fibre _) p :=
  let ⟨ν, _, onto, ker⟩ := exists_forget h hyp
  ⟨hat ν, hat_surjective onto, mulExact_hat onto ker⟩

theorem exists_conj_fibre {h : n ≤ N} {β} (hβ : β ∈ braids g h) :
    ∃ γ : ConfigurationGroup g h, ∀ x, fibre h (β x) = γ * fibre h x * γ⁻¹ :=
  let ⟨γ, hγ⟩ := (mem_braids h).1 hβ
  ⟨γ, fun x => hγ ▸ fibre_action h x γ⟩

theorem extension_iff (hyp : 2 < 2 * g + n) (h : n ≤ N) (β : Aut (ProSurface g N)) :
    (∃ γ : Aut (ConfigurationGroup g h), ∀ x, γ (fibre h x) = fibre h (β x)) ↔
      ∀ p, β * p * β⁻¹ ∈ braids g h ↔ p ∈ braids g h := by
  have inj := action_injective h hyp
  simp only [mem_braids]
  refine ⟨fun ⟨γ, hγ⟩ p => ?_, fun H => ?_⟩
  · have key (q) : action h (γ q) = β * action h q * β⁻¹ := eq_mul_inv_of_mul_eq <| Aut.ext fun x =>
      fibre_injective hyp h (by simp [fibre_action, ← hγ])
    rw [(EquivLike.surjective γ).exists]
    simp [key]
  · choose γ hγ using fun q => (H _).2 ⟨q, rfl⟩
    have cont : Continuous γ := ((map_continuous _).isClosedEmbedding inj).continuous_iff.2 (by
      simp only [comp_def, hγ]; fun_prop)
    have bij : Bijective γ := ⟨fun p q e => inj (by simpa [hγ] using congrArg (action h) e), fun q =>
      ((H (β⁻¹ * action h q * β)).1 ⟨q, by group⟩).imp fun p hp => inj (by rw [hγ, hp]; group)⟩
    exact ⟨.ofBijective ⟨.mk' γ fun p q => inj (by simp [hγ]), cont⟩ bij,
      fun x => inj ((hγ _).trans (by simp [conj_innerAut]))⟩

theorem IsLift.step (hyp : 2 < 2 * g + n) {h : n ≤ N} {α : Aut (ProSurface g n)} {β β'} (hβ : IsLift h α β)
    (H : IsStep β β') : IsLift (h.trans (N.le_add_right 1)) α β' :=
  ⟨(extension_iff hyp _ _).2 (normalises_step hyp H ((extension_iff hyp h _).1 hβ.extension)),
    (H.keepsCusps_iff (by omega)).2 hβ.keepsCusps,
    fun x => by simpa [← H.fill_apply] using hβ.fill_apply (hat fillLast x)⟩

theorem IsLift.exists_below (hyp : 2 < 2 * g + n) (h : n ≤ N) {α : Aut (ProSurface g n)} {β'}
    (hβ : IsLift (h.trans (N.le_add_right 1)) α β') : ∃ β, IsLift h α β ∧ IsStep β β' := by
  obtain ⟨β, H, hn⟩ := exists_step_of_normalises hyp h hβ.keepsCusps ((extension_iff hyp _ _).1 hβ.extension)
  exact ⟨β, ⟨(extension_iff hyp h _).2 hn, (H.keepsCusps_iff (by omega)).1 hβ.keepsCusps,
    (hat_surjective (fill_surjective (N.le_add_right 1))).forall.2 fun x => by
      simpa [← H.fill_apply] using hβ.fill_apply x⟩, H⟩

theorem IsLift.exists_above (hyp : 2 < 2 * g + n) {h : n ≤ N} {α β} (hβ : IsLift h α β)
    (hα : outer α ∈ admissible g n) : ∃ β', IsStep β β' := by
  obtain ⟨α₀, H, e⟩ := hα
  obtain ⟨γ, rfl⟩ := outer_eq_outer.1 e.symm
  obtain ⟨β₁, h₁⟩ := H _ (h.trans (N.le_add_right 1))
  obtain ⟨β₀, h₀, step⟩ := h₁.exists_below hyp h
  obtain ⟨q, -, hq⟩ := exists_step_above h (β * β₀⁻¹) <| mem_braids_of_normalises hyp h
    (fun i => MapsCusp.mul (hβ.keepsCusps i) (.inv (h₀.keepsCusps i)))
    (normalises_mul ((extension_iff hyp h _).1 hβ.extension)
      (normalises_inv ((extension_iff hyp h _).1 h₀.extension))) γ
    (by simp [hβ.fill_apply, semiconj_inv h₀.fill_apply])
  exact ⟨q * β₁, by simpa using hq.mul step⟩

theorem IsLift.exists_tower (hyp : 2 < 2 * g + n) {h : n ≤ N} {α β} (hβ : IsLift h α β)
    (hα : outer α ∈ admissible g n) : ∃ B, IsTower n B ∧ B n = α ∧ B N = β := by
  obtain ⟨B, hB, rfl, -⟩ := HyperbolicCurveLGroup.exists_tower (fun M β => ∃ h : n ≤ M, IsLift h α β) ⟨h, hβ⟩
    fun _ _ _ ⟨_, hβ⟩ => (hβ.exists_above hyp hα).imp fun _ H => ⟨⟨_, hβ.step hyp H⟩, H⟩
  suffices ∃ B', IsTower n B' ∧ B' n = α ∧ ∀ M, N ≤ M → B' M = B M from
    this.imp fun _ H => ⟨H.1, H.2.1, H.2.2 N le_rfl⟩
  induction N, h using Nat.le_induction generalizing B with
  | base => exact ⟨B, hB, Aut.ext (by simpa using hβ.fill_apply), fun _ _ => rfl⟩
  | succ N h ih =>
    obtain ⟨β, h₀, step⟩ := hβ.exists_below hyp h
    obtain ⟨B', h₁, h₂, h₃⟩ := ih _ (isTower_update hB step) (by simpa using h₀)
    exact ⟨B', h₁, h₂, fun M hM => (h₃ M (by omega)).trans (update_of_ne (by omega) ..)⟩

theorem isLift_self (hyp : 2 < 2 * g + n) {α : Aut (ProSurface g n)} (hc : KeepsCusps α) : IsLift le_rfl α α :=
  ⟨(extension_iff hyp _ _).2 (braids_self α), hc, by simp⟩

theorem IsTower.isLift (hyp : 2 < 2 * g + n) {β : ∀ N, Aut (ProSurface g N)} (hβ : IsTower n β)
    (hc : KeepsCusps (β n)) (h : n ≤ N) : IsLift h (β n) (β N) := by
  induction N, h using Nat.le_induction with
  | base => exact isLift_self hyp hc
  | succ N h ih => exact ih.step hyp (hβ N h)

theorem admissible_iff (hyp : 2 < 2 * g + n) (α : Aut (ProSurface g n)) :
    outer α ∈ admissible g n ↔ KeepsCusps α ∧ ∃ β, IsTower n β ∧ β n = α := by
  refine ⟨fun hα => ?_, ?_⟩
  · have hc : KeepsCusps α := by
      obtain ⟨α₀, H, e⟩ := hα
      obtain ⟨γ, rfl⟩ := outer_eq_outer.1 e.symm
      obtain ⟨β, hβ⟩ := H n le_rfl
      exact fun i => (mapsCusp_innerAut γ i).mul (.of_fill le_rfl (hβ.keepsCusps _) hβ.fill_apply)
    exact ⟨hc, ((isLift_self hyp hc).exists_tower hyp hα).imp fun _ H => ⟨H.1, H.2.1⟩⟩
  · rintro ⟨hc, β, hβ, rfl⟩
    exact ⟨_, fun N h => ⟨_, hβ.isLift hyp hc h⟩, rfl⟩

theorem admissible_tripodValue_iff (hyp : 2 < 2 * g + n) (α : Aut (ProSurface g n)) (φ : Aut Tripod) :
    outer α ∈ admissible g n ∧ TripodValue (outer α) (outer φ) ↔ KeepsCusps α ∧ Extends α φ := by
  constructor
  · rintro ⟨hα, α', β, φ', e, e', hβ, H⟩
    obtain ⟨B, hB, h, rfl⟩ := hβ.exists_tower hyp (e ▸ hα)
    exact ⟨((admissible_iff hyp α).1 hα).1, .congr ⟨B, hB, h, H⟩ e.symm e'.symm⟩
  · rintro ⟨hc, B, hB, rfl, H⟩
    exact ⟨(admissible_iff hyp _).2 ⟨hc, B, hB, rfl⟩, _, _, φ, rfl, rfl, hB.isLift hyp hc _, H⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
