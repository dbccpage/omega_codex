import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Covers.AddingACusp
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Tower

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers
open Function SurfaceGroup

variable {g n : ℕ} {α : Aut (ProSurface g n)} {β p p' : Aut (ProSurface g (n + 1))} {γ : ProSurface g n}
  {x : ProSurface g (n + 1)}

theorem conj_power {G : Type} [Group G] (t u : Completion G) (m) :
    power (t * u * t⁻¹) m = t * power u m * t⁻¹ := (map_power (inn t) u m).symm

@[simp] theorem one_power {G : Type} [Group G] : ∀ m, power (1 : Completion G) m = 1 := Completion.ext (by simp)

def InCastSuccCuspInertia (x : ProSurface g (n + 1)) : Prop :=
  x = 1 ∨ ∃ (i : Fin n) (t m : _), x = t * power (η (c i.castSucc)) m * t⁻¹

theorem IsOld.inOldInertia {x : SurfaceGroup g (n + 1)} (hx : IsOld x) : InCastSuccCuspInertia (η x) :=
  hx.imp (by simp +contextual) fun ⟨i, t, k, e⟩ => ⟨i, η t, η (.ofAdd k), by simp [← e]⟩

theorem mem_closure_isOld : x ∈ closure (η '' {x | IsOld x}) ↔ InCastSuccCuspInertia x := by
  refine ⟨fun h => closure_minimal (t := {x | InCastSuccCuspInertia x})
    (Set.forall_mem_image.2 fun _ => IsOld.inOldInertia) (IsClosed.union (isClosed_singleton (x := 1)) ?_) h, ?_⟩
  · change IsClosed {x : ProSurface g (n + 1) | ∃ (i : Fin n) (t m : _), x = t * power (η (c i.castSucc)) m * t⁻¹}
    rw [← Set.iUnion_ofPred]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_exists (isClosed_exists (isClosed_eq (by fun_prop) (by fun_prop)))
  · rintro (rfl | ⟨i, t, m, rfl⟩)
    · exact subset_closure ⟨1, .inl rfl, map_one _⟩
    refine map_mem_closure₂ (f := fun t m => t * power (η (c i.castSucc)) m * t⁻¹) (by fun_prop)
      (denseRange_η t) (denseRange_η m) ?_
    rintro _ ⟨t, rfl⟩ _ ⟨k, rfl⟩
    exact ⟨_, .inr ⟨i, t, k.toAdd, rfl⟩, by simp⟩

def KeepsLast (β : Aut (ProSurface g (n + 1))) : Prop := β (η (c (.last n))) ∈ inertia g (.last n)

structure IsPush (γ : ProSurface g n) (p : Aut (ProSurface g (n + 1))) : Prop where
  mem : p ∈ pushes g n
  last : p (η (c (.last n))) = η (c (.last n))
  fill_apply : ∀ x, hat fillLast (p x) = γ * hat fillLast x * γ⁻¹

theorem isStep_of_mem (hp : p ∈ pushes g n) (h : ∀ x, hat fillLast (p x) = γ * hat fillLast x * γ⁻¹) :
    IsStep (inn γ) p :=
  ⟨h, ⟨1, keepsCusps_of_mem_braids hp⟩, keepsCusps_of_mem_braids hp _,
    fun _ => (mul_mem_cancel_right (inv_mem hp)).trans (mul_mem_cancel_left hp)⟩

theorem isStep_innerAut (t : ProSurface g (n + 1)) : IsStep (inn (hat fillLast t)) (inn t) :=
  isStep_of_mem (innerAut_mem_braids _ t) (by simp)

theorem IsPush.keepsLast (h : IsPush γ p) : KeepsLast p := by
  rw [KeepsLast, h.last]
  exact Cusps.self_mem _

theorem isPush_hatAut {γ f} (hf : f ∈ PureAut g (n + 1)) (hc : f (c (.last n)) = c (.last n))
    (h : ∀ x, fillLast (f x) = γ * fillLast x * γ⁻¹) : IsPush (η γ) (hatAut f) :=
  ⟨subset_closure ⟨f, ⟨hf, γ, h⟩, rfl⟩, by simp [hc], Completion.ext (by simp [h])⟩

theorem isClosed_isPush {X : Type} [TopologicalSpace X] {γ : X → ProSurface g n}
    {p : X → Aut (ProSurface g (n + 1))} (hγ : Continuous γ := by fun_prop) (hp : Continuous p := by fun_prop) :
    IsClosed {z | IsPush (γ z) (p z)} := by
  have : IsClosed (pushes g n : Set (Aut (ProSurface g (n + 1)))) := isClosed_closure
  convert ((this.preimage hp).inter
    (isClosed_eq (hp.eval_const (η (c (.last n)))) (continuous_const (y := η (c (.last n)))))).inter
    (isClosed_iInter fun x => isClosed_eq (g := fun z => γ z * hat fillLast x * (γ z)⁻¹)
      ((map_continuous (hat fillLast)).comp (hp.eval_const x)) (by fun_prop))
  exact Set.ext fun z => ⟨fun h => ⟨⟨h.1, h.2⟩, Set.mem_iInter.2 h.3⟩, fun h => ⟨h.1.1, h.1.2, Set.mem_iInter.1 h.2⟩⟩

theorem exists_isPush (hp : p ∈ pushes g n) : ∃ t γ p', IsPush γ p' ∧ p = inn t * p' := by
  obtain ⟨t, ht⟩ := isConj_iff.1 (exists_conj_of_mem_pushes hp)
  have h := mul_mem (inv_mem (innerAut_mem_braids _ t)) hp
  obtain ⟨γ, hγ⟩ := fill_of_mem_braids h
  exact ⟨t, γ, _, ⟨h, by simp [← ht, mul_assoc], hγ⟩, by simp⟩

variable (hyp : 2 < 2 * g + n)
include hyp

theorem InCastSuccCuspInertia.eq_one (hx : InCastSuccCuspInertia x) (h : hat fillLast x = 1) : x = 1 := by
  obtain rfl | ⟨i, t, m, rfl⟩ := hx
  · rfl
  obtain rfl : m = 1 := power_c_injective hyp i (by simpa using h)
  simp

theorem InCastSuccCuspInertia.map (hx : InCastSuccCuspInertia x) (h : IsStep α β) : InCastSuccCuspInertia (β x) := by
  refine hx.imp (by simp) ?_
  rintro ⟨i, t, m, rfl⟩
  obtain ⟨e, he⟩ := h.permutes
  obtain ⟨j, hj⟩ := (e i.castSucc).exists_castSucc_eq.2
    (((he _).unique (by omega) h.last) ▸ e.injective.ne i.castSucc_ne_last)
  obtain ⟨γ, hγ⟩ := Cusps.mapsCusp_iff_mem.1 (he i.castSucc)
  obtain ⟨k, hk⟩ := mem_inertia.1 ((hγ _).2 (mem_inertia.2 ⟨m, rfl⟩))
  exact ⟨j, β t * γ, k, by simp [hj, hk, mul_assoc]⟩

theorem IsOld.isConj {y : SurfaceGroup g (n + 1)} (hy : IsOld y) {j δ} (h : fillLast y = δ * c j * δ⁻¹) :
    IsConj (c j.castSucc) y := by
  obtain rfl | ⟨i, t, k, rfl⟩ := hy
  · exact (Cusps.c_ne_one hyp j (by simpa using congr(η $h).symm)).elim
  have e : η ((fillLast t)⁻¹ * δ) * η (c j) * (η ((fillLast t)⁻¹ * δ))⁻¹ = η (c i) ^ k := by
    simpa [mul_assoc] using congr(η ((fillLast t)⁻¹ * $h * fillLast t)).symm
  obtain ⟨rfl, hδ⟩ := inertia_malnormal (i := j) (j := i) hyp (Cusps.c_ne_one hyp j) (Cusps.self_mem _)
    (e.symm ▸ zpow_mem (Cusps.self_mem _) k)
  rw [(Cusps.commute_of_mem hδ (Cusps.self_mem _)).mul_inv_cancel] at e
  have : η (Multiplicative.ofAdd (1 : ℤ)) = η (.ofAdd k) := power_c_injective hyp j (by simpa using e)
  exact isConj_iff.2 ⟨t, η_injective (by simpa using congr(power (η (c (g := g) j.castSucc)) $this))⟩

theorem KeepsLast.mapsCusp (h : KeepsLast β) : MapsCusp β (.last n) (.last n) :=
  (mapsCusp_iff (by omega)).2 ⟨1, (mem_inertia.1 h).imp fun _ e => by simp [e]⟩

theorem KeepsLast.mem_iff (h : KeepsLast β) (x) : β x ∈ inertia g (.last n) ↔ x ∈ inertia g (.last n) := by
  obtain ⟨γ, hγ⟩ := Cusps.mapsCusp_iff_mem.1 (h.mapsCusp hyp)
  have := (inertia_malnormal (γ := γ⁻¹) (j := .last n) (by omega)
    (by simpa using Cusps.c_ne_one (g := g) (by omega) (.last n)) h
    (by simpa using (hγ _).2 (Cusps.self_mem _))).2
  rw [← hγ x, mul_mem_cancel_right (inv_mem_iff.1 this), mul_mem_cancel_left this]

theorem KeepsLast.inv (h : KeepsLast β) : KeepsLast β⁻¹ :=
  (h.mem_iff hyp _).1 (by rw [Aut.apply_inv_self]; exact Cusps.self_mem _)

theorem KeepsLast.image_eq (h : KeepsLast β) : β '' inertia g (.last n) = inertia g (.last n) :=
  ((Set.eq_preimage_iff_image_eq (EquivLike.bijective β)).1 (Set.ext fun x => (h.mem_iff hyp x).symm))

theorem exists_keepsLast (h : IsStep α β) : ∃ β', IsStep α β' ∧ KeepsLast β' := by
  obtain ⟨t, m, e⟩ := (mapsCusp_iff (by omega)).1 h.last
  obtain ⟨p, hp, hc, hγ⟩ := exists_mem_pushes (hat fillLast t)
  exact ⟨p * ((inn t)⁻¹ * β), by simpa using (isStep_of_mem hp hγ).mul ((isStep_innerAut t).inv.mul h),
    mem_inertia.2 ⟨m, by simp [e, hc, mul_assoc]⟩⟩

theorem IsPush.unique (h : IsPush γ p) (h' : IsPush γ p') : ∃ m, p' = inn (power (η (c (.last n))) m) * p := by
  have hp : IsPush 1 (p' * p⁻¹) := ⟨mul_mem h'.mem (inv_mem h.mem),
    by simpa [h'.last] using congr(p' (p⁻¹ $h.last)).symm,
    (EquivLike.surjective p).forall.2 (by simp [h.fill_apply, h'.fill_apply])⟩
  obtain ⟨t, ht, e⟩ := eq_innerAut_of_fillLast_eq hyp (fun _ hq => mul_mem (mul_mem hp.mem hq) (inv_mem hp.mem))
    (hp.keepsLast.image_eq hyp) (by simpa using hp.fill_apply)
  exact (mem_inertia.1 ht).imp fun m hm => by simp [hm, ← e]

theorem IsPush.conj (hp : IsPush γ p) (h : IsStep α β) (hβ : KeepsLast β) : IsPush (α γ) (β * p * β⁻¹) := by
  obtain ⟨m, hm⟩ := mem_inertia.1 (hβ.inv hyp)
  refine ⟨(h.normalises p).2 hp.mem, ?_, by simp [h.fill_apply, hp.fill_apply, h.inv.fill_apply]⟩
  rw [Aut.mul_apply, Aut.mul_apply, ← hm, map_power p, hp.last, hm, Aut.apply_inv_self]

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers
