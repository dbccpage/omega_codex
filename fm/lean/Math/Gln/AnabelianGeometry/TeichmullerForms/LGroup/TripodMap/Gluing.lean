import Gln.AnabelianGeometry.TeichmullerForms.LGroup.TripodMap.Twists
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Tower

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.TripodMap
open Function SurfaceGroup

variable {g g' n N : ℕ}

theorem coe_inertia (i : Fin n) : (inertia g i : Set _) = Set.range (power (η (c (g := g) i))) :=
  Set.ext fun _ => mem_inertia

theorem c_mem (i : Fin n) : η (c i) ∈ inertia g i := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)

theorem mem_of_conj_mem (hyp : 2 < 2 * g + n) {i : Fin n} {γ} (h : γ * η (c i) * γ⁻¹ ∈ inertia g i) :
    γ ∈ inertia g i := (inertia_malnormal hyp (Cusps.c_ne_one hyp i) (c_mem i) h).2

theorem image_inertia {F : Type} [FunLike F (ProSurface g n) (ProSurface g' N)]
    [MonoidHomClass F (ProSurface g n) (ProSurface g' N)] [ContinuousMapClass F (ProSurface g n) (ProSurface g' N)]
    {f : F} {i j} (h : f (η (c i)) = η (c j)) : f '' inertia g i = inertia g' j := by
  simp [coe_inertia, ← Set.range_comp, comp_def, h]

@[simp] theorem image_one (S) : ⇑(1 : Aut (ProSurface g n)) '' S = S := Set.image_id S

theorem image_mul (α β : Aut (ProSurface g n)) (S) : ⇑(α * β) '' S = α '' (β '' S) := Set.image_comp α β S

theorem exists_innerAut_mul_image_inertia_eq {α : Aut (ProSurface g n)} {i j} (h : MapsCusp α i j) :
    ∃ γ : ProSurface g n, ⇑(inn γ * α) '' inertia g i = inertia g j := by
  obtain ⟨γ, h⟩ := h
  exact ⟨γ⁻¹, by rw [image_mul, h, ← image_mul]; simp⟩

theorem mapsCusp_of_image {α : Aut (ProSurface g n)} {i j} (h : α '' inertia g i = inertia g j) :
    MapsCusp α i j := ⟨1, by simp [h]⟩

theorem image_of_semiconj {f : SurfaceGroup g n →* SurfaceGroup g' N} {α : Aut _} {β : Aut _}
    (h : ∀ z, β (hat f z) = hat f (α z)) {i j} (hf : f (c i) = c j) :
    β '' inertia g' j = hat f '' (α '' inertia g i) := by
  simp only [← image_inertia (f := hat f) (i := i) (j := j) (by simp [hf]), Set.image_image, h]

theorem mapsCusp_of_semiconj {f : SurfaceGroup g n →* SurfaceGroup g' N} {α : Aut _} {β : Aut _}
    (h : ∀ z, β (hat f z) = hat f (α z)) {i j} (hf : f (c i) = c j) (hα : MapsCusp α i i) : MapsCusp β j j := by
  obtain ⟨γ, hγ⟩ := hα
  exact ⟨hat f γ, by rw [image_of_semiconj h hf, hγ, image_of_semiconj (β := inn (hat f γ)) (α := inn γ) (by simp) hf]⟩

theorem exists_restrict {ι : ProSurface g n →ₜ* ProSurface g' N} (hι : Injective ι) (β : Aut _)
    (h : ∀ w, β (ι w) ∈ Set.range ι) (h' : ∀ w, β⁻¹ (ι w) ∈ Set.range ι) :
    ∃ φ : Aut _, ∀ w, β (ι w) = ι (φ w) := by
  choose f hf using h
  refine ⟨.ofBijective ⟨.mk' f fun _ _ => hι (by simp [hf]), ?_⟩ (show Bijective f from ⟨fun u v e => hι ?_,
    fun w => (h' w).imp fun u e => hι (by simp [hf, e])⟩), fun w => (hf w).symm⟩
  · exact (ι.2.isClosedEmbedding hι).continuous_iff.2 ((β.hom.comp ι).2.congr fun w => (hf w).symm)
  · simpa [hf] using congrArg ι e

section
variable {α α' : Aut (ProSurface g n)} {β p p' : Aut (ProSurface g (n + 1))}

theorem isStep_one : IsStep (1 : Aut (ProSurface g n)) 1 :=
  ⟨by simp, ⟨1, fun _ => ⟨1, by simp⟩⟩, ⟨1, by simp⟩, by simp⟩

theorem isStep_push_mul (h : IsStep α β) (hp : p ∈ pushes g n)
    (hα : ∀ z, hat fillLast (p (β z)) = α' (hat fillLast z)) : IsStep α' (p * β) where
  fill_apply := hα
  permutes := h.permutes.imp fun _ he i => MapsCusp.mul (keepsCusps_of_mem_braids hp _) (he i)
  last := .mul (keepsCusps_of_mem_braids hp _) h.last
  normalises q := by
    rw [← h.normalises q, show p * β * q * (p * β)⁻¹ = p * (β * q * β⁻¹) * p⁻¹ by group,
      mul_mem_cancel_right (inv_mem hp), mul_mem_cancel_left hp]

theorem isStep_innerAut_mul (h : IsStep α β) (γ) : IsStep (inn (hat fillLast γ) * α) (inn γ * β) :=
  isStep_push_mul h (innerAut_mem_braids _ _) (by simp [h.fill_apply])

theorem exists_normalised (h : IsStep α β) :
    ∃ β, IsStep α β ∧ β '' inertia g (.last n) = inertia g (.last n) := by
  obtain ⟨γ, hγ⟩ := exists_innerAut_mul_image_inertia_eq h.last
  obtain ⟨p, hp, hc, hf⟩ := exists_mem_pushes (hat fillLast γ)⁻¹
  exact ⟨_, isStep_push_mul (isStep_innerAut_mul h γ) hp fun z => by rw [hf]; simp [h.fill_apply, mul_assoc],
    by rw [image_mul, hγ, image_inertia hc]⟩

theorem exists_mapsCusp (hyp : 2 < 2 * g + n) (h : IsStep α β) (i : Fin n) :
    ∃ j, MapsCusp α i j ∧ MapsCusp β i.castSucc j.castSucc := by
  obtain ⟨e, he⟩ := h.permutes
  obtain ⟨j, hj⟩ | hj := (e i.castSucc).eq_castSucc_or_eq_last
  · have := hj ▸ he i.castSucc
    exact ⟨j, .of_fill _ this h.fill_apply, this⟩
  · exact (i.castSucc_ne_last ((hj ▸ he i.castSucc).inv.unique (by omega) h.last.inv)).elim

theorem conj_push (hyp : 2 < 2 * g + n) (h : IsStep α β) (hβ : β '' inertia g (.last n) = inertia g (.last n))
    (hp : p ∈ pushes g n) (hp' : p' ∈ pushes g n) (hc : p (η (c (.last n))) = η (c (.last n)))
    (hc' : p' (η (c (.last n))) = η (c (.last n))) (hf : ∀ z, hat fillLast (β (p z)) = hat fillLast (p' (β z))) :
    ∃ γ ∈ inertia g (.last n), β * p = inn γ * (p' * β) := by
  have hr : β * p * (p' * β)⁻¹ ∈ pushes g n := by
    simpa [mul_assoc] using mul_mem ((h.normalises p).2 hp) (inv_mem hp')
  simp only [← mul_inv_eq_iff_eq_mul]
  refine eq_innerAut_of_fillLast_eq hyp (fun q hq => mul_mem (mul_mem hr hq) (inv_mem hr)) ?_ (by simp [hf])
  conv_lhs => rw [← image_inertia hc', ← hβ, ← image_mul p', ← image_mul, inv_mul_cancel_right, image_mul,
    image_inertia hc, hβ]

end

variable {α : Aut (ProSurface g (n + 1))} {β : Aut (ProSurface g (n + 2))} {φ : Aut Tripod}

variable (g n) in
def innerTwist (m : Completion (Multiplicative ℤ)) : Aut (ProSurface g (n + 2)) :=
  inn (power (lastCuspsLoop g n) m)⁻¹ * twist g n m

theorem innerTwist_mem (m) : innerTwist g n m ∈ pushes g (n + 1) := mul_mem (innerAut_mem_braids _ _) (twist_mem_pushes m)

@[simp] theorem innerTwist_tripod (m w) : innerTwist g n m (tripod w) = tripod w := by
  simp [innerTwist, twist_tripod, mul_assoc]

theorem innerTwist_y (m) : innerTwist g n m (η (c (.last _))) = η (c (.last _)) := by
  rw [← tripod_y, innerTwist_tripod]

@[simp] theorem fill_innerTwist (m z) : hat fillLast (innerTwist g n m z) =
    (power (η (c (.last n))) m)⁻¹ * hat fillLast z * power (η (c (.last n))) m := by simp [innerTwist]

theorem fill_tripod_x : hat fillLast (tripod (g := g) (η (c 0))) = η (c (.last n)) := by simp; rfl

theorem range_fill_tripod : Set.range (fun w => hat fillLast (tripod (g := g) (n := n) w)) = inertia g (.last n) := by
  have (w : Tripod) : hat fillLast (tripod (g := g) w) = power (η (c (.last n))) (word (η (.ofAdd 1)) 1 w) := by
    simp [tripod]; rfl
  rw [coe_inertia]
  exact Set.ext fun _ => ⟨fun ⟨w, h⟩ => ⟨_, (this w).symm.trans h⟩,
    fun ⟨m, h⟩ => ⟨power (η (c 0)) m, by simpa only [map_power, fill_tripod_x]⟩⟩

theorem image_inertia_of_tripod (h : ∀ z, hat fillLast (β z) = α (hat fillLast z))
    (hφ : ∀ w, β (tripod w) = tripod (φ w)) : α '' inertia g (.last n) = inertia g (.last n) := by
  simp only [← range_fill_tripod, ← Set.range_comp', ← h, hφ]
  exact (EquivLike.surjective φ).range_comp fun w => hat fillLast (tripod w)

theorem outer_eq_one (hyp : 2 < 2 * g + (n + 1)) (hβ : β ∈ pushes g (n + 1))
    (hφ : ∀ w, β (tripod w) = tripod (φ w)) : outer φ = 1 := by
  have key {d w i} (hw : tripod (g := g) w = η (c i)) (hd : β (tripod w) = d * tripod w * d⁻¹) :
      d⁻¹ * innerTwist g n (η (.ofAdd 1)) d ∈ inertia g i := by
    have := innerTwist_tripod (g := g) (n := n) (η (.ofAdd 1)) (φ w)
    rw [← hφ, hd] at this
    refine mem_of_conj_mem (by omega) (Set.mem_of_eq_of_mem ?_ (c_mem i))
    simpa [← hw, mul_assoc] using congr(d⁻¹ * $this * d)
  obtain ⟨d, hd⟩ : ∃ d, ∀ w, β (tripod w) = d * tripod w * d⁻¹ := by
    obtain ⟨γ, hγ⟩ := fill_of_mem_braids hβ
    obtain ⟨d, hd⟩ := isConj_iff.1 (exists_conj_of_mem_pushes hβ)
    have h₁ := mem_of_conj_mem hyp ((image_inertia_of_tripod (α := inn γ) hγ hφ).le ⟨_, c_mem _, rfl⟩)
    have h₂ : (hat fillLast d)⁻¹ ∈ inertia g (.last n) := by
      obtain ⟨m, hm⟩ := mem_inertia.1 (key (d := d) tripod_y (by simpa using hd.symm))
      have := range_fill_tripod (g := g) (n := n) |>.le ⟨power (η (c 1)) m, rfl⟩
      beta_reduce at this
      rw [map_power, tripod_y, hm] at this
      exact mem_of_conj_mem hyp (by simpa [mul_assoc] using mul_mem (c_mem _) (inv_mem this))
    obtain ⟨m, hm⟩ := mem_inertia.1 (inv_mem (mul_mem h₂ h₁))
    obtain ⟨δ, -, hδ⟩ := conj_push hyp isStep_one (by simp) (mul_mem (innerAut_mem_braids _ d⁻¹) hβ) (innerTwist_mem m)
      (by simp [← hd, mul_assoc]) (innerTwist_y m) (by simp [hγ, hm, mul_assoc])
    exact ⟨d * δ, fun w => by simpa [mul_assoc] using congr(d * $hδ (tripod w) * d⁻¹)⟩
  have fixed : d⁻¹ * innerTwist g n (η (.ofAdd 1)) d = 1 := by_contra fun h =>
    Fin.castSucc_ne_last _ (inertia_malnormal (γ := 1) (by omega) h (key tripod_x (hd _))
      (by simpa using key tripod_y (hd _))).1
  obtain ⟨u, rfl⟩ := mem_range_tripod (z := d) (by omega)
    (by simpa [innerTwist, mul_assoc] using congr(lastCuspsLoop g n * d * $fixed * (lastCuspsLoop g n)⁻¹))
  rw [show φ = inn u from Aut.ext fun w => tripod_injective (g := g) (n := n) (by omega) (by simp [← hφ, hd]),
    outer_innerAut]

structure IsGlued (α : Aut (ProSurface g (n + 1))) (φ : Aut Tripod) (β : Aut (ProSurface g (n + 2))) : Prop where
  main : ∀ z, β (hat splitLast z) = hat splitLast (α z)
  tripod : ∀ w, β (tripod w) = tripod (φ w)

theorem exists_conj_twist (hyp : 2 < 2 * g + (n + 1)) (i : Fin n) (h : IsStep α β)
    (hα : MapsCusp α (.last n) (.last n)) : ∃ β, IsStep α β ∧ ∀ m m',
      α (power (η (c (.last n))) m) = power (η (c (.last n))) m' → ∀ z, β (twist g n m z) = twist g n m' (β z) := by
  obtain ⟨β, h, hβ⟩ := exists_normalised h
  obtain ⟨j, hj, hij⟩ := exists_mapsCusp hyp h i.castSucc
  obtain ⟨j, rfl⟩ : ∃ k : Fin n, k.castSucc = j :=
    Fin.exists_castSucc_eq.2 fun e => i.castSucc_ne_last ((e ▸ hj).inv.unique hyp hα.inv)
  obtain ⟨d, hd⟩ := exists_innerAut_mul_image_inertia_eq hij
  obtain ⟨s, hs⟩ : ∃ s, hat fillLast d = s := ⟨_, rfl⟩
  have step : IsStep α (inn ((hat splitLast s)⁻¹ * d) * β) :=
    isStep_push_mul h (innerAut_mem_braids _ _) (by simp [hs, h.fill_apply, mul_assoc])
  refine ⟨_, step, fun m m' hm => ?_⟩
  have image (k : Fin n) := image_inertia (f := hat (splitLast (g := g))) (i := k.castSucc)
    (j := k.castSucc.castSucc) (by simp)
  obtain ⟨_, ⟨u, -, rfl⟩, hu⟩ := (image i ▸ hd).ge (c_mem _)
  replace hu : (inn ((hat splitLast s)⁻¹ * d) * β) (hat splitLast u) = hat splitLast (s⁻¹ * η (c j.castSucc) * s) := by
    rw [map_mul, mul_assoc, Aut.mul_apply, hu]
    simp
  have same : outer (inn ((hat splitLast s)⁻¹ * d) * β) = outer β := by simp
  generalize inn ((hat splitLast s)⁻¹ * d) * β = β' at *
  obtain ⟨δ, hδ⟩ : ∃ δ, β' * twist g n m = inn δ * (twist g n m' * β') := by
    obtain ⟨γ, -, hγ⟩ := conj_push hyp h hβ (innerTwist_mem m) (innerTwist_mem m') (innerTwist_y m) (innerTwist_y m')
      (by simp [h.fill_apply, hm, -map_power])
    exact outer_eq_outer.1 (by simpa [innerTwist, same] using congrArg outer hγ)
  have fill : hat fillLast δ = 1 := innerAut_injective hyp <| mul_right_cancel (b := α) <| Aut.ext fun z => by
    simpa [step.fill_apply] using congr(hat fillLast ($hδ (hat splitLast z))).symm
  obtain ⟨v, -, hv⟩ := (image j).ge <| mem_of_conj_mem (γ := hat splitLast s * δ * (hat splitLast s)⁻¹) (by omega) <|
    Set.mem_of_eq_of_mem (by
      have := congr(hat splitLast s * $hδ (hat splitLast u) * (hat splitLast s)⁻¹).symm
      simp only [Aut.mul_apply, twist_splitLast, hu, innerAut_apply] at this
      simpa [mul_assoc] using this) (c_mem _)
  obtain rfl : v = 1 := by simpa [fill] using congrArg (hat fillLast) hv
  obtain rfl : δ = 1 := by simpa using hv.symm
  exact fun z => by simpa using congr($hδ z)

theorem exists_isGlued (hyp : 2 < 2 * g + (n + 1)) (i : Fin n) (h : IsStep α β)
    (hα : α '' inertia g (.last n) = inertia g (.last n)) : ∃ β φ, IsStep α β ∧ IsGlued α φ β := by
  obtain ⟨β, h, conj⟩ := exists_conj_twist hyp i h (mapsCusp_of_image hα)
  rw [coe_inertia] at hα
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hα.ge ⟨η (.ofAdd 1), rfl⟩
  obtain ⟨m', hm'⟩ := hα.le ⟨_, ⟨η (.ofAdd 1), rfl⟩, rfl⟩
  have main (z) : β (hat splitLast z) = hat splitLast (α z) := by
    obtain ⟨v, hv⟩ := mem_range_splitLast (z := β (hat splitLast z)) (by omega) (by rw [← conj _ _ hm, twist_splitLast])
    rw [← hv, show v = α z by simpa [h.fill_apply] using congrArg (hat fillLast) hv]
  have edge {m m'} (hm : α (power (η (c (.last n))) m) = power (η (c (.last n))) m') :
      β (power (lastCuspsLoop g n) m) = power (lastCuspsLoop g n) m' := by
    rw [separatingCurve_eq_splitLast, ← map_power, main, hm, map_power]
  obtain ⟨φ, hφ⟩ := exists_restrict (tripod_injective (by omega)) β
    (fun w => mem_range_tripod (by omega) (by
      rw [← conj _ _ hm, twist_tripod]
      simp [edge hm, -map_power]))
    (fun w => mem_range_tripod (by omega) (EquivLike.injective β (by
      rw [conj _ _ hm'.symm, Aut.apply_inv_self, twist_tripod, ← edge hm'.symm]
      simp)))
  exact ⟨β, φ, h, main, hφ⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.TripodMap
