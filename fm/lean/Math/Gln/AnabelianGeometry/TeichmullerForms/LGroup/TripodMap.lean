import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Filling
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.TripodMap.Disc

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

open TripodMap

variable {g n : ℕ} {α : Aut (ProSurface g n)} {φ φ' : Aut Tripod}

namespace TripodMap

theorem exists_tower_step (hyp : 2 < 2 * g + n) {B : ∀ N, Aut (ProSurface g N)} (hB : IsTower n B) {β}
    (h : IsStep (B n) β) : ∃ B, IsTower (n + 1) B ∧ B (n + 1) = β := by
  obtain ⟨P, hP, e, -⟩ := extends_of_mem_braids <|
    IsStep.mem_pushes (γ := 1) (β := β * (B (n + 1))⁻¹) hyp (by simpa using h.mul (hB n le_rfl).inv)
  exact ⟨P * B, fun N hN => (hP N hN).mul (hB N (by omega)), by simp [e]⟩

theorem extends_of_tripod (hyp : 2 < 2 * g + n) {B : ∀ N, Aut (ProSurface g N)} (hB : IsTower n B) {β β'}
    (h : IsStep (B n) β) (h' : IsStep β β') (hφ : ∀ w, β' (tripod w) = tripod (φ w)) : Extends (B n) φ := by
  obtain ⟨B₁, h₁, rfl⟩ := exists_tower_step hyp hB h
  obtain ⟨B₂, h₂, rfl⟩ := exists_tower_step (by omega) h₁ h'
  exact Tower.extends_of_steps h₂ h h' hφ

theorem exists_step (h : Extends α φ) : ∃ β, IsStep α β := by
  obtain ⟨B, hB, rfl, -⟩ := h
  exact ⟨_, hB n le_rfl⟩

end TripodMap

theorem IsTower.exists_extends (hyp : 2 < 2 * g + n) {β : ∀ N, Aut (ProSurface g N)} (hβ : IsTower n β) :
    ∃ φ, Extends (β n) φ := by
  have above : IsTower (n + 1) β := fun N hN => hβ N (by omega)
  obtain ⟨_, h, hc⟩ := exists_normalised (above _ le_rfl)
  obtain ⟨B, hB, rfl⟩ := exists_tower_step (by omega) above h
  obtain ⟨_, φ, h', glued⟩ := exists_isGlued (by omega) (0 : Fin (n + 1)) (hB _ le_rfl) hc
  exact ⟨φ, (extends_of_tripod (by omega) above h h' glued.tripod).fill hyp _ (hβ n le_rfl).fill_apply⟩

theorem Extends.unique (hyp : 2 < 2 * g + n) (h : Extends α φ) (h' : Extends α φ') : outer φ = outer φ' := by
  obtain ⟨B, hB, e, hφ⟩ := h.mul h'.inv
  have h₁ := hB n le_rfl
  have h₂ := hB (n + 1) (by omega)
  obtain ⟨γ, -, hγ⟩ := eq_innerAut_of_fillLast_eq hyp (fun p => (h₁.normalises p).2)
    (image_inertia_of_tripod h₂.fill_apply hφ) (by simp [h₁.fill_apply, e])
  rw [hγ] at h₂
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, outer_eq_one (by omega) (h₂.mem_pushes (by omega)) hφ]

theorem Extends.step (hyp : 2 < 2 * g + n) (h : Extends α φ) {β} (hβ : IsStep α β) : Extends β φ := by
  obtain ⟨B, hB, rfl, -⟩ := id h
  obtain ⟨B', hB', rfl⟩ := exists_tower_step hyp hB hβ
  obtain ⟨φ', h'⟩ := hB'.exists_extends (by omega)
  exact h'.congr rfl (h.unique hyp (h'.fill hyp _ hβ.fill_apply))

namespace TripodMap

abbrev fillAt (p : Fin (n + 1)) : SurfaceGroup g (n + 1) →* SurfaceGroup g n := fillAlong p.succAboveOrderEmb

@[simp] theorem fillAt_a (p : Fin (n + 1)) (i : Fin g) : fillAt p (a i) = a i := lift_a ..

@[simp] theorem fillAt_b (p : Fin (n + 1)) (i : Fin g) : fillAt p (b i) = b i := lift_b ..

@[simp] theorem fillAt_self (p : Fin (n + 1)) : fillAt (g := g) p (c p) = 1 :=
  (lift_c ..).trans (extend_apply' _ _ _ (by simp))

theorem fillAt_c {p j : Fin (n + 1)} (i) (h : p.succAbove i = j) : fillAt (g := g) p (c j) = c i :=
  h ▸ (Cusps.isFilling_fillAlong _).map_c i

@[simp] theorem fillAt_last (p : Fin (n + 1)) : fillAt (g := g) p.castSucc (c (.last _)) = c (.last n) :=
  fillAt_c _ (Fin.succAbove_ne_last_last p.castSucc_ne_last)

@[simp] theorem fillAt_castSucc_last (p : Fin (n + 1)) :
    fillAt (g := g) p.castSucc.castSucc (c (Fin.last _).castSucc) = c (Fin.last n).castSucc :=
  fillAt_c _ (by rw [Fin.castSucc_succAbove_castSucc, Fin.succAbove_ne_last_last p.castSucc_ne_last])

theorem fillAt_comp_splitLast : (fillAt (g := g) (Fin.last n).castSucc).comp splitLast = .id _ :=
  hom_ext (by simp) (by simp) (Fin.lastCases (by simp) fun i => by simpa using fillAt_c i.castSucc (by simp))

theorem fillAt_splitLast_comm : (fillAt (g := g) (Fin.last n).castSucc.castSucc).comp splitLast =
    splitLast.comp (fillAt (Fin.last n).castSucc) := by
  refine hom_ext (by simp) (by simp) (Fin.lastCases (by simp) (Fin.lastCases (by simp) fun i => ?_))
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, splitLast_castSucc, fillAt_c i.castSucc.castSucc (by simp),
    fillAt_c i.castSucc (by simp), splitLast_castSucc]

theorem fillAt_halfTwist : ∀ z, hat (fillAt (g := g) (Fin.last n).castSucc) (hatAut halfTwist z) = hat fillLast z := by
  have : (fillAt (g := g) (Fin.last n).castSucc).comp halfTwist.toMonoidHom = fillLast :=
    ext_of_splitLast (by simpa using DFunLike.congr_fun fillAt_comp_splitLast) (by simp)
  exact Completion.ext (by simp [← this])

theorem exists_fillAt (hyp : 2 < 2 * g + n) {α : Aut (ProSurface g (n + 1))} {β} (h : IsStep α β) {p}
    (hp : MapsCusp α p p) : ∃ α' β', IsStep α' β' ∧ ∀ z, hat (fillAt p.castSucc) (β z) = β' (hat (fillAt p.castSucc) z) := by
  obtain ⟨j, hj, hβ⟩ := exists_mapsCusp (by omega) h p
  obtain rfl := hp.unique (by omega) hj
  obtain ⟨β', e⟩ := exists_fillAlong p.castSucc.succAboveOrderEmb β (by simpa)
  exact (h.exists_of_fillAlong hyp _ (Fin.succAbove_ne_last_last p.castSucc_ne_last) e).imp fun _ h => ⟨β', h, e⟩

theorem IsGlued.exists_isStep (hyp : 2 < 2 * g + n) {α : Aut (ProSurface g (n + 1))} {β} (glued : IsGlued α φ β)
    (h : IsStep α β) : ∃ α₀, IsStep α₀ α := by
  obtain ⟨α₀, α', h', e⟩ := exists_fillAt hyp h (mapsCusp_of_image (image_inertia_of_tripod h.fill_apply glued.tripod))
  obtain rfl : α = α' := Aut.ext fun z => by simpa [glued.main, fillAt_comp_splitLast] using e (hat splitLast z)
  exact ⟨α₀, h'⟩

theorem extends_conj {α : Aut (ProSurface g (n + 1))} (h : Extends α φ) {f : MulAut (SurfaceGroup g (n + 1))}
    (e : Equiv.Perm _) (hf : ∀ i, IsConj (c (e i)) (f (c i))) : Extends (hatAut f * α * (hatAut f)⁻¹) φ := by
  simpa using ((extends_hatAut f e hf).mul h).mul (extends_hatAut f e hf).inv

theorem mapsCusp_conj {f : MulAut (SurfaceGroup g n)} {i j} (h : MapsCusp α i i) (hf : IsConj (c j) (f (c i))) :
    MapsCusp (hatAut f * α * (hatAut f)⁻¹) j j := ((mapsCusp_hatAut hf).mul h).mul (mapsCusp_hatAut hf).inv

theorem exists_insert (hyp : 2 < 2 * g + (n + 1)) {α : Aut (ProSurface g (n + 1))} (h : Extends α φ)
    (hc : α '' inertia g (.last n) = inertia g (.last n)) : ∃ β : Aut (ProSurface g (n + 2)), Extends β φ ∧
      β '' inertia g (.last (n + 1)) = inertia g (.last (n + 1)) ∧ MapsCusp β (Fin.last n).castSucc (Fin.last n).castSucc ∧
      ∀ z, hat (fillAt (Fin.last n).castSucc) (β z) = α (hat (fillAt (Fin.last n).castSucc) z) := by
  obtain ⟨β, step⟩ := exists_step h
  obtain ⟨j, hj, hβ⟩ := exists_mapsCusp hyp step (.last n)
  obtain rfl := (mapsCusp_of_image hc).unique hyp hj
  have value := extends_conj (h.step hyp step) _ isConj_halfTwist
  have cusp := mapsCusp_conj (f := halfTwist) (j := (Fin.last n).castSucc) step.last (by rw [halfTwist_y])
  obtain ⟨d, hd⟩ := exists_innerAut_mul_image_inertia_eq (mapsCusp_conj (f := halfTwist) (j := .last _) hβ (by simp))
  have under (z) : hat (fillAt (Fin.last n).castSucc) ((hatAut halfTwist * β * (hatAut halfTwist)⁻¹ : Aut _) z) =
      α (hat (fillAt (Fin.last n).castSucc) z) := by
    rw [Aut.mul_apply, Aut.mul_apply, fillAt_halfTwist, step.fill_apply, ← fillAt_halfTwist, Aut.apply_inv_self]
  generalize (hatAut halfTwist * β * (hatAut halfTwist)⁻¹ : Aut _) = β' at value cusp hd under
  have image := image_inertia (f := hat (fillAt (g := g) (Fin.last n).castSucc)) (i := .last _) (j := .last n) (by simp)
  have := image_of_semiconj (f := fillAt (Fin.last n).castSucc) (α := inn d * β')
    (β := inn (hat (fillAt (Fin.last n).castSucc) d) * α) (by simp [under]) (fillAt_last _)
  rw [hd, image_mul, hc, image] at this
  obtain ⟨δ, hδ, e⟩ := image.ge (inv_mem (mem_of_conj_mem hyp (this.le ⟨_, c_mem _, rfl⟩)))
  refine ⟨inn δ * (inn d * β'), value.congr (by simp) rfl, ?_,
    (mapsCusp_innerAut _ _).mul ((mapsCusp_innerAut _ _).mul cusp), by simp [under, e, mul_assoc]⟩
  rw [image_mul, hd]
  exact image_inertia (Cusps.commute_of_mem hδ (c_mem _)).mul_inv_cancel

end TripodMap

theorem Extends.exists_glued (hyp : 2 < 2 * g + (n + 1)) {α : Aut (ProSurface g (n + 1))} (h : Extends α φ)
    (hc : α '' inertia g (.last n) = inertia g (.last n)) : ∃ β φ', IsStep α β ∧ outer φ' = outer φ ∧
      (∀ x, β (hat splitLast x) = hat splitLast (α x)) ∧ ∀ w, β (tripod w) = tripod (φ' w) := by
  obtain ⟨α', h', hc', cusp, under⟩ := exists_insert hyp h hc
  obtain ⟨_, step⟩ := exists_step h'
  obtain ⟨β', φ', step, glued⟩ := exists_isGlued (by omega) (0 : Fin (n + 1)) step hc'
  obtain ⟨α₁, β, hβ, e⟩ := exists_fillAt hyp step cusp
  have main : ∀ x, β (hat splitLast x) = hat splitLast (α x) := by
    refine (hat_surjective (Cusps.isFilling_fillAlong (Fin.last n).castSucc.succAboveOrderEmb).surjective).forall.2
      fun z => ?_
    simpa [glued.main, ← under, fillAt_splitLast_comm] using (e (hat splitLast z)).symm
  obtain rfl : α = α₁ := Aut.ext fun z => by simpa [main] using hβ.fill_apply (hat splitLast z)
  refine ⟨β, φ', hβ, ?_, main, fun w => ?_⟩
  · obtain ⟨α₀, h₀⟩ := glued.exists_isStep hyp step
    have below := h'.fill hyp _ h₀.fill_apply
    obtain ⟨B, hB, rfl, -⟩ := id below
    exact (extends_of_tripod hyp hB h₀ step glued.tripod).unique hyp below
  · have (w : Tripod) : hat (fillAt (g := g) (Fin.last n).castSucc.castSucc) (tripod w) = tripod w := by simp [tripod]
    rw [← this, ← e, glued.tripod, this]

theorem Extends.exists_isStep (hyp : 2 < 2 * g + n) {β : Aut (ProSurface g (n + 1))} (h : Extends β φ)
    (hc : MapsCusp β (.last n) (.last n)) : ∃ α, IsStep α β := by
  obtain ⟨γ, hγ⟩ := exists_innerAut_mul_image_inertia_eq hc
  obtain ⟨_, _, step, -, main, hφ⟩ := (h.congr (α' := inn γ * β) (by simp) rfl).exists_glued (by omega) hγ
  obtain ⟨α, hα⟩ := IsGlued.exists_isStep hyp ⟨main, hφ⟩ step
  have := isStep_innerAut_mul hα γ⁻¹
  rw [map_inv inn, inv_mul_cancel_left] at this
  exact ⟨_, this⟩

theorem Extends.outer_eq_of_tripod (hyp : 2 < 2 * g + (n + 1)) {β : Aut (ProSurface g (n + 2))} (h : Extends β φ)
    (hc : MapsCusp β (.last _) (.last _)) (hφ : ∀ w, β (tripod w) = tripod (φ' w)) : outer φ' = outer φ := by
  obtain ⟨α, step⟩ := h.exists_isStep hyp hc
  obtain ⟨β', ψ, step', e, -, hψ⟩ :=
    (h.fill hyp _ step.fill_apply).exists_glued hyp (image_inertia_of_tripod step.fill_apply hφ)
  rw [← e, ← inv_mul_eq_one, ← map_inv, ← map_mul]
  exact outer_eq_one (β := β⁻¹ * β') hyp (IsStep.mem_pushes (γ := 1) hyp (by simpa using step.inv.mul step'))
    fun w => EquivLike.injective β (by simp [hφ, hψ])

theorem TripodMap.exists_rotation (r : Fin (n + 1)) : ∃ f : MulAut (SurfaceGroup 0 (n + 1)), ∀ i, f (c i) = c (i + r) := by
  have rel (r : Fin (n + 1)) : AnabelianReciprocityLaw.surfaceWord (G := SurfaceGroup 0 (n + 1)) ![] ![] (c <| · + r) = 1 := by
    have : List.ofFn (c (g := 0) <| · + r) = (List.ofFn c).rotate r :=
      List.ext_getElem (by simp) (by simp [List.getElem_rotate, Fin.add_def, -List.ofFn_succ])
    rw [AnabelianReciprocityLaw.surfaceWord, this, List.prod_rotate_eq_one_of_prod_eq_one
      (by simpa [AnabelianReciprocityLaw.surfaceWord] using relation (g := 0) (n := n + 1))]
    simp
  refine ⟨(lift _ _ _ (rel r)).toMulEquiv (lift _ _ _ (rel (-r))) ?_ ?_,
    lift_c _ _ _ (rel r)⟩ <;> apply hom_ext <;> simp

theorem Extends.outer_eq {α : Aut Tripod} (h : Extends α φ) (hc : KeepsCusps α) : outer α = outer φ := by
  obtain ⟨γ, hγ⟩ := exists_innerAut_mul_image_inertia_eq (hc (.last 2))
  replace h := h.congr (α' := inn γ * α) (by simp) rfl
  obtain ⟨β, -, step, -, main, -⟩ := h.exists_glued (by omega) hγ
  obtain ⟨f, hf⟩ := exists_rotation (2 : Fin 4)
  have side (w : Tripod) : tripod (n := 2) w = hatAut f (hat splitLast w) := by
    conv_rhs => rw [← word_self w, map_word, map_word]
    simp [tripod, hf, show splitLast (c 0) = c 0 from splitLast_castSucc (g := 0) (0 : Fin 2),
      show splitLast (c 1) = c 1 from splitLast_castSucc (g := 0) (1 : Fin 2)]
  have keeps := (step.keepsCusps_iff (by omega)).2 fun i => (mapsCusp_innerAut γ i).mul (hc i)
  simpa using (extends_conj (f := f) (h.step (by omega) step) (.addRight 2) fun i => by rw [hf]; rfl).outer_eq_of_tripod
    (φ' := inn γ * α) (by omega) (mapsCusp_conj (keeps 1) (by rw [hf]; rfl)) (by simp only [side]; simp [main])

namespace TripodMap

def IsRestriction (g n : ℕ) (φ : Aut Tripod) : ∀ M, Aut (ProSurface 0 M) → Prop
  | m + 3, ψ => ∃ (N : ℕ) (h : n + (m + 2) = N + 1) (α : Aut _), Extends α φ ∧ KeepsCusps α ∧ MapsCusp ψ 0 0 ∧
      ∀ z, α (hat (disc g h) z) = hat (disc g h) (ψ z)
  | _, _ => False

theorem IsRestriction.inn_mul {m ψ} (h : IsRestriction g n φ (m + 3) ψ) (γ) : IsRestriction g n φ (m + 3) (inn γ * ψ) := by
  obtain ⟨N, h, α, hφ, hc, h₀, hψ⟩ := h
  exact ⟨N, h, inn (hat (disc g h) γ) * α, hφ.congr (by simp) rfl, fun i => (mapsCusp_innerAut _ i).mul (hc i),
    (mapsCusp_innerAut _ _).mul h₀, by simp [hψ]⟩

theorem IsRestriction.keepsCusps (hn : 0 < n) {m ψ} : IsRestriction g n φ (m + 3) ψ → KeepsCusps ψ
  | ⟨_, h, _, _, hc, h₀, hψ⟩ => keepsCusps_disc hn (by omega) h hc hψ h₀

theorem IsRestriction.exists_step (hn : 0 < n) {m ψ} (hψ : IsRestriction g n φ (m + 3) ψ) :
    ∃ χ, IsRestriction g n φ (m + 1 + 3) χ ∧ IsStep ψ χ := by
  obtain ⟨γ, hγ⟩ := exists_innerAut_mul_image_inertia_eq (hψ.keepsCusps hn (.last _))
  obtain ⟨N, h, α, hφ, hc, h₀, hψ⟩ := hψ.inn_mul γ
  obtain ⟨β, φ', step, -, main, hφ'⟩ := hφ.exists_glued (by omega) (by
    rw [image_of_semiconj hψ (disc_last h), hγ]
    exact image_inertia (by rw [hat_η, disc_last]))
  have h' : n + (m + 1 + 2) = N + 2 := by omega
  obtain ⟨χ, h₀, hχ⟩ := IsGlued.exists_restrict hn h h' ⟨main, hφ'⟩ hψ h₀
  have : IsRestriction g n φ (m + 1 + 3) χ :=
    ⟨_, h', β, hφ.step (by omega) step, (step.keepsCusps_iff (by omega)).2 hc, h₀, hχ⟩
  exact ⟨_, this.inn_mul (hat splitLast γ⁻¹), by
    simpa using isStep_innerAut_mul (isStep_disc h h' hn (by omega) step (this.keepsCusps hn) hψ hχ) (hat splitLast γ⁻¹)⟩

theorem exists_isRestriction (hyp : 2 < 2 * g + n) (h : Extends α φ) {f : MulAut (SurfaceGroup 0 3)}
    (hf : ∀ i, f (c i) = c (i + 1)) :
    ∃ φ', outer φ' = outer φ ∧ IsRestriction g (n + 1) φ 3 (hatAut f * φ' * (hatAut f)⁻¹) := by
  obtain ⟨α, h, hc⟩ : ∃ α : Aut (ProSurface g (n + 1)), Extends α φ ∧ KeepsCusps α := by
    obtain ⟨β, step⟩ := exists_step h
    obtain ⟨e, he⟩ := step.permutes
    obtain ⟨f, hf⟩ := exists_perm_cusps (g := g) e
    exact ⟨(hatAut f)⁻¹ * β, by simpa using (extends_hatAut f e hf).inv.mul (h.step hyp step),
      fun i => (mapsCusp_hatAut (hf i)).inv.mul (he i)⟩
  obtain ⟨β, step, hβ⟩ := exists_normalised (exists_step h).choose_spec
  replace h := h.step (by omega) step
  obtain ⟨β', φ', step', e, main, hφ'⟩ := h.exists_glued (by omega) hβ
  have size : n + 1 + (0 + 2) = n + 1 + 2 := rfl
  have side (w) : hat (disc g size) (hatAut f w) = tripod w := by
    rw [← disc_tripod size, ← word_self w, map_word (hatAut f), word_self]
    simp [tripod, hf]
  have hψ : ∀ z, β' (hat (disc g size) z) = hat (disc g size) ((hatAut f * φ' * (hatAut f)⁻¹) z) :=
    (EquivLike.surjective (hatAut f)).forall.2 (by simp only [Aut.mul_apply, Aut.inv_apply_self, side, hφ', implies_true])
  refine ⟨φ', e, _, size, β', h.step (by omega) step',
    (step'.keepsCusps_iff (by omega)).2 ((step.keepsCusps_iff (by omega)).2 hc), ?_, hψ⟩
  obtain ⟨m, hm⟩ := mem_inertia.1 (hβ.le ⟨_, c_mem _, rfl⟩)
  have rim : hat (disc g size) (η (c 0)) = hat splitLast (η (c (.last _)))⁻¹ := by
    rw [show c 0 = f (c 2) from (hf 2).symm, ← hatAut_η, side, Tripod.c_two]
    simp
  have inv (u : ProSurface g (n + 1 + 1)) : ∀ m, power u⁻¹ m = (power u m)⁻¹ := Completion.ext (by simp)
  refine (mapsCusp_iff (by omega)).2 ⟨1, m, disc_injective g (by omega) size ?_⟩
  rw [← hψ, one_mul, inv_one, mul_one, map_power, rim, main, ← map_power, inv, hm, map_inv]

end TripodMap

theorem Extends.value (hyp : 2 < 2 * g + n) (h : Extends α φ) : KeepsCusps φ ∧ Extends φ φ := by
  obtain ⟨f, hf⟩ := exists_rotation (1 : Fin 3)
  obtain ⟨φ', e, hψ⟩ := exists_isRestriction hyp h hf
  obtain ⟨B, hB, hB₃, -⟩ := exists_tower (IsRestriction g (n + 1) φ) hψ fun N hN ψ h => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    exact h.exists_step n.succ_pos
  obtain ⟨ω, hω⟩ := hB.exists_extends (by omega)
  have back (i) : IsConj (c i) (f⁻¹ (c (i + 1))) := by rw [← hf, MulAut.inv_apply_self]
  have undo : hatAut f⁻¹ * (hatAut f * φ' * (hatAut f)⁻¹) * (hatAut f⁻¹)⁻¹ = φ' := by simp [mul_assoc]
  have keeps : KeepsCusps φ' := fun i => undo ▸ mapsCusp_conj (hψ.keepsCusps n.succ_pos (i + 1)) (back i)
  have value := extends_conj (f := f⁻¹) hω (.subRight 1) fun i => by simpa using back (i - 1)
  rw [hB₃, undo] at value
  obtain ⟨γ, hγ⟩ := outer_eq_outer.1 e.symm
  exact ⟨fun i => hγ ▸ (mapsCusp_innerAut γ i).mul (keeps i), value.congr e.symm (e.symm.trans (value.outer_eq keeps))⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
