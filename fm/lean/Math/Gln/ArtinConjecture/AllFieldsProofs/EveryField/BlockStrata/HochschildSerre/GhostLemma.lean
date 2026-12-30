import Gln.ArtinConjecture.AllFields.Chains.Syzygy
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation.NormalSubgroupHochschildSerre
open ArtinAllFields.Ch

section bar
variable {R G M : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M]

def bar (τ : Representation R G M) : Sys R G G M := ⟨fun g h => g * h, fun g => τ g, fun _ => ⊤, fun _ => ⊥⟩

variable {τ : Representation R G M}

@[simp] theorem bar_act (g h : G) : (bar τ).act g h = g * h := rfl
@[simp] theorem bar_ρ (g : G) (x : M) : (bar τ).ρ g x = τ g x := rfl
@[simp] theorem bar_sub (s : List G) : (bar τ).sub s = ⊤ := rfl
@[simp] theorem bar_null (s : List G) : (bar τ).null s = ⊥ := rfl

variable (τ) in
theorem bar_valid : (bar τ).Valid where
  act_one i := one_mul i
  act_mul a b i := mul_assoc a b i
  free γ i h := by simpa using h
  lin γ := (τ γ).isLinear
  ρ_one a := by simp
  ρ_mul γ γ' a := by simp
  sub_anti _ _ _ _ := le_rfl
  null_anti _ _ _ _ := le_rfl
  sub_act _ _ _ _ := Submodule.mem_top
  null_act γ s a h := by simp only [bar_null, Submodule.mem_bot] at h ⊢; simp [h]

theorem bar_of_zero (s : List G) : (bar τ).of s 0 = 0 := Sys.of_eq_zero (.inr (.inr (by simp)))

variable (τ) in
def ofL (s : List G) : M →ₗ[R] (bar τ).Ch where
  toFun := (bar τ).of s
  map_add' a b := ((bar τ).isCo_of.lin s).add a Submodule.mem_top b Submodule.mem_top
  map_smul' r a := ((bar τ).isCo_of.lin s).smul r a Submodule.mem_top

@[simp] theorem ofL_apply (s : List G) (x : M) : ofL τ s x = (bar τ).of s x := rfl

theorem of_single (g : G) (x : M) : (bar τ).of [g] x = (bar τ).of [1] (τ g⁻¹ x) := by
  have := (bar_valid τ).of_act g (s := [1]) (a := τ g⁻¹ x) Submodule.mem_top
  simp only [List.map_cons, List.map_nil, bar_act, mul_one, bar_ρ] at this
  rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

variable (τ) in
def barMap (f : M →ₗ[R] M) : (bar τ).Ch →ₗ[R] (bar τ).Ch := (bar τ).map (bar τ) id f

theorem barMap_isMap {f : M →ₗ[R] M} (hf : ∀ g x, f (τ g x) = τ g (f x)) : (bar τ).IsMap (bar τ) id id f :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun a _ b _ => map_add f a b, fun r a _ => map_smul f r a⟩, fun γ _ _ a _ => hf γ a,
    fun _ _ _ _ => Submodule.mem_top, fun _ _ a _ h => by simp only [bar_null, Submodule.mem_bot] at h ⊢; simp [h]⟩

theorem barMap_of {f : M →ₗ[R] M} (hf : ∀ g x, f (τ g x) = τ g (f x)) (s : List G) (x : M) :
    barMap τ f ((bar τ).of s x) = (bar τ).of s (f x) := by
  rw [barMap, (barMap_isMap hf).map_of Submodule.mem_top, List.map_id]

theorem barMap_isHom {f : M →ₗ[R] M} (hf : ∀ g x, f (τ g x) = τ g (f x)) : IsHom 0 (barMap τ f) :=
  (barMap_isMap hf).isHom (bar_valid τ) (bar_valid τ)

theorem barMap_comp {f f' : M →ₗ[R] M} (hf : ∀ g x, f (τ g x) = τ g (f x)) (hf' : ∀ g x, f' (τ g x) = τ g (f' x))
    (u : (bar τ).Ch) : barMap τ f (barMap τ f' u) = barMap τ (f ∘ₗ f') u := by
  have hff : ∀ g x, (f ∘ₗ f') (τ g x) = τ g ((f ∘ₗ f') x) := fun g x => by simp [hf, hf']
  have := Sys.hom_ext (f := barMap τ f ∘ₗ barMap τ f') (g := barMap τ (f ∘ₗ f')) fun s _ a _ => by
    simp only [LinearMap.comp_apply, barMap_of hf', barMap_of hf, barMap_of hff]
  exact LinearMap.congr_fun this u

theorem barMap_zero (u : (bar τ).Ch) : barMap τ 0 u = 0 := by
  have := Sys.hom_ext (f := barMap τ (0 : M →ₗ[R] M)) (g := 0) fun s _ a _ => by
    rw [barMap_of (fun _ _ => by simp), LinearMap.zero_apply, LinearMap.zero_apply, bar_of_zero]
  exact LinearMap.congr_fun this u

theorem barMap_congr {f f' : M →ₗ[R] M} (e : f = f') (u : (bar τ).Ch) : barMap τ f u = barMap τ f' u := by rw [e]

end bar

section cover
variable {R G M N : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [DifferentialGrading M] [DifferentialGrading N] {τ : Representation R G M} {π : M →ₗ[R] N}

def dLin {P : Type} [AddCommGroup P] [Module R P] [DifferentialGrading P] (h : IsDifferentialGraded R P) : P →ₗ[R] P :=
  { toFun := DifferentialGrading.d, map_add' := map_add _, map_smul' := h.d_smul }

@[simp] theorem dLin_apply {P : Type} [AddCommGroup P] [Module R P] [DifferentialGrading P] (h : IsDifferentialGraded R P) (x : P) : dLin h x = DifferentialGrading.d x := rfl

theorem dLin_comm_action (c : Syzygy₂.Cover τ π) (g : G) (x : M) : dLin c.up (τ g x) = τ g (dLin c.up x) := (c.act g).comm x

theorem part_comm (c : Syzygy₂.Cover τ π) (q : ℤ) (g : G) (x : M) : c.up.part q (τ g x) = τ g (c.up.part q x) :=
  (c.part (n := q) g x).symm

abbrev δB (c : Syzygy₂.Cover τ π) : (bar τ).Ch →ₗ[R] (bar τ).Ch := barMap τ (dLin c.up)
abbrev PB (c : Syzygy₂.Cover τ π) (q : ℤ) : (bar τ).Ch →ₗ[R] (bar τ).Ch := barMap τ (c.up.part q)

theorem δB_of (c : Syzygy₂.Cover τ π) (s : List G) (x : M) : δB c ((bar τ).of s x) = (bar τ).of s (DifferentialGrading.d x) :=
  barMap_of (dLin_comm_action c) s x

theorem PB_bar_of (c : Syzygy₂.Cover τ π) (q : ℤ) (s : List G) (x : M) : PB c q ((bar τ).of s x) = (bar τ).of s (c.up.part q x) :=
  barMap_of (part_comm c q) s x

theorem δB_δB (c : Syzygy₂.Cover τ π) (u : (bar τ).Ch) : δB c (δB c u) = 0 := by
  rw [barMap_comp (dLin_comm_action c) (dLin_comm_action c), barMap_congr (f' := 0) (LinearMap.ext fun x => c.up.dd x), barMap_zero]

theorem d_δB (c : Syzygy₂.Cover τ π) (u : (bar τ).Ch) : DifferentialGrading.d (δB c u) = δB c (DifferentialGrading.d u) := (barMap_isHom (dLin_comm_action c)).comm u

theorem d_barDegreePart (c : Syzygy₂.Cover τ π) (q : ℤ) (u : (bar τ).Ch) : DifferentialGrading.d (PB c q u) = PB c q (DifferentialGrading.d u) :=
  (barMap_isHom (part_comm c q)).comm u

theorem PB_comm_deltaB (c : Syzygy₂.Cover τ π) (q : ℤ) (u : (bar τ).Ch) : PB c q (δB c u) = δB c (PB c (q + 1) u) := by
  rw [barMap_comp (part_comm c q) (dLin_comm_action c), barMap_comp (dLin_comm_action c) (part_comm c (q + 1))]
  exact barMap_congr (LinearMap.ext fun x => by simp [c.up.d_part]) u

theorem PB_idempotent (c : Syzygy₂.Cover τ π) (q : ℤ) (u : (bar τ).Ch) : PB c q (PB c q u) = PB c q u := by
  rw [barMap_comp (part_comm c q) (part_comm c q)]
  exact barMap_congr (LinearMap.ext fun x => c.up.part_self (c.up.part_mem q x)) u

theorem PB_neg_one_eq_zero (c : Syzygy₂.Cover τ π) (u : (bar τ).Ch) : PB c (-1) u = 0 := by
  rw [barMap_congr (f' := 0) (LinearMap.ext fun x => by
    have := c.up.part_mem (-1) x
    rwa [c.up.neg (-1) (by norm_num), AddSubgroup.mem_bot] at this), barMap_zero]

section phi
variable (c : Syzygy₂.Cover τ π) {φ : M →ₗ[R] M} (hφc : ∀ g x, φ (τ g x) = τ g (φ x)) (hφ : IsHom 0 φ)
include hφc hφ

theorem φ_δB (u : (bar τ).Ch) : barMap τ φ (δB c u) = δB c (barMap τ φ u) := by
  rw [barMap_comp hφc (dLin_comm_action c), barMap_comp (dLin_comm_action c) hφc]
  exact barMap_congr (LinearMap.ext fun x => (hφ.comm x).symm) u

theorem barMap_barDegreePart (q : ℤ) (u : (bar τ).Ch) : barMap τ φ (PB c q u) = PB c q (barMap τ φ u) := by
  rw [barMap_comp hφc (part_comm c q), barMap_comp (part_comm c q) hφc]
  exact barMap_congr (LinearMap.ext fun x => by simpa using hφ.deg.map_part c.up c.up q x) u

end phi

def augη (π : M →ₗ[R] N) (s : List G) (x : M) : N := if s.length = 1 then π x else 0

theorem augη_isCo (c : Syzygy₂.Cover τ π) : (bar τ).IsCo (augη π) where
  nil a := by simp [augη]
  lin s := ⟨fun a _ b _ => by unfold augη; split_ifs <;> simp, fun r a _ => by unfold augη; split_ifs <;> simp⟩
  null s a _ h := by simp only [bar_null, Submodule.mem_bot] at h; simp [augη, h]
  inv γ s a _ _ := by simp [augη, c.inv]

def aug (c : Syzygy₂.Cover τ π) : (bar τ).Ch →ₗ[R] N := (bar τ).desc (augη π)

theorem aug_of (c : Syzygy₂.Cover τ π) (s : List G) (x : M) : aug c ((bar τ).of s x) = augη π s x :=
  (augη_isCo c).desc_of Submodule.mem_top

theorem cob_augη (x : M) : ∀ s : List G, ArtinSoluble.Z.K.cob (fun t => augη π t x) s = 0
  | [] => rfl
  | [a] => by simp [ArtinSoluble.Z.K.cob_cons, augη]
  | a :: b :: s => by simp [ArtinSoluble.Z.K.cob_cons, augη]

theorem aug_d (c : Syzygy₂.Cover τ π) (u : (bar τ).Ch) : aug c (DifferentialGrading.d u) = 0 := by
  have : aug c ∘ₗ (bar τ).D = 0 := Sys.hom_ext fun s _ x _ => by
    show aug c (DifferentialGrading.d ((bar τ).of s x)) = 0
    rw [(bar_valid τ).d_of Submodule.mem_top, ArtinSoluble.Z.K.map_cob]
    simp only [aug_of]; exact cob_augη x s
  exact LinearMap.congr_fun this u

theorem aug_δB (c : Syzygy₂.Cover τ π) (u : (bar τ).Ch) : aug c (δB c u) = DifferentialGrading.d (aug c u) := by
  have : aug c ∘ₗ δB c = dLin c.down ∘ₗ aug c := Sys.hom_ext fun s _ x _ => by
    simp only [LinearMap.comp_apply, δB_of, aug_of, dLin_apply, augη]
    split_ifs <;> simp [c.hom.comm]
  exact LinearMap.congr_fun this u

theorem aug_φ (c : Syzygy₂.Cover τ π) {φ : M →ₗ[R] M} (hφc : ∀ g x, φ (τ g x) = τ g (φ x)) {r : R}
    (hr : ∀ x, π (φ x) = r • π x) (u : (bar τ).Ch) : aug c (barMap τ φ u) = r • aug c u := by
  have : aug c ∘ₗ barMap τ φ = r • aug c := Sys.hom_ext fun s _ x _ => by
    simp only [LinearMap.comp_apply, barMap_of hφc, aug_of, LinearMap.smul_apply, augη]
    split_ifs <;> simp [hr]
  exact LinearMap.congr_fun this u

end cover

section cone
variable {R G M N : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [DifferentialGrading M] [DifferentialGrading N] {τ : Representation R G M} {π : M →ₗ[R] N}

def hη (c : Syzygy₂.Cover τ π) (s : List G) : M →ₗ[R] (bar τ).Ch :=
  if s = [] then 0 else Finsupp.lsum R (fun g => ofL τ (g⁻¹ :: s) ∘ₗ τ g⁻¹) ∘ₗ c.free.choose

theorem hη_apply (c : Syzygy₂.Cover τ π) {s : List G} (hs : s ≠ []) (x : M) :
    hη c s x = (c.free.choose x).sum fun g y => (bar τ).of (g⁻¹ :: s) (τ g⁻¹ y) := by
  rw [hη, if_neg hs, LinearMap.comp_apply, Finsupp.lsum_apply]; rfl

theorem hη_isCo (c : Syzygy₂.Cover τ π) : (bar τ).IsCo fun s x => hη c s x where
  nil a := by simp [hη]
  lin s := ⟨fun a _ b _ => map_add _ a b, fun r a _ => map_smul _ r a⟩
  null s a _ h := by simp only [bar_null, Submodule.mem_bot] at h; simp [h]
  inv γ s a _ _ := by
    rcases eq_or_ne s [] with rfl | hs
    · simp [hη]
    · have hs' : s.map ((bar τ).act γ) ≠ [] := by simpa using hs
      rw [hη_apply c hs', hη_apply c hs, bar_ρ, c.free.choose_spec.1,
        Finsupp.sum_mapDomain_index (fun b => by rw [map_zero]; exact bar_of_zero _)
          (fun b y₁ y₂ => by rw [map_add]; exact (ofL τ _).map_add _ _)]
      refine Finsupp.sum_congr fun g _ => ?_
      have := (bar_valid τ).of_act γ (s := g⁻¹ :: s) (a := τ g⁻¹ ((c.free.choose a) g)) Submodule.mem_top
      simp only [List.map_cons, bar_act, bar_ρ] at this
      rw [← this, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]

def contr (c : Syzygy₂.Cover τ π) : (bar τ).Ch →ₗ[R] (bar τ).Ch := (bar τ).desc fun s x => hη c s x

theorem contr_of (c : Syzygy₂.Cover τ π) (s : List G) (x : M) : contr c ((bar τ).of s x) = hη c s x :=
  (hη_isCo c).desc_of Submodule.mem_top

def εj (c : Syzygy₂.Cover τ π) : M →ₗ[R] M := Finsupp.lsum R (fun _ => LinearMap.id) ∘ₗ c.free.choose

theorem εj_apply (c : Syzygy₂.Cover τ π) (x : M) : εj c x = (c.free.choose x).sum fun _ y => y := by
  rw [εj, LinearMap.comp_apply, Finsupp.lsum_apply]; rfl

theorem εj_inv (c : Syzygy₂.Cover τ π) (g : G) (x : M) : εj c (τ g x) = εj c x := by
  rw [εj_apply, εj_apply, c.free.choose_spec.1, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

theorem εj_ker (c : Syzygy₂.Cover τ π) {x : M} (h : π x = 0) : εj c x = 0 :=
  c.ker (εj c).toAddMonoidHom (fun g x => εj_inv c g x) x h

theorem contr_id (c : Syzygy₂.Cover τ π) {s : List G} (hs : s ≠ []) (x : M) :
    DifferentialGrading.d (contr c ((bar τ).of s x)) + contr c (DifferentialGrading.d ((bar τ).of s x)) =
      (bar τ).of s x - (if s.length = 1 then (bar τ).of [1] (εj c x) else 0) := by
  have v := bar_valid τ
  set F : List G → (bar τ).Ch := fun t => (c.free.choose x).sum fun g y => (bar τ).of (g⁻¹ :: t) (τ g⁻¹ y) with hF
  have h2 : ∀ t, contr c ((bar τ).of t x) = F t - (if t = [] then F [] else 0) := by
    intro t
    rcases eq_or_ne t [] with rfl | ht
    · rw [contr_of]; simp [hη]
    · rw [contr_of, hη_apply c ht, if_neg ht, sub_zero]
  have hrec : ∀ t, (bar τ).of t x = (c.free.choose x).sum fun g y => (bar τ).of t (τ g⁻¹ y) := by
    intro t
    conv_lhs => rw [← c.free.choose_spec.2 x]
    show ofL τ t _ = _
    rw [map_finsuppSum]; rfl
  have hd : ∀ t, DifferentialGrading.d (F t) = (bar τ).of t x - ArtinSoluble.Z.K.cob F t := by
    intro t
    have e1 : DifferentialGrading.d (F t) = (c.free.choose x).sum fun g y =>
        ((bar τ).of t (τ g⁻¹ y) - ArtinSoluble.Z.K.cob (fun t' => (bar τ).of (g⁻¹ :: t') (τ g⁻¹ y)) t) := by
      rw [hF, map_finsuppSum]
      refine Finsupp.sum_congr fun g _ => ?_
      rw [v.d_of Submodule.mem_top, ArtinSoluble.Z.K.cob_cons]
    rw [e1, Finsupp.sum_sub, ← hrec]
    congr 1
    rw [hF]
    simp only [Finsupp.sum]
    rw [ArtinSoluble.Z.K.cob_sum]
  have hF0 : F [] = (bar τ).of [1] (εj c x) := by
    rw [hF, εj_apply]
    show _ = ofL τ [1] _
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun g _ => ?_
    rw [ofL_apply, of_single, inv_inv, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hcob : ∀ E : (bar τ).Ch, ArtinSoluble.Z.K.cob (fun t => if t = [] then E else 0) s = if s.length = 1 then E else 0 := by
    intro E
    obtain ⟨a, s', rfl⟩ := List.exists_cons_of_ne_nil hs
    rw [ArtinSoluble.Z.K.cob_cons]
    have : (fun t : List G => if a :: t = [] then E else 0) = fun _ => 0 := funext fun t => by simp
    rw [this, ArtinSoluble.Z.K.cob_zero, sub_zero]
    rcases s' with _ | ⟨b, s''⟩ <;> simp
  rw [v.d_of Submodule.mem_top, ArtinSoluble.Z.K.map_cob, contr_of, hη_apply c hs]
  have hfun : (fun t => contr c ((bar τ).of t x)) = fun t => F t - (if t = [] then F [] else 0) := funext h2
  rw [hfun, ArtinSoluble.Z.K.cob_sub, hcob, ← hF0]
  have := hd s
  simp only [hF] at this ⊢
  rw [this]; abel

def Qη (c : Syzygy₂.Cover τ π) (s : List G) (x : M) : (bar τ).Ch := if s.length = 1 then (bar τ).of [1] (εj c x) else 0

theorem Qη_isCo (c : Syzygy₂.Cover τ π) : (bar τ).IsCo (Qη c) where
  nil a := by simp [Qη]
  lin s := ⟨fun a _ b _ => by unfold Qη; split_ifs <;> simp [← ofL_apply],
    fun r a _ => by unfold Qη; split_ifs <;> simp [← ofL_apply]⟩
  null s a _ h := by simp only [bar_null, Submodule.mem_bot] at h; simp [Qη, h, bar_of_zero]
  inv γ s a _ _ := by simp [Qη, εj_inv]

theorem deg0 {u : (bar τ).Ch} (hu : u ∈ DifferentialGrading.X 0) : ∃ x, u = (bar τ).of [1] x := by
  have := Sys.mem_of_deg (Φ := bar τ) (LinearMap.id : (bar τ).Ch →ₗ[R] (bar τ).Ch)
    (S := (LinearMap.range (ofL τ [1])).toAddSubgroup) (n := 0) (fun s a _ l => by
      obtain ⟨g, rfl⟩ : ∃ g, s = [g] := List.length_eq_one_iff.1 (by exact_mod_cast l)
      exact ⟨τ g⁻¹ a, by rw [ofL_apply, LinearMap.id_apply, of_single g a]⟩) hu
  obtain ⟨x, hx⟩ := this
  exact ⟨x, by simpa using hx.symm⟩

theorem bar_exact (c : Syzygy₂.Cover τ π) (u : (bar τ).Ch) (hu : DifferentialGrading.d u = 0) (ha : aug c u = 0) : DifferentialGrading.d (contr c u) = u := by
  have v := bar_valid τ
  have hΘ : (bar τ).D ∘ₗ contr c + contr c ∘ₗ (bar τ).D = LinearMap.id - (bar τ).desc (Qη c) :=
    Sys.hom_ext fun s hs x _ => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        (Qη_isCo c).desc_of Submodule.mem_top]
      exact contr_id c hs x
  have k := LinearMap.congr_fun hΘ u
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at k
  have e0 : ∀ w : (bar τ).Ch, (bar τ).desc (Qη c) (v.isDifferentialGraded₂.part 0 w) = (bar τ).desc (Qη c) w ∧ aug c (v.isDifferentialGraded₂.part 0 w) = aug c w := by
    intro w
    have h1 : (bar τ).desc (Qη c) ∘ₗ v.isDifferentialGraded₂.part 0 = (bar τ).desc (Qη c) := Sys.hom_ext fun s hs x _ => by
      simp only [LinearMap.comp_apply]
      rw [v.isDifferentialGraded₂.part_apply 0 (i := (s.length : ℤ) - 1) (Sys.of_mem (by ring))]
      split_ifs with h
      · rfl
      · rw [map_zero, (Qη_isCo c).desc_of Submodule.mem_top, Qη, if_neg (by omega)]
    have h2 : aug c ∘ₗ v.isDifferentialGraded₂.part 0 = aug c := Sys.hom_ext fun s hs x _ => by
      simp only [LinearMap.comp_apply]
      rw [v.isDifferentialGraded₂.part_apply 0 (i := (s.length : ℤ) - 1) (Sys.of_mem (by ring))]
      split_ifs with h
      · rfl
      · rw [map_zero, aug_of, augη, if_neg (by omega)]
    exact ⟨LinearMap.congr_fun h1 w, LinearMap.congr_fun h2 w⟩
  obtain ⟨x₀, hx₀⟩ := deg0 (v.isDifferentialGraded₂.part_mem 0 u)
  have hQ : (bar τ).desc (Qη c) u = 0 := by
    rw [← (e0 u).1, hx₀, (Qη_isCo c).desc_of Submodule.mem_top]
    have : π x₀ = 0 := by
      have := (e0 u).2
      rw [hx₀, aug_of, ha] at this
      simpa [augη] using this
    simp [Qη, εj_ker c this, bar_of_zero]
  show DifferentialGrading.d (contr c u) = u
  have k' : DifferentialGrading.d (contr c u) + contr c (DifferentialGrading.d u) = u - 0 := by rw [← hQ]; exact k
  rwa [hu, map_zero, add_zero, sub_zero] at k'

theorem aug_contr (c : Syzygy₂.Cover τ π) (q : ℤ) (u : (bar τ).Ch) : aug c (PB c q (contr c u)) = 0 := by
  have : aug c ∘ₗ PB c q ∘ₗ contr c = 0 := Sys.hom_ext fun s hs x _ => by
    simp only [LinearMap.comp_apply, contr_of, hη_apply c hs, map_finsuppSum, PB_bar_of, aug_of, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun g _ => ?_
    simp only [augη, List.length_cons]
    rw [if_neg]; obtain ⟨a, s', rfl⟩ := List.exists_cons_of_ne_nil hs; simp
  exact LinearMap.congr_fun this u

end cone

section row
variable {R G M N : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [DifferentialGrading M] [DifferentialGrading N] {τ : Representation R G M} {π : M →ₗ[R] N}

theorem rep_sum (T : Set (List G)) (hT : ∀ s, s ≠ [] → ∃! γ, List.map ((bar τ).act γ) s ∈ T) (u : (bar τ).Ch) :
    ∃ f : T →₀ M, u = f.sum fun t x => (bar τ).of t.1 x := by
  induction u using Sys.Ch.ind' with
  | zero => exact ⟨0, by simp⟩
  | of s hs a _ =>
    obtain ⟨γ, hγ, -⟩ := hT s hs
    refine ⟨Finsupp.single ⟨_, hγ⟩ (τ γ a), ?_⟩
    rw [Finsupp.sum_single_index (by exact bar_of_zero _)]
    exact ((bar_valid τ).of_act γ (a := a) Submodule.mem_top).symm
  | add x y hx hy =>
    obtain ⟨f, rfl⟩ := hx
    obtain ⟨f', rfl⟩ := hy
    exact ⟨f + f', (Finsupp.sum_add_index' (fun t => bar_of_zero _) fun t a b => (ofL τ t.1).map_add a b).symm⟩

theorem row (c : Syzygy₂.Cover τ π) {φ : M →ₗ[R] M} (hφc : ∀ g x, φ (τ g x) = τ g (φ x))
    (kill : ∀ x, DifferentialGrading.d x = 0 → ∃ y, DifferentialGrading.d y = φ x) (L : ℕ)
    (hL : ∀ n : ℤ, (L : ℤ) < n → ∀ x ∈ DifferentialGrading.X (M := M) n, DifferentialGrading.d x = 0 → ∃ y, DifferentialGrading.d y = x)
    (q : ℤ) (u : (bar τ).Ch) (hq : PB c q u = u) (hu : δB c u = 0) :
    (∃ w, δB c w = barMap τ φ u) ∧ ((L : ℤ) < q → ∃ w, δB c w = u) := by
  have v := bar_valid τ
  obtain ⟨T, hT0, hT⟩ := v.exists_reps
  obtain ⟨f, hf⟩ := rep_sum T hT u
  set g : T →₀ M := Finsupp.mapRange (c.up.part q) (map_zero _) f with hg
  have hu' : u = g.sum fun t x => (bar τ).of t.1 x := by
    rw [← hq, hf, map_finsuppSum, hg, Finsupp.sum_mapRange_index (fun t => bar_of_zero _)]
    exact Finsupp.sum_congr fun t _ => PB_bar_of c q _ _
  have hne : ∀ t : T, t.1 ≠ [] := fun t e => hT0 (e ▸ t.2)
  have hcyc : ∀ t, DifferentialGrading.d (g t) = 0 := by
    intro t
    by_cases ht : t ∈ g.support
    · have h0 : ∑ j ∈ g.support, (bar τ).of j.1 (DifferentialGrading.d (g j)) = 0 := by
        rw [← hu, hu', map_finsuppSum, Finsupp.sum]
        exact Finset.sum_congr rfl fun j _ => (δB_of c _ _).symm
      have := v.null_of_sum (s := fun j : T => j.1) (a := fun j => DifferentialGrading.d (g j)) h0 ht (hne t) Submodule.mem_top
        fun j _ γ e => by
          have h1 := (hT j.1 (hne j)).unique (y₁ := γ) (y₂ := 1) (by rw [e]; exact t.2) (by rw [v.list_one]; exact j.2)
          subst h1
          exact Subtype.ext (by rw [← e, v.list_one])
      simpa using this
    · rw [Finsupp.notMem_support_iff.1 ht, map_zero]
  have hdeg : ∀ t, g t ∈ DifferentialGrading.X q := fun t => by rw [hg, Finsupp.mapRange_apply]; exact c.up.part_mem q _
  refine ⟨?_, fun hLq => ?_⟩
  · choose y hy using fun t => kill (g t) (hcyc t)
    refine ⟨g.support.sum fun t => (bar τ).of t.1 (y t), ?_⟩
    rw [map_sum, hu', map_finsuppSum, Finsupp.sum]
    exact Finset.sum_congr rfl fun t _ => by simp only [δB_of, hy, barMap_of hφc]
  · choose y hy using fun t => hL q hLq (g t) (hdeg t) (hcyc t)
    refine ⟨g.support.sum fun t => (bar τ).of t.1 (y t), ?_⟩
    rw [map_sum, hu', Finsupp.sum]
    exact Finset.sum_congr rfl fun t _ => by simp only [δB_of, hy]

end row

section stair
variable {R G M N : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [DifferentialGrading M] [DifferentialGrading N] {τ : Representation R G M} {π : M →ₗ[R] N}

def seq (c : Syzygy₂.Cover τ π) (x₀ : M) (n : ℤ) : ℕ → (bar τ).Ch
  | 0 => (bar τ).of [1] x₀
  | m + 1 => PB c (n - ((m + 1 : ℕ) : ℤ)) (contr c (δB c (seq c x₀ n m)))

theorem seq_spec (c : Syzygy₂.Cover τ π) {x₀ : M} {n : ℤ} (hx : x₀ ∈ DifferentialGrading.X n) (hy : DifferentialGrading.d (π x₀) = 0) (m : ℕ) :
    PB c (n - m) (seq c x₀ n m) = seq c x₀ n m ∧ (m ≠ 0 → aug c (seq c x₀ n m) = 0) ∧
      DifferentialGrading.d (δB c (seq c x₀ n m)) = 0 ∧ aug c (δB c (seq c x₀ n m)) = 0 ∧
      DifferentialGrading.d (seq c x₀ n (m + 1)) = δB c (seq c x₀ n m) := by
  induction m with
  | zero =>
    have h0 : PB c (n - ((0 : ℕ) : ℤ)) (seq c x₀ n 0) = seq c x₀ n 0 := by
      simp only [seq, PB_bar_of, Nat.cast_zero, sub_zero, c.up.part_self hx]
    have hd0 : DifferentialGrading.d (seq c x₀ n 0) = 0 := by
      simp only [seq]
      rw [(bar_valid τ).d_of Submodule.mem_top]; simp [ArtinSoluble.Z.K.cob_cons, bar_of_zero]
    have hδ : DifferentialGrading.d (δB c (seq c x₀ n 0)) = 0 := by rw [d_δB, hd0, map_zero]
    have ha : aug c (δB c (seq c x₀ n 0)) = 0 := by
      rw [aug_δB]; simp only [seq, aug_of, augη, List.length_singleton, if_true]; exact hy
    refine ⟨h0, fun h => absurd rfl h, hδ, ha, ?_⟩
    show DifferentialGrading.d (PB c (n - ((0 + 1 : ℕ) : ℤ)) (contr c (δB c (seq c x₀ n 0)))) = _
    have e : n - ((0 + 1 : ℕ) : ℤ) + 1 = n - ((0 : ℕ) : ℤ) := by push_cast; ring
    rw [d_barDegreePart, bar_exact c _ hδ ha, PB_comm_deltaB, e, h0]
  | succ m ih =>
    obtain ⟨h0, -, hδ, ha, hd⟩ := ih
    have h1 : PB c (n - ((m + 1 : ℕ) : ℤ)) (seq c x₀ n (m + 1)) = seq c x₀ n (m + 1) := by
      show PB c _ (PB c _ _) = PB c _ _; rw [PB_idempotent]
    have ha1 : aug c (seq c x₀ n (m + 1)) = 0 := aug_contr c _ _
    have hd1 : DifferentialGrading.d (δB c (seq c x₀ n (m + 1))) = 0 := by rw [d_δB, hd, δB_δB]
    have hδ1 : aug c (δB c (seq c x₀ n (m + 1))) = 0 := by rw [aug_δB, ha1, map_zero]
    refine ⟨h1, fun _ => ha1, hd1, hδ1, ?_⟩
    show DifferentialGrading.d (PB c (n - ((m + 1 + 1 : ℕ) : ℤ)) (contr c (δB c (seq c x₀ n (m + 1))))) = _
    have e : n - ((m + 1 + 1 : ℕ) : ℤ) + 1 = n - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [d_barDegreePart, bar_exact c _ hd1 hδ1, PB_comm_deltaB, e, h1]

def kk (n L m : ℕ) : ℕ := (m + 1) - (n - L)

theorem descend (c : Syzygy₂.Cover τ π) {φ : M →ₗ[R] M} (hφc : ∀ g x, φ (τ g x) = τ g (φ x)) (hφ : IsHom 0 φ) {r : R}
    (hr : ∀ x, π (φ x) = r • π x) (kill : ∀ x, DifferentialGrading.d x = 0 → ∃ y, DifferentialGrading.d y = φ x) (L : ℕ)
    (hL : ∀ n : ℤ, (L : ℤ) < n → ∀ x ∈ DifferentialGrading.X (M := M) n, DifferentialGrading.d x = 0 → ∃ y, DifferentialGrading.d y = x) (n : ℕ) :
    ∀ m : ℕ, ∀ t : ℕ → (bar τ).Ch, (∀ p ≤ m, PB c ((n : ℤ) - p) (t p) = t p) →
      (∀ p < m, δB c (t p) = DifferentialGrading.d (t (p + 1))) → δB c (t m) = 0 → ∃ w, DifferentialGrading.d w = r ^ kk n L m • aug c (t 0) := by
  have rowc := row c hφc kill L hL
  intro m
  induction m with
  | zero =>
    intro t hP _ hδ
    by_cases hn : (L : ℤ) < (n : ℤ) - ((0 : ℕ) : ℤ)
    · obtain ⟨w, hw⟩ := (rowc _ (t 0) (hP 0 le_rfl) hδ).2 hn
      refine ⟨aug c w, ?_⟩
      rw [← aug_δB, hw, show kk n L 0 = 0 by unfold kk; omega, pow_zero, one_smul]
    · obtain ⟨w, hw⟩ := (rowc _ (t 0) (hP 0 le_rfl) hδ).1
      refine ⟨aug c w, ?_⟩
      rw [← aug_δB, hw, aug_φ c hφc hr, show kk n L 0 = 1 by unfold kk; omega, pow_one]
  | succ m ih =>
    intro t hP hch hδ
    obtain ⟨s, e, hsP, hsch, w, hw, hs0, he⟩ : ∃ (s : ℕ → (bar τ).Ch) (e : ℕ),
        (∀ p ≤ m + 1, PB c ((n : ℤ) - p) (s p) = s p) ∧ (∀ p < m + 1, δB c (s p) = DifferentialGrading.d (s (p + 1))) ∧
        ∃ w, δB c w = s (m + 1) ∧ aug c (s 0) = r ^ e • aug c (t 0) ∧ kk n L (m + 1) = kk n L m + e := by
      by_cases hn : (L : ℤ) < (n : ℤ) - ((m + 1 : ℕ) : ℤ)
      · obtain ⟨w, hw⟩ := (rowc _ _ (hP _ le_rfl) hδ).2 hn
        exact ⟨t, 0, hP, hch, w, hw, by simp, by unfold kk; omega⟩
      · obtain ⟨w, hw⟩ := (rowc _ _ (hP _ le_rfl) hδ).1
        refine ⟨fun p => barMap τ φ (t p), 1, fun p hp => by
            show PB c _ (barMap τ φ (t p)) = barMap τ φ (t p)
            rw [← barMap_barDegreePart c hφc hφ, hP p hp],
          fun p hp => by
            show δB c (barMap τ φ (t p)) = DifferentialGrading.d (barMap τ φ (t (p + 1)))
            rw [← φ_δB c hφc hφ, hch p hp, ← (barMap_isHom hφc).comm], w, hw, by rw [aug_φ c hφc hr, pow_one], ?_⟩
        unfold kk; omega
    set u := PB c ((n : ℤ) - m) w with hu
    have hδu : δB c u = s (m + 1) := by
      have e : ((n : ℤ) - ((m + 1 : ℕ) : ℤ)) + 1 = (n : ℤ) - (m : ℤ) := by push_cast; ring
      have := PB_comm_deltaB c ((n : ℤ) - ((m + 1 : ℕ) : ℤ)) w
      rw [e, hw, hsP _ le_rfl] at this
      rw [hu, ← this]
    have hdu : PB c ((n : ℤ) - m) (DifferentialGrading.d u) = DifferentialGrading.d u := by rw [hu, d_barDegreePart, PB_idempotent]
    let t' : ℕ → (bar τ).Ch := fun p => if p = m then s m - DifferentialGrading.d u else s p
    have hP' : ∀ p ≤ m, PB c ((n : ℤ) - p) (t' p) = t' p := by
      intro p hp
      by_cases h : p = m
      · subst h
        show PB c _ (if p = p then _ else _) = if p = p then _ else _
        rw [if_pos rfl, map_sub, hsP _ (by omega), hdu]
      · show PB c _ (if p = m then _ else _) = if p = m then _ else _
        rw [if_neg h]; exact hsP p (by omega)
    have hch' : ∀ p < m, δB c (t' p) = DifferentialGrading.d (t' (p + 1)) := by
      intro p hp
      have h1 : p ≠ m := by omega
      show δB c (if p = m then _ else _) = DifferentialGrading.d (if p + 1 = m then _ else _)
      rw [if_neg h1]
      by_cases h2 : p + 1 = m
      · rw [if_pos h2, map_sub, (bar_valid τ).isDifferentialGraded₂.dd, sub_zero, hsch p (by omega), h2]
      · rw [if_neg h2]; exact hsch p (by omega)
    have hδ' : δB c (t' m) = 0 := by
      show δB c (if m = m then _ else _) = 0
      rw [if_pos rfl, map_sub, ← d_δB, hδu, hsch m (by omega), sub_self]
    obtain ⟨w', hw'⟩ := ih t' hP' hch' hδ'
    refine ⟨w', ?_⟩
    have h0 : aug c (t' 0) = aug c (s 0) := by
      show aug c (if 0 = m then _ else _) = _
      split_ifs with h
      · subst h; rw [map_sub, aug_d, sub_zero]
      · rfl
    rw [hw', h0, hs0, smul_smul, ← pow_add, he, add_comm]

end stair

section ghost
variable {R G M N : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [DifferentialGrading M] [DifferentialGrading N] {τ : Representation R G M} {π : M →ₗ[R] N}

theorem exists_parts (h : IsDifferentialGraded R N) (x : N) : ∃ S : Finset ℤ, x = ∑ n ∈ S, h.part n x := by
  have key : ∀ x : N, ∃ S : Finset ℤ, ∀ S' : Finset ℤ, S ⊆ S' → x = ∑ n ∈ S', h.part n x := by
    intro x
    induction x using h.induct with
    | of n x hx =>
      refine ⟨{n}, fun S' hS => ?_⟩
      rw [Finset.sum_eq_single_of_mem n (hS (Finset.mem_singleton_self n)) fun m _ hm => by
        rw [h.part_apply m hx, if_neg (Ne.symm hm)], h.part_self hx]
    | add x y hx hy =>
      obtain ⟨S, hS⟩ := hx
      obtain ⟨S', hS'⟩ := hy
      refine ⟨S ∪ S', fun T hT => ?_⟩
      rw [Finset.sum_congr rfl fun n _ => map_add (h.part n) x y, Finset.sum_add_distrib,
        ← hS T (Finset.subset_union_left.trans hT), ← hS' T (Finset.subset_union_right.trans hT)]
  obtain ⟨S, hS⟩ := key x
  exact ⟨S, hS S le_rfl⟩

theorem ghost (c : Syzygy₂.Cover τ π) (φ : M →ₗ[R] M) (hφ : IsHom 0 φ) (hφc : ∀ g x, φ (τ g x) = τ g (φ x)) (r : R)
    (hr : ∀ x, π (φ x) = r • π x) (kill : ∀ x, DifferentialGrading.d x = 0 → ∃ y, DifferentialGrading.d y = φ x) (L : ℕ)
    (hL : ∀ n : ℤ, (L : ℤ) < n → ∀ x ∈ DifferentialGrading.X (M := M) n, DifferentialGrading.d x = 0 → ∃ y, DifferentialGrading.d y = x) :
    ∀ y : N, DifferentialGrading.d y = 0 → ∃ w, DifferentialGrading.d w = r ^ (L + 1) • y := by
  have hom : ∀ (n : ℤ) (y : N), y ∈ DifferentialGrading.X n → DifferentialGrading.d y = 0 → ∃ w, DifferentialGrading.d w = r ^ (L + 1) • y := by
    intro n y hy hd
    rcases lt_or_ge n 0 with hn | hn
    · rw [c.down.neg n hn, AddSubgroup.mem_bot] at hy
      exact ⟨0, by rw [hy, smul_zero, map_zero]⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    obtain ⟨x₀, hx₀, rfl⟩ := c.lift hy
    have sp := seq_spec c hx₀ hd
    obtain ⟨w, hw⟩ := descend c hφc hφ hr kill L hL n n (seq c x₀ n) (fun p _ => (sp p).1)
      (fun p _ => ((sp p).2.2.2.2).symm) (by
        have := (sp n).1
        have e : PB c ((n : ℤ) - (n : ℕ)) (seq c x₀ n n) = PB c ((-1) + 1) (seq c x₀ n n) := by congr 2; simp
        rw [← this, e, ← PB_comm_deltaB, PB_neg_one_eq_zero])
    have h0 : aug c (seq c x₀ (n : ℕ) 0) = π x₀ := by simp [seq, aug_of, augη]
    rw [h0] at hw
    have hk : kk n L n ≤ L + 1 := by unfold kk; omega
    refine ⟨r ^ (L + 1 - kk n L n) • w, ?_⟩
    rw [c.down.d_smul, hw, smul_smul, ← pow_add, Nat.sub_add_cancel hk]
  intro y hy
  obtain ⟨S, hS⟩ := exists_parts c.down y
  have hp : ∀ n, ∃ w, DifferentialGrading.d w = r ^ (L + 1) • c.down.part n y := fun n =>
    hom n _ (c.down.part_mem n y) (by rw [c.down.d_part, hy, map_zero])
  choose w hw using hp
  refine ⟨∑ n ∈ S, w n, ?_⟩
  rw [map_sum, Finset.sum_congr rfl fun n _ => hw n, ← Finset.smul_sum, ← hS]

end ghost
end ArtinAllFieldsProofs.StrataBlockAnnihilation.NormalSubgroupHochschildSerre
