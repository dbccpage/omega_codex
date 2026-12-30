import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.YArrows2
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA ArtinSoluble.Tate Module LinearMap

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}
  {A κ : Type} [CommRing A] [IsCNL A] [Field κ] [Algebra A κ]

theorem lin_unit {G : Type} [Group G] {R : Type} [CommRing R] (ρ : MatRep G Unit R) (g : G) (x : Unit → R) :
    ρ.lin g x () = ρ g () () * x () := by
  simp [MatRep.lin_apply, Matrix.mulVec, dotProduct]

theorem localToGlobal_mem_decomposition (v : F.Prime) (g : Loc F.K.toSubgroup v.place) : toK g ∈ Dec v :=
  Subgroup.mem_subgroupOf.2 g.2.1

theorem coe_mem {v : F.Prime} {g : F.G} (h : g ∈ Dec v) : (g : 𝔾 p) ∈ v.place.D := Subgroup.mem_subgroupOf.1 h

theorem localToGlobal_mk {v : F.Prime} {g : F.G} (h : g ∈ Dec v) :
    toK (⟨g, coe_mem h, g.2⟩ : Loc F.K.toSubgroup v.place) = g := rfl

abbrev localTau (v : F.Prime) : Loc F.K.toSubgroup v.place := toD (tau v)
abbrev frobL (v : F.Prime) : Loc F.K.toSubgroup v.place := toD (frob v)

theorem localToGlobal_localFrobenius (v : F.Prime) : toK (frobL v) = frob v := by
  rw [frobL, toD, dif_pos (coe_mem (frob_mem v))]; rfl

theorem localToGlobal_localTau {v : F.Prime} (h : Deep v) : toK (localTau v) = tau v := by
  rw [localTau, toD, dif_pos (coe_mem (tau_mem h.not_wild))]; rfl

theorem coe_localFrobenius (v : F.Prime) : ((frobL v : Loc F.K.toSubgroup v.place) : 𝔾 p) = frob v :=
  congrArg Subtype.val (localToGlobal_localFrobenius v)

theorem coe_localTau {v : F.Prime} (h : Deep v) : ((localTau v : Loc F.K.toSubgroup v.place) : 𝔾 p) = tau v :=
  congrArg Subtype.val (localToGlobal_localTau h)

theorem loc_top {v : F.Prime} (hv : Deep v) (H : Subgroup (Loc F.K.toSubgroup v.place))
    (hH : IsClosed (H : Set (Loc F.K.toSubgroup v.place))) (hτ : localTau v ∈ H) (hφ : frobL v ∈ H) :
    ∀ g, g ∈ H := by
  have hc : IsClosed ((v.place.D ⊓ F.K.toSubgroup : Subgroup (𝔾 p)) : Set (𝔾 p)) := by
    rw [Subgroup.coe_inf]; exact v.place.isClosed_D.inter F.K.isClosed
  have h := (Deep.marked hv).toIsOver.D_le (H := H.map (v.place.D ⊓ F.K.toSubgroup).subtype)
    (by rw [Subgroup.coe_map]; exact hc.isClosedEmbedding_subtypeVal.isClosedMap _ hH)
    ⟨_, hτ, coe_localTau hv⟩ ⟨_, hφ, coe_localFrobenius v⟩
  intro g
  obtain ⟨x, hx, e⟩ := h g.2
  have : x = g := Subtype.ext e
  rw [← this]; exact hx

theorem eq_on_dec {v : F.Prime} (hv : Deep v) {f f' : F.G → κ} (hf : IsCont A f) (hf' : IsCont A f')
    (hm : ∀ g h, f (g * h) = f g * f h) (hm' : ∀ g h, f' (g * h) = f' g * f' h) (h1 : f 1 = 1) (h1' : f' 1 = 1)
    (hτ : f (tau v) = f' (tau v)) (hφ : f (frob v) = f' (frob v)) : ∀ g ∈ Dec v, f g = f' g := by
  let H : Subgroup (Loc F.K.toSubgroup v.place) :=
    { carrier := {g | f (toK g) = f' (toK g)}
      one_mem' := by simp [h1, h1']
      mul_mem' := fun {a b} (ha : f _ = f' _) (hb : f _ = f' _) => by
        change f (toK (a * b)) = f' (toK (a * b)); rw [map_mul, hm, hm', ha, hb]
      inv_mem' := fun {a} (ha : f _ = f' _) => by
        change f (toK a⁻¹) = f' (toK a⁻¹)
        rw [map_inv]
        have e : f (toK a)⁻¹ * f (toK a) = 1 := by rw [← hm, inv_mul_cancel, h1]
        have e' : f' (toK a)⁻¹ * f' (toK a) = 1 := by rw [← hm', inv_mul_cancel, h1']
        rw [← ha] at e'
        exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one e) (e.trans e'.symm) }
  have hH : IsClosed (H : Set (Loc F.K.toSubgroup v.place)) :=
    (hf.comp (continuous_inclusion inf_le_right)).isClosed_eq (hf'.comp (continuous_inclusion inf_le_right))
  intro g hg
  exact loc_top hv H hH (by change f _ = f' _; rw [localToGlobal_localTau hv]; exact hτ) (by change f _ = f' _; rw [localToGlobal_localFrobenius]; exact hφ)
    ⟨g, coe_mem hg, g.2⟩

variable {S : F.Lev} (ρ : MatRep F.K.toSubgroup Unit κ) (v : F.Prime)

def Triv : Prop := ∀ g ∈ Dec v, ρ g () () = 1

open Classical in
def d0 : ℕ := if Triv ρ v then 1 else 0

theorem finrank_inv : finrank κ (ρ.loc v.place).lin.invariants = d0 ρ v := by
  classical
  unfold d0
  split_ifs with h
  · rw [show (ρ.loc v.place).lin.invariants = ⊤ from eq_top_iff.2 fun x _ g => funext fun _ => ?_, finrank_top,
      finrank_fintype_fun_eq_card, Fintype.card_unit]
    rw [lin_unit]
    exact (congrArg (· * x ()) (h _ (localToGlobal_mem_decomposition v g))).trans (one_mul _)
  · rw [Submodule.finrank_eq_zero, eq_bot_iff]
    intro x hx
    simp only [Triv, not_forall] at h
    obtain ⟨g, hg, ne⟩ := h
    have e := congrFun (hx ⟨g, coe_mem hg, g.2⟩) ()
    rw [lin_unit] at e
    refine (Submodule.mem_bot κ).2 (funext fun _ => ?_)
    have : (ρ g () () - 1) * x () = 0 := by rw [sub_mul, one_mul, sub_eq_zero]; exact e
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ne)

theorem finrank_B1 : finrank κ (ρ.localOneCoboundaries v.place) + d0 ρ v = 1 := by
  rw [← finrank_inv, ← show ker (cobd (ρ.loc v.place).lin) = (ρ.loc v.place).lin.invariants by
    ext; simp only [mem_ker, funext_iff (α := Loc _ _), cobd_apply, Pi.zero_apply, sub_eq_zero]; rfl,
    finrank_range_add_finrank_ker, finrank_fintype_fun_eq_card, Fintype.card_unit]

theorem mem_B1 (c : Loc F.K.toSubgroup v.place → Unit → κ) :
    c ∈ ρ.localOneCoboundaries v.place ↔ ∃ x : κ, ∀ g, c g () = (ρ (toK g) () () - 1) * x := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x (), fun g => ?_⟩
    rw [cobd_apply, Pi.sub_apply, lin_unit, sub_mul, one_mul]; rfl
  · rintro ⟨x, hx⟩
    refine ⟨fun _ => x, funext fun g => funext fun _ => ?_⟩
    rw [cobd_apply, Pi.sub_apply, lin_unit, hx, sub_mul, one_mul]; rfl

def line (s : κ) : Submodule κ (ρ.localOneCocycles A v.place) where
  carrier := {c | c.1 (localTau v) () = s * c.1 (frobL v) ()}
  zero_mem' := by simp
  add_mem' {a b} (ha : _ = _) (hb : _ = _) := by
    change a.1 (localTau v) () + b.1 (localTau v) () = s * (a.1 (frobL v) () + b.1 (frobL v) ())
    rw [ha, hb, mul_add]
  smul_mem' r a (ha : _ = _) := by
    change r * a.1 (localTau v) () = s * (r * a.1 (frobL v) ())
    rw [ha, mul_left_comm]

open Classical in
def LocalCondition (side : Bool) (sl : F.Prime → κ) : Submodule κ (ρ.localOneCocycles A v.place) :=
  if Wild v ∧ up v = side then (ρ.localOneCoboundaries v.place).comap (ρ.localOneCocycles A v.place).subtype
  else if Wild v then ⊤ else line ρ v (sl v)

variable {ρ v}

theorem cobd_line {s : κ} (hv : Deep v) (hs : ρ (tau v) () () - 1 = s * (ρ (frob v) () () - 1))
    (c : ρ.localOneCocycles A v.place) (hc : c.1 ∈ ρ.localOneCoboundaries v.place) : c ∈ line ρ v s := by
  obtain ⟨x, hx⟩ := (mem_B1 ρ v c.1).1 hc
  change _ = _
  rw [hx, hx, localToGlobal_localTau hv, localToGlobal_localFrobenius, hs, mul_assoc]

theorem line_inj (hv : Deep v) {s : κ} {c : ρ.localOneCocycles A v.place} (hc : c ∈ line ρ v s) (h0 : c.1 (frobL v) () = 0) : c = 0 := by
  have hh : IsContCocycle A (ρ.loc v.place).lin ∅ c.1 := c.2
  let H : Subgroup (Loc F.K.toSubgroup v.place) :=
    { carrier := {g | c.1 g = 0}
      one_mem' := hh.one
      mul_mem' := fun {a b} (ha : c.1 a = 0) (hb : c.1 b = 0) => by change c.1 _ = 0; rw [hh.mul, ha, hb, map_zero, add_zero]
      inv_mem' := fun {a} (ha : c.1 a = 0) => by change c.1 _ = 0; rw [hh.inv, ha, map_zero, neg_zero] }
  refine Subtype.ext (funext fun g => loc_top hv H hh.cont.isClosed_zero (funext fun _ => ?_) (funext fun _ => h0) g)
  exact (hc : c.1 (localTau v) () = _).trans (by rw [h0, mul_zero]; rfl)

theorem Triv.B1_eq_bot (h : Triv ρ v) : ρ.localOneCoboundaries v.place = ⊥ := by
  refine eq_bot_iff.2 fun c hc => (Submodule.mem_bot κ).2 ?_
  obtain ⟨x, hx⟩ := (mem_B1 ρ v c).1 hc
  funext g u
  rw [Pi.zero_apply, Pi.zero_apply, hx, h _ (localToGlobal_mem_decomposition v g), sub_self, zero_mul]

variable (hρ : ρ.IsRep A S.set)
include hρ

theorem B1_le : ρ.localOneCoboundaries v.place ≤ ρ.localOneCocycles A v.place := by
  rintro _ ⟨x, rfl⟩
  exact (hρ.isTate v.place).cobd_mem x

theorem finrank_B1' : finrank κ ((ρ.localOneCoboundaries v.place).comap (ρ.localOneCocycles A v.place).subtype) + d0 ρ v = 1 := by
  rw [(Submodule.comapSubtypeEquivOfLe (B1_le hρ)).finrank_eq, finrank_B1]

variable (hd : d0 (ρ.tate A) v = d0 ρ v)
include hd

theorem finrank_localCocycles : FiniteDimensional κ (ρ.localOneCocycles A v.place) ∧
    finrank κ (ρ.localOneCocycles A v.place) = d0 ρ v + (1 + Dual.pDeg F.G v.place) := by
  obtain ⟨h, e⟩ := (hρ.isTate v.place).finrank_contCocycles
  rw [finrank_inv, hd, Fintype.card_unit, mul_one] at e
  exact ⟨h, e⟩

theorem finrank_line {s : κ} (hv : Deep v) (hs : ρ (tau v) () () - 1 = s * (ρ (frob v) () () - 1)) :
    finrank κ (line (A := A) ρ v s) = 1 := by
  classical
  obtain ⟨hf, e⟩ := finrank_localCocycles hρ hd
  have := hf
  have e0 : Dual.pDeg F.G v.place = 0 := if_neg hv.not_wild
  rw [e0, add_zero] at e
  let f : line (A := A) ρ v s →ₗ[κ] κ :=
    { toFun := fun c => c.1.1 (frobL v) (), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have le : finrank κ (line (A := A) ρ v s) ≤ 1 := by
    refine le_trans (LinearMap.finrank_le_finrank_of_injective (f := f) ?_) (finrank_self κ).le
    rw [injective_iff_map_eq_zero]
    exact fun c hc => Subtype.ext (line_inj hv c.2 hc)
  refine le_antisymm le ?_
  by_cases ht : Triv ρ v
  · let q : ρ.localOneCocycles A v.place →ₗ[κ] κ :=
      { toFun := fun c => c.1 (localTau v) () - s * c.1 (frobL v) ()
        map_add' := fun a b => by simp; ring
        map_smul' := fun r a => by simp; ring }
    have hq : ker q = line ρ v s := Submodule.ext fun c => sub_eq_zero
    have h1 := q.finrank_range_add_finrank_ker
    have h2 : finrank κ (range q) ≤ 1 := (Submodule.finrank_le _).trans (finrank_self κ).le
    rw [hq, e, d0, if_pos ht] at h1
    omega
  · have h1 := finrank_B1' (v := v) hρ
    rw [d0, if_neg ht, add_zero] at h1
    rw [← h1]
    exact Submodule.finrank_mono fun c hc => cobd_line hv hs c hc

theorem finrank_localCondition (side : Bool) (sl : F.Prime → κ) (hv : Wild v ∨ Deep v)
    (hs : Deep v → ρ (tau v) () () - 1 = sl v * (ρ (frob v) () () - 1)) :
    finrank κ (LocalCondition (A := A) ρ v side sl) + (if Wild v ∧ up v = side then d0 ρ v else 0) =
      1 + if Wild v ∧ up v = !side then d0 ρ v + Dual.pDeg F.G v.place else 0 := by
  classical
  unfold LocalCondition
  by_cases hw : Wild v
  · by_cases hu : up v = side
    · rw [if_pos ⟨hw, hu⟩, if_pos ⟨hw, hu⟩, finrank_B1' hρ, if_neg]
      rintro ⟨-, h⟩
      rw [hu] at h
      cases side <;> simp at h
    · rw [if_neg (fun h => hu h.2), if_pos hw, if_neg (fun h => hu h.2), if_pos, finrank_top, (finrank_localCocycles hρ hd).2]
      · omega
      · refine ⟨hw, ?_⟩
        revert hu; cases up v <;> cases side <;> simp
  · rw [if_neg (fun h => hw h.1), if_neg hw, if_neg (fun h => hw h.1), if_neg (fun h => hw h.1), add_zero, add_zero]
    have hD := hv.resolve_left hw
    exact finrank_line hρ hd hD (hs hD)

end ArtinAllFieldsProofs.YArrows2
