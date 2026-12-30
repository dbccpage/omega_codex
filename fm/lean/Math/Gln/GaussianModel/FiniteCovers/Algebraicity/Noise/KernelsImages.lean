import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.FlagMorphisms
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.SylvesterRank
open scoped FiniteCoverTheory.Flags

noncomputable section
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter

namespace FiniteCoverTheory.DivisibilityMarkings.Fibre
variable {I : Index} {φ : Fibre I} {A B C : FinAb I} {H K : ∀ i, AddSubgroup (A i)}

namespace Flag

theorem quot_congr (h : ∀ᶠ i in I.𝒰, ∀ x, x ∈ H i ↔ x ∈ K i) : φ.quot H = φ.quot K :=
  ((is_quot H).congr (h.mono fun i h => by rw [AddSubgroup.ext h])).unique (is_quot K)

theorem quot_prod (H : ∀ i, AddSubgroup (A i)) (K : ∀ i, AddSubgroup (B i)) :
    φ.quot (A := A.prod B) (fun i => (H i).prod (K i)) = (φ.quot H).oplus (φ.quot K) :=
  (is_quot _).eq ((is_quot H).oplus (is_quot K)) fun _ => (System.oplus_quot ..).symm

theorem move_quot (e : ∀ i, A i ≃+ B i) {K : ∀ i, AddSubgroup (B i)} (h : ∀ i x, e i x ∈ K i ↔ x ∈ H i) :
    ((φ.quot H).move fun i => e i) = φ.quot K :=
  ((is_quot H).move _).eq (is_quot K) fun i => (System.move_quot _ _ (e i)).trans <| congrArg _ <| AddSubgroup.ext fun x => by
    rw [AddSubgroup.mem_map_equiv, ← h, AddEquiv.apply_symm_apply]

theorem quot_snd : φ.quot (fun i => (FinAb.Hom.snd A B i).ker) = (0 : φ.Flag A).oplus (φ.one B (-1)) := by
  rw [← quot_top, ← quot_bot, ← quot_prod]
  exact quot_congr (by simp)

theorem pair_quot_le (Y : φ.Flag A) {Z : φ.Flag B} (h : Z.IsState) (H : ∀ i, AddSubgroup (A.prod B i)) :
    (Y.oplus Z).pair (φ.quot H) ≤ Y.pair (φ.quot fun i => (H i).comap (.inl _ _)) + Z.pair (φ.quot fun i => (H i).map (.snd _ _)) := by
  have e : φ.quot H + φ.quot (fun i => (FinAb.Hom.snd A B i).ker) = φ.quot (A := A.prod B) (fun i => ((H i).comap (.inl _ _)).prod ⊥) +
      φ.quot (A := A.prod B) fun i => .prod ⊤ ((H i).map (.snd _ _)) :=
    ((is_quot _).add (is_quot _)).eq ((is_quot _).add (is_quot _)) fun i => by
      rw [System.quot_add_quot]
      congr 2
      · ext ⟨x, y⟩; simp +contextual [AddSubgroup.mem_prod]
      · rw [AddSubgroup.top_prod, AddSubgroup.comap_map_eq]; rfl
  have := le_pair_add (φ.quot H) (φ.quot fun i => (FinAb.Hom.snd A B i).ker) (Y.oplus Z)
  rw [e, quot_snd, quot_prod, quot_prod, oplus_add_oplus, pair_comm (φ.quot H)] at this
  simp only [quot_top, quot_bot, pair_oplus, add_zero, zero_pair, add_comm (φ.one _ _), (isState_quot _).pair_add_one h] at this
  rw [pair_comm _ Y, pair_comm _ Z, pair_comm _ Z, h.pair_one] at this
  linarith

end Flag

variable (φ) in
@[ext] structure State (A : FinAb I) : Type 1 where
  flag : φ.Flag A
  isState : flag.IsState
  nonneg : Flag.Mor (fun _ x => x) (0 : φ.Flag A) flag

variable (φ) in
def subgroup (H : ∀ i, AddSubgroup (A i)) : φ.State A :=
  ⟨φ.quot H + φ.one A 1, (Flag.isState_quot H).add (Flag.isState_one 1), by
    have : Flag.Mor (fun _ x => x) (φ.quot fun _ => ⊥) (φ.quot H) := Flag.mor_quot (.id A) (by simp)
    simpa using this.sum (Flag.isState_one 1).refl⟩

namespace State
open FinAb

abbrev RepresentsState (Y : φ.State A) (y : φ.Seq A) : Prop := Y.flag.RepresentsFlag y

instance : Bot (φ.State A) := ⟨0, Flag.isState_zero, Flag.isState_zero.refl⟩
instance instOne : One (φ.State A) := ⟨φ.one A 1, Flag.isState_one 1, Flag.one_zero (φ := φ) ▸ Flag.mor_one _ zero_le_one⟩

instance instAdd : Add (φ.State A) := ⟨fun Y Z => ⟨Y.flag + Z.flag, Y.isState.add Z.isState, by simpa using Y.nonneg.sum Z.nonneg⟩⟩
instance : SMul I.K (φ.State A) := ⟨fun t Y => ⟨t • Y.flag, Y.isState.smul t, by simpa using Y.nonneg.smul t⟩⟩

theorem nonneg_oplus {Y : φ.Flag A} {Z : φ.Flag B} : Flag.Mor (A := A.prod B) (fun _ x => x) 0 (Y.oplus Z) ↔
    Flag.Mor (fun _ x => x) (0 : φ.Flag A) Y ∧ Flag.Mor (fun _ x => x) (0 : φ.Flag B) Z := by
  rw [← Flag.mor_oplus, Flag.zero_oplus_zero]

def prod (Y : φ.State A) (Z : φ.State B) : φ.State (A.prod B) :=
  ⟨Y.flag.oplus Z.flag, Flag.isState_oplus.2 ⟨Y.isState, Z.isState⟩, nonneg_oplus.2 ⟨Y.nonneg, Z.nonneg⟩⟩

protected def pair (Y Z : φ.State A) : I.K := Y.flag.pair Z.flag
def dim (Y : φ.State A) : I.K := Y.pair 1

variable {X Y Z N : φ.State A} {Y' Z' : φ.State B} {f : A.Hom B} {a b : I.K}

@[simp] theorem flag_bot : (⊥ : φ.State A).flag = 0 := rfl
@[simp] theorem flag_one : (1 : φ.State A).flag = φ.one A 1 := rfl
@[simp] theorem flag_add : (Y + Z).flag = Y.flag + Z.flag := rfl
@[simp] theorem flag_smul : (a • Y).flag = a • Y.flag := rfl
@[simp] theorem flag_prod : (Y.prod Y').flag = Y.flag.oplus Y'.flag := rfl
theorem flag_subgroup : (φ.subgroup H).flag = φ.quot H + φ.one A 1 := rfl
theorem flag_smul_one (h : 0 ≤ b) : (b • 1 : φ.State A).flag = φ.one A b := by simp [Flag.smul_one h]

@[simp] theorem dim_bot : (⊥ : φ.State A).dim = 0 := Flag.zero_pair
@[simp] theorem dim_one : (1 : φ.State A).dim = A.size := by simp [dim, State.pair]
theorem dim_smul (h : 0 ≤ a) : (a • Y).dim = a * Y.dim := Flag.pair_smul h _ _
@[simp] theorem one_prod_one : (1 : φ.State A).prod (1 : φ.State B) = 1 := State.ext Flag.one_oplus_one
@[simp] theorem pair_prod : (Y.prod Y').pair (Z.prod Z') = Y.pair Z + Y'.pair Z' := Flag.pair_oplus
@[simp] theorem dim_prod : (Y.prod Y').dim = Y.dim + Y'.dim := by rw [dim, ← one_prod_one, pair_prod]; rfl

theorem pair_flag_one (Y : φ.State A) (b : I.K) : Y.flag.pair (φ.one A b) = b * Y.dim := Y.isState.pair_one b

@[simp] theorem dim_add : (Y + Z).dim = Y.dim + Z.dim := by
  have l (b) := Flag.le_pair_add Y.flag Z.flag (φ.one A b)
  simp only [← flag_add, pair_flag_one] at l
  linarith [l 1, l (-1)]

theorem pair_subgroup (Y : φ.State A) (H) : Y.pair (φ.subgroup H) = Y.flag.pair (φ.quot H) + Y.dim := by
  rw [State.pair, Flag.pair_comm, flag_subgroup, (Flag.isState_quot H).pair_add_one Y.isState, Flag.pair_comm, one_mul]; rfl

theorem mor_bot {Ω : Space I} (f : ∀ i, Ω i → A i) (Y : φ.State A) : Flag.Mor f 0 Y.flag :=
  .trans (by simpa using Flag.mor_one (φ := φ) f (le_refl 0)) Y.nonneg

variable (φ) in
@[reducible] def _root_.FiniteCoverTheory.DivisibilityMarkings.Fibre.nullity : Nullity I Unit :=
  have split {A B : FinAb I} {f : A.Hom B} {Y : φ.State A} {Z : φ.State B} (H K) (h : Flag.Mor (fun i => f i) Y.flag Z.flag) :
      Y.pair (φ.subgroup H) + Z.pair (φ.subgroup K) ≤
        Y.pair (φ.subgroup fun i => H i ⊓ (K i).comap (f i)) + Z.pair (φ.subgroup fun i => (H i).map (f i) ⊔ K i) := by
    let L (i) : AddSubgroup (A.prod B i) := ((H i).prod (K i)).comap (addGate (-f i))
    have m (i x) : x ∈ L i ↔ x.1 ∈ H i ∧ x.2 - f i x.1 ∈ K i := by simp [L, AddSubgroup.mem_prod, sub_eq_add_neg]
    have e : (φ.quot (A := A.prod B) fun i => (H i).prod (K i)).move (Ω' := A.toSpace.prod B) (fun i => gate (f i)) = φ.quot L :=
      Flag.move_quot (A := A.prod B) (B := A.prod B) (fun i => addGate (f i)) (by simp [m, AddSubgroup.mem_prod])
    have := Flag.pair_quot_le Y.flag Z.isState L
    rw [← h, ← e, Flag.pair_move, Flag.quot_prod, Flag.pair_oplus,
      Flag.quot_congr (H := fun i => (L i).comap _) (K := fun i => H i ⊓ (K i).comap (f i)) (by simp [m]),
      Flag.quot_congr (H := fun i => (L i).map _) (K := fun i => (H i).map (f i) ⊔ K i)
        (by simp [m, AddSubgroup.mem_sup, ← eq_sub_iff_add_eq'])] at this
    simp only [pair_subgroup]
    linarith
  { Obj := φ.State
    Mor f Y Z := Flag.Mor (fun i => f i) Y.flag Z.flag
    prod := prod
    null _ Y H := Y.pair (φ.subgroup H)
    mor_id Y := Y.isState.refl
    mor_zero _ _ := Flag.mor_zero
    mor_sub h k := (h.add k.neg).congr (by simp [sub_eq_add_neg])
    mor_comp h k := h.comp k
    mor_prod {_ B C _ _ _ Y Z} := ⟨fun h => ⟨Flag.Mor.comp (g := .fst B C) (Flag.mor_fst.2 Y.isState.refl) h,
      Flag.Mor.comp (g := .snd B C) (Flag.mor_snd.2 Z.isState.refl) h⟩, fun h => h.1.prod h.2⟩
    null_bot _ Y := by simp [pair_subgroup, pair_flag_one]
    null_mono {A} _ Y H K h := by
      have := split (f := .id A) (Y := ⊥) K H Y.nonneg
      simp only [pair_subgroup, flag_bot, Flag.zero_pair] at this ⊢
      rw [Flag.quot_congr (H := fun i => _ ⊔ _) (K := K) (h.mono fun i h => by simp [h])] at this
      linarith
    null_prod _ Y Z H K := by simp only [pair_subgroup, Flag.quot_prod, flag_prod, Flag.pair_oplus, dim_prod]; ring
    null_split _ := split }

variable (φ) in
def _root_.FiniteCoverTheory.DivisibilityMarkings.Fibre.elements : FinElements I := φ.nullity.elements

variable (φ) in
abbrev _root_.FiniteCoverTheory.DivisibilityMarkings.Fibre.E (A : FinAb I) := φ.elements.E A

def elts (Y : φ.State A) : AddSubgroup (φ.E A) := φ.nullity.sub Y

private def Def (X : AddSubgroup (φ.E A)) : Prop := φ.nullity.Def X
private def D (X : AddSubgroup (φ.E A)) : I.K := φ.nullity.dim () X

private theorem def_state_elements (Y : φ.State A) : Def Y.elts := Nullity.def_sub (S := φ.nullity) Y
private theorem def_map (Y : φ.State A) (f : A.Hom B) : Def (Y.elts.map (φ.elements.hom f)) := Nullity.Def.map (def_state_elements Y) f
private theorem def_ker (Y : φ.State A) (f : A.Hom B) : Def (Y.elts ⊓ (φ.elements.hom f).ker) := Nullity.Def.ker (def_state_elements Y) f

private theorem eq_of_D {X X' : AddSubgroup (φ.E A)} (h : Def X) (k : Def X') (le : X ≤ X') (e : D X' ≤ D X) : X = X' :=
  Nullity.Def.eq_of_dim h k le fun _ => e

private theorem D_elements_eq_dim (Y : φ.State A) : D Y.elts = Y.dim := (Nullity.dim_sub (S := φ.nullity) () Y).trans (by simp [pair_subgroup])

private theorem D_ker (Y : φ.State A) (f : A.Hom B) : D (Y.elts ⊓ (φ.elements.hom f).ker) = Y.pair (φ.subgroup fun i => (f i).ker) :=
  Nullity.dim_ker (S := φ.nullity) () Y f

private theorem D_map (Y : φ.State A) (f : A.Hom B) : D (Y.elts.map (φ.elements.hom f)) = -Y.flag.pair (φ.quot fun i => (f i).ker) := by
  have : D (Y.elts.map (φ.elements.hom f)) + D (Y.elts ⊓ (φ.elements.hom f).ker) = D Y.elts := Nullity.Def.dim_map (def_state_elements Y) f ()
  rw [D_ker, D_elements_eq_dim, pair_subgroup] at this
  linarith

private theorem app_mem (h : Flag.Mor (fun i => f i) Y.flag Y'.flag) {x} (k : x ∈ Y.elts) : f.app x ∈ Y'.elts :=
  Nullity.app_mem_sub (S := φ.nullity) h k

private theorem mem_elements_prod {x} : x ∈ (Y.prod Y').elts ↔ (Hom.fst A B).app x ∈ Y.elts ∧ (Hom.snd A B).app x ∈ Y'.elts :=
  Nullity.mem_sub_prod (S := φ.nullity)

private theorem sqDist_move_gate_le (h : Flag.Mor (fun _ x => x) Y.flag (φ.one A b)) (hb : 0 ≤ b) (f : A.Hom B) (Z : φ.State B) :
    ((Y.prod Z).flag.move fun i => gate (f i)).sqDist₂ (Y.prod Z).flag ≤
      2 * b * (D ((Y.prod Z).elts.map (φ.elements.hom (f.coprod (.id B)))) - Z.dim) := by
  let W₀ := Y.flag.oplus (Z.flag + φ.one B b)
  let E := b • (0 : φ.Flag A).oplus (φ.one B (-1))
  have fix : Flag.Mor (fun i => f i) Y.flag (Z.flag + φ.one B b) := by
    simpa using (mor_bot (fun i => f i) Z).sum (Flag.Mor.comp (g := f) (Flag.mor_one _ le_rfl) h)
  have e : W₀ + E = Y.flag.oplus Z.flag := by
    simp [W₀, E, Flag.smul_oplus, Flag.smul_one hb, Flag.oplus_add_oplus, Z.isState.add_one_neg]
  have q : (φ.quot fun i => (f.coprod (.id B) i).ker).move (Ω' := A.toSpace.prod B) (fun i => gate (f i)) = _ :=
    (Flag.move_quot (A := A.prod B) (B := A.prod B) (fun i => addGate (f i)) (by simp [AddSubgroup.mem_prod, add_comm])).trans Flag.quot_snd
  have l := Flag.le_pair_add W₀ E ((Y.flag.oplus Z.flag).move fun i => gate (f i))
  have n : (W₀ + E).pair (W₀ + E) = W₀.pair (W₀ + E) + E.pair (W₀ + E) := by
    rw [Flag.pair_add_add, W₀.pair_comm (_ + _), Flag.pair_add_self, E.pair_comm (_ + _), add_comm W₀, Flag.pair_add_self, E.pair_comm W₀]
    ring
  have l₀ : W₀.pair ((Y.flag.oplus Z.flag).move fun i => gate (f i)) = W₀.pair (Y.flag.oplus Z.flag) := by
    conv_lhs => rw [show W₀ = _ from fix.symm, Flag.pair_move]
  have l₁ : E.pair ((Y.flag.oplus Z.flag).move fun i => gate (f i)) =
      b * (Y.flag.oplus Z.flag).pair (φ.quot fun i => (f.coprod (.id B) i).ker) := by
    rw [Flag.pair_smul hb, ← q, Flag.pair_move, Flag.pair_comm]
  have l₂ : E.pair (Y.flag.oplus Z.flag) = -(b * Z.dim) := by simp [E, Flag.pair_smul hb, Flag.pair_comm _ Z.flag, pair_flag_one]
  rw [e] at l n
  rw [D_map, flag_prod, Flag.sqDist₂, Flag.pair_move, Flag.pair_comm (Flag.move _ _)]
  linarith

private theorem mor_of_mem (h : ∀ x ∈ Y.elts, f.app x ∈ Y'.elts) : Flag.Mor (fun i => f i) Y.flag Y'.flag := by
  obtain ⟨b, -, le⟩ := Y.isState.bound
  refine Flag.eq_of_sqDist_nonpos ((sqDist_move_gate_le (le.trans (Flag.mor_one _ (le_abs_self b))) (abs_nonneg b) f Y').trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 ?_)))
  have : (Y.prod Y').elts.map (φ.elements.hom (f.coprod (.id B))) ≤ Y'.elts := by
    rintro _ ⟨x, m, rfl⟩
    simpa using add_mem (h _ (mem_elements_prod.1 m).1) (mem_elements_prod.1 m).2
  exact (Nullity.Def.dim_mono (def_map ..) (def_state_elements Y') this ()).trans_eq (D_elements_eq_dim Y')

instance : SetLike (φ.State A) (φ.E A) where
  coe Y := Y.elts
  coe_injective Y Z h :=
    have e : Y.elts = Z.elts := SetLike.coe_injective h
    State.ext ((mor_of_mem (f := .id A) (by simp [e])).antisymm (mor_of_mem (f := .id A) (by simp [e])))

instance : AddSubgroupClass (φ.State A) (φ.E A) where
  add_mem {Y} := Y.elts.add_mem
  zero_mem Y := Y.elts.zero_mem
  neg_mem {Y} := Y.elts.neg_mem

instance : PartialOrder (φ.State A) := .ofSetLike (φ.State A) (φ.E A)

@[simp] theorem mem_elements₅ {x} : x ∈ Y.elts ↔ x ∈ Y := .rfl
theorem le_iff : Y ≤ Z ↔ ∀ x ∈ Y, x ∈ Z := .rfl
theorem ext_mem (h : ∀ x, x ∈ Y ↔ x ∈ Z) : Y = Z := SetLike.ext h
theorem mor_iff_mem : Flag.Mor (fun i => f i) Y.flag Y'.flag ↔ ∀ x ∈ Y, f.app x ∈ Y' := ⟨fun h _ => app_mem h, mor_of_mem⟩
theorem le_iff_mor : Y ≤ Z ↔ Flag.Mor (fun _ x => x) Y.flag Z.flag := .trans (by simp [le_iff]) (mor_iff_mem (f := .id A)).symm
theorem mem_prod {x} : x ∈ Y.prod Y' ↔ (FinAb.Hom.fst A B).app x ∈ Y ∧ (FinAb.Hom.snd A B).app x ∈ Y' := mem_elements_prod

@[simp] theorem mem_bot {x} : x ∈ (⊥ : φ.State A) ↔ x = 0 := by
  have := eq_of_D (def_ker (⊥ : φ.State A) (.id A)) (def_state_elements ⊥) inf_le_left (by simp [D_elements_eq_dim, D_ker, State.pair])
  exact ⟨fun h => by simpa using (this.ge h).2, fun h => h ▸ zero_mem _⟩

@[simp] theorem bot_add : ⊥ + Y = Y := State.ext (zero_add _)
@[simp] theorem add_bot : Y + ⊥ = Y := State.ext (add_zero _)

instance : OrderBot (φ.State A) where bot_le Y := le_iff_mor.2 Y.nonneg

@[gcongr] theorem add_le_add (h : X ≤ Y) (k : Z ≤ N) : X + Z ≤ Y + N := le_iff_mor.2 ((le_iff_mor.1 h).sum (le_iff_mor.1 k))

theorem app_mem_smul_one (f : A.Hom B) {x} (h : x ∈ (b • 1 : φ.State A)) : f.app x ∈ (b • 1 : φ.State B) :=
  (mor_iff_mem (Y := b • 1) (Y' := b • 1) (f := f)).1 ((Flag.mor_one (φ := φ) (fun i => f i) (le_refl 1)).smul b) x h

theorem max_smul : max a 0 • Y = a • Y := State.ext Flag.max_smul

theorem exists_shift (h : b • 1 ≤ Y) : ∃ Z : φ.State A, Z + b • 1 = Y := by
  rw [← max_smul] at h ⊢
  rw [le_iff_mor, flag_smul_one (le_max_right ..)] at h
  refine ⟨⟨_, Y.isState.add (Flag.isState_one (-max b 0)), by simpa using h.sum (Flag.isState_one (-max b 0)).refl⟩, State.ext ?_⟩
  rw [flag_add, flag_smul_one (le_max_right ..)]
  simp [Y.isState.add_one_add_one]

theorem mor_of_shift (h : Flag.Mor (fun i => f i) (Y + b • 1).flag (Y' + b • 1).flag) : Flag.Mor (fun i => f i) Y.flag Y'.flag := by
  simpa only [← max_smul (a := b), flag_add, flag_smul_one (le_max_right b 0), Y.isState.add_one_neg, Y'.isState.add_one_neg]
    using h.sum (Flag.mor_one _ (le_refl (-max b 0)))

def moveBy (Y : φ.State A) (e : ∀ i, A i ≃+ B i) : φ.State B :=
  ⟨_, Y.isState.move e, ((Flag.mor_move_right e).2 (mor_bot (Ω := B) (fun i => (e i).symm) Y)).congr (by simp)⟩

theorem mem_moveBy {e : ∀ i, A i ≃+ B i} (g : B.Hom A) (h : ∀ i x, e i (g i x) = x) {x} : x ∈ Y.moveBy e ↔ g.app x ∈ Y := by
  refine ⟨(mor_iff_mem (Y := Y.moveBy e) (Y' := Y) (f := g)).1 ((Flag.mor_move (f := fun i => g i) fun i => (e i : A i ≃ B i)).2
    (Y.isState.refl.congr (.of_forall fun i x => (e i).injective (h i _).symm))) x, fun m => ?_⟩
  have := (mor_iff_mem (f := fun i => e i) (Y' := Y.moveBy e)).1 ((Flag.mor_move_right e).2 Y.isState.refl) _ m
  rwa [Hom.app_app (.id B) (.of_forall h), Hom.id_app] at this

private theorem exists_prod {V : φ.State (A.prod B)} (h : ∀ x y, FinElements.pair x y ∈ V → FinElements.pair 0 y ∈ V) :
    ∃ Y Z, V = prod Y Z := by
  let V' := V.moveBy (B := B.prod A) fun _ => .prodComm
  have m {x} := mem_moveBy (Y := V) (B := B.prod A) (e := fun _ => .prodComm) (x := x) (.prod (.snd B A) (.fst B A)) fun _ _ => rfl
  have mix {x y x' y'} (k : FinElements.pair x y ∈ V) (k' : FinElements.pair x' y' ∈ V) : FinElements.pair x y' ∈ V := by
    simpa using add_mem (sub_mem k (h _ _ k)) (h _ _ k')
  have e : (V.prod V').moveBy (B := (A.prod B).prod (B.prod A)) (fun _ => .prodProdProdComm ..) = V.prod V' := ext_mem fun z => by
    let l := Hom.fst (A.prod B) (B.prod A)
    let r := Hom.snd (A.prod B) (B.prod A)
    rw [mem_moveBy ((((Hom.fst A B).comp l).prod ((Hom.fst B A).comp r)).prod (((Hom.snd A B).comp l).prod ((Hom.snd B A).comp r)))
      fun _ _ => by rfl]
    obtain ⟨u, v, rfl⟩ := FinElements.exists_pair z
    obtain ⟨x, y, rfl⟩ := FinElements.exists_pair u
    simp only [mem_prod, V', m, l, r, FinElements.prod_app, Hom.comp_app, FinElements.fst_pair, FinElements.snd_pair]
    constructor <;> exact fun k => ⟨mix k.1 k.2, mix k.2 k.1⟩
  have s : V.flag = V.flag.slice.oplus V'.flag.slice :=
    .trans (.trans Flag.slice_oplus.symm congr(($e.symm).flag.slice)) (Flag.slice_prod V.flag V'.flag)
  have a := Flag.isState_oplus.1 (s ▸ V.isState)
  have b := nonneg_oplus.1 (s ▸ V.nonneg)
  exact ⟨⟨_, a.1, b.1⟩, ⟨_, a.2, b.2⟩, State.ext s⟩

theorem subgroup_snd : φ.subgroup (fun i => (FinAb.Hom.snd A B i).ker) = prod 1 ⊥ := State.ext <| by
  rw [flag_subgroup, Flag.quot_snd, ← Flag.one_oplus_one, Flag.oplus_add_oplus]
  simp

theorem exists_add_eq_prod {V : φ.State (A.prod B)} (le : V ≤ b • 1) : ∃ (Y : φ.State A) (Z : φ.State B),
    (∀ x, x ∈ Y ↔ FinElements.pair x 0 ∈ V) ∧ (∀ y, y ∈ Z ↔ ∃ x, FinElements.pair x y ∈ V) ∧
    V + prod (b • 1) ⊥ = (Y + b • 1).prod Z := by
  obtain ⟨W, hW⟩ : ∃ W, V + prod (b • 1) ⊥ = W := ⟨_, rfl⟩
  have l : V ≤ W := by simpa [hW] using add_le_add (le_refl V) (bot_le (a := prod (b • 1) ⊥))
  have r : prod (b • 1) ⊥ ≤ W := by simpa [hW] using add_le_add (bot_le (a := V)) (le_refl (prod (b • 1) ⊥))
  have e : V.elts.map (φ.elements.hom (.snd A B)) = W.elts.map (φ.elements.hom (.snd A B)) :=
    eq_of_D (def_map ..) (def_map ..) (AddSubgroup.map_mono l) <| by
      grw [D_map, D_map, ← hW, flag_add, ← Flag.le_pair_add, Flag.quot_snd]
      simp
  have back {x y} (h : FinElements.pair x y ∈ W) : ∃ x, FinElements.pair x y ∈ V := by
    obtain ⟨z, m, k⟩ := e.ge ⟨_, h, rfl⟩
    obtain ⟨x', y', rfl⟩ := FinElements.exists_pair z
    obtain rfl : y' = y := by simpa using k
    exact ⟨x', m⟩
  obtain ⟨Y, Z, rfl⟩ := exists_prod (V := W) fun x y h => by
    obtain ⟨x, m⟩ := back h
    have : FinElements.pair x 0 ∈ W := r (by simpa [mem_prod] using app_mem_smul_one (.fst A B) (le m))
    simpa using sub_mem (l m) this
  obtain ⟨Y, rfl⟩ := exists_shift (b := b) (Y := Y) fun x m => by simpa [mem_prod, m] using @r (FinElements.pair x 0)
  have up : (Y + b • 1).prod Z ≤ V + b • 1 := hW ▸ add_le_add le_rfl fun z m => by
    obtain ⟨x, y, rfl⟩ := FinElements.exists_pair z
    obtain ⟨k, rfl⟩ : x ∈ (b • 1 : φ.State A) ∧ y = 0 := by simpa [mem_prod] using m
    simpa using app_mem_smul_one (.inl A B) k
  have inl := (mor_iff_mem (f := .inl A B) (Y := Y) (Y' := V)).1 (mor_of_shift (mor_iff_mem.2 fun x m => up (by simpa [mem_prod] using m)))
  have snd (y) : y ∈ Z ↔ ∃ x, FinElements.pair x y ∈ V :=
    ⟨fun m => back (x := 0) (by simpa [mem_prod]), fun ⟨x, m⟩ => by simpa using (mem_prod.1 (l m)).2⟩
  have ker : (Y.prod ⊥).elts = V.elts ⊓ (φ.elements.hom (.snd A B)).ker := by
    refine eq_of_D (def_state_elements _) (def_ker ..) (fun z m => ?_) ?_
    · obtain ⟨x, y, rfl⟩ := FinElements.exists_pair z
      obtain ⟨k, rfl⟩ : x ∈ Y ∧ y = 0 := by simpa [mem_prod] using m
      simpa using inl x k
    · have : V.elts.map (φ.elements.hom (.snd A B)) = Z.elts := AddSubgroup.ext fun y =>
        ⟨fun ⟨z, m, k⟩ => k ▸ (mem_prod.1 (l m)).2, fun m => let ⟨x, k⟩ := (snd y).1 m; ⟨_, k, by simp⟩⟩
      have a := congrArg D this
      have d := congrArg dim hW
      simp only [D_map, D_elements_eq_dim, D_ker, pair_subgroup, dim_add, dim_prod, dim_bot] at a d ⊢
      linarith
  exact ⟨Y, Z, fun x => by simpa [mem_prod] using SetLike.ext_iff.1 ker (FinElements.pair x 0), snd, hW⟩

theorem exists_le_smul_one (Y : φ.State A) : ∃ b : I.K, 0 ≤ b ∧ Y ≤ b • 1 :=
  let ⟨b, _, le⟩ := Y.isState.bound
  ⟨|b|, abs_nonneg b, le_iff_mor.2 (flag_smul_one (φ := φ) (abs_nonneg b) ▸ le.trans (Flag.mor_one _ (le_abs_self b)))⟩

def shearBy (Y : φ.State A) (f : A.Hom B) (Z : φ.State B) : φ.State (A.prod B) := (Y.prod Z).moveBy fun i => addGate (f i)

@[simp] theorem mem_shearBy {x y} : FinElements.pair x y ∈ Y.shearBy f Y' ↔ x ∈ Y ∧ y - f.app x ∈ Y' := by
  rw [shearBy, mem_moveBy ((Hom.fst A B).prod (.snd A B - f.comp (.fst A B))) (by simp)]
  simp [mem_prod]

private theorem exists_pull (Y : φ.State A) (f : A.Hom B) (Z : φ.State B) : ∃ X : φ.State A, ∀ x, x ∈ X ↔ x ∈ Y ∧ f.app x ∈ Z :=
  let ⟨_, _, le⟩ := exists_le_smul_one (Y.shearBy f Z); let ⟨X, _, h, _⟩ := exists_add_eq_prod le; ⟨X, by simpa using h⟩

private theorem exists_map (Y : φ.State A) (f : A.Hom B) : ∃ X : φ.State B, ∀ x, x ∈ X ↔ ∃ y ∈ Y, f.app y = x :=
  let ⟨_, _, le⟩ := exists_le_smul_one (Y.shearBy f ⊥); let ⟨_, X, _, h, _⟩ := exists_add_eq_prod le
  ⟨X, fun x => by simpa [sub_eq_zero, eq_comm] using h x⟩

def map (Y : φ.State A) (f : A.Hom B) : φ.State B := (exists_map Y f).choose

def pull (Y : φ.State A) (f : A.Hom B) (Z : φ.State B) : φ.State A := (exists_pull Y f Z).choose

theorem mem_map {x} : x ∈ Y.map f ↔ ∃ y ∈ Y, f.app y = x := (exists_map Y f).choose_spec x
@[simp] theorem mem_pull {x} : x ∈ Y.pull f Y' ↔ x ∈ Y ∧ f.app x ∈ Y' := (exists_pull Y f Y').choose_spec x

theorem elements_map : (Y.map f).elts = Y.elts.map (φ.elements.hom f) := AddSubgroup.ext fun _ => mem_map
theorem elements_pull_bot : (Y.pull f ⊥).elts = Y.elts ⊓ (φ.elements.hom f).ker := AddSubgroup.ext (by simp)

theorem dim_strictMono : StrictMono (dim : φ.State A → I.K) := fun Y Z h => not_le.1 fun k =>
  h.not_ge (eq_of_D (def_state_elements Y) (def_state_elements Z) h.le (by rwa [D_elements_eq_dim, D_elements_eq_dim])).ge

theorem dim_ker (Y : φ.State A) (f : A.Hom B) : (Y.pull f ⊥).dim = Y.pair (φ.subgroup fun i => (f i).ker) := by
  rw [← D_elements_eq_dim, elements_pull_bot, D_ker]

theorem dim_map (Y : φ.State A) (f : A.Hom B) : (Y.map f).dim = -Y.flag.pair (φ.quot fun i => (f i).ker) := by
  rw [← D_elements_eq_dim, elements_map, D_map]

theorem sqDist_shear_le_dim (h : Y ≤ b • 1) (hb : 0 ≤ b) (f : A.Hom B) (Z : φ.State B) :
    ((Y.prod Z).flag.move fun i => gate (f i)).sqDist₂ (Y.prod Z).flag ≤ 2 * b * (((Y.prod Z).map (f.coprod (.id B))).dim - Z.dim) := by
  rw [← D_elements_eq_dim, elements_map]
  exact sqDist_move_gate_le (flag_smul_one (φ := φ) hb ▸ le_iff_mor.1 h) hb f Z

theorem mem_of_generic {x : φ.E A}
    (h : ∀ Y : φ.State A, (∀ {B : FinAb I} (f : A.Hom B) (V : φ.State B), f.app x ∈ V → Y.map f ≤ V) → Y ≤ Z) : x ∈ Z := by
  refine Nullity.Def.mem_of_generic (def_state_elements Z) fun X ⟨_, _, Y, g, f, e⟩ k => ?_
  obtain rfl : X = ((pull Y g ⊥).map f).elts := by rw [elements_map, elements_pull_bot]; exact e
  exact h _ fun f V m => elements_map.trans_le (k f (def_state_elements V) m)

attribute [irreducible] map pull elts Fibre.elements

end FiniteCoverTheory.DivisibilityMarkings.Fibre.State
