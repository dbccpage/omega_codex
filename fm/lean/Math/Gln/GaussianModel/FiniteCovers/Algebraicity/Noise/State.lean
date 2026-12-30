import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.KernelsImages
open scoped FiniteCoverTheory.Flags

noncomputable section
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter

namespace FiniteCoverTheory.DivisibilityMarkings

namespace Slices
variable {S : System} (s : Slices S) {A B : Type} [AddCommGroup A] [AddCommGroup B]

def _root_.FiniteCoverTheory.Shtuka₂.System.parts (S : System) (b : ℝ) (y : S.Flag (A × B)) : S.Flag (A × B) :=
  ((y + S.oplus (S.whole A (-b)) 0) + S.oplus (S.whole A b) 0)

def pull (b : ℝ) (f : A → B) (y : S.Flag A) (z : S.Flag B) : S.Flag A := s.slice (S.parts b (S.move (gate f) (S.oplus y z)))

def push (b : ℝ) (f : A → B) (y : S.Flag A) (z : S.Flag B) : S.Flag B :=
  s.slice (S.move (.prodComm A B) (S.parts b (S.move (gate f) (S.oplus y z))))

end Slices

namespace Fibre.State
variable {I : Index} {φ : Fibre I} {A B C : FinAb I} {X Y Z N : φ.State A} {Y' Z' : φ.State B} {f : A.Hom B} {a b : I.K}

private theorem mem_coprod {f : A.Hom C} {g : B.Hom C} {x} :
    x ∈ (Y.prod Y').map (f.coprod g) ↔ ∃ y ∈ Y, ∃ z ∈ Y', f.app y + g.app z = x := by
  simp only [mem_map, mem_prod, FinElements.coprod_app]
  exact ⟨fun ⟨_, h, e⟩ => ⟨_, h.1, _, h.2, e⟩, fun ⟨y, h, z, k, e⟩ => ⟨FinElements.pair y z, by simp [*]⟩⟩

instance : Lattice (φ.State A) where
  sup Y Z := (Y.prod Z).map (.coprod (.id A) (.id A))
  inf Y Z := Y.pull (.id A) Z
  le_sup_left _ _ x h := mem_coprod.2 ⟨x, h, 0, zero_mem _, by simp⟩
  le_sup_right _ _ x h := mem_coprod.2 ⟨0, zero_mem _, x, h, by simp⟩
  sup_le _ _ _ l r x m := by
    obtain ⟨y, h, z, k, rfl⟩ := mem_coprod.1 m
    simpa using add_mem (l h) (r k)
  inf_le_left _ _ _ h := (mem_pull.1 h).1
  inf_le_right _ _ _ h := by simpa using (mem_pull.1 h).2
  le_inf _ _ _ l r _ h := by simp [l h, r h]

def gap (Y Z : φ.State A) : I.K := (Y ⊔ Z).dim - Z.dim

structure IsSelfPairedStateNoise (Y : φ.State A) : Prop where
  le_one : Y ≤ 1
  pair_self : Y.pair Y = Y.dim

theorem mem_sup {x} : x ∈ Y ⊔ Z ↔ ∃ y ∈ Y, ∃ z ∈ Z, y + z = x := mem_coprod.trans (by simp)
@[simp] theorem mem_inf {x} : x ∈ Y ⊓ Z ↔ x ∈ Y ∧ x ∈ Z := mem_pull.trans (by simp)
theorem app_mem_map (f : A.Hom B) {x} (h : x ∈ Y) : f.app x ∈ Y.map f := mem_map.2 ⟨x, h, rfl⟩
theorem map_le_iff : Y.map f ≤ Y' ↔ ∀ x ∈ Y, f.app x ∈ Y' := by simp [le_iff, mem_map]
theorem mor_iff : Flag.Mor (fun i => f i) Y.flag Y'.flag ↔ Y.map f ≤ Y' := by rw [mor_iff_mem, map_le_iff]
theorem le_pull_iff : Z ≤ Y.pull f Y' ↔ Z ≤ Y ∧ Z.map f ≤ Y' := by rw [map_le_iff]; simp [le_iff, forall_and]
theorem pull_le : Y.pull f Y' ≤ Y := (le_pull_iff.1 le_rfl).1
theorem map_pull : (Y.pull f Y').map f = Y.map f ⊓ Y' := ext_mem (by simp only [mem_map, mem_pull, mem_inf]; grind)
@[gcongr] theorem map_mono (h : Y ≤ Z) : Y.map f ≤ Z.map f := map_le_iff.2 fun _ m => app_mem_map f (h m)
@[gcongr] theorem pull_mono (h : Y ≤ Z) (k : Y' ≤ Z') : Y.pull f Y' ≤ Z.pull f Z' := fun _ m => mem_pull.2 ((mem_pull.1 m).imp (h ·) (k ·))
@[gcongr] theorem prod_mono (h : Y ≤ Z) (k : Y' ≤ Z') : Y.prod Y' ≤ Z.prod Z' := fun _ m => mem_prod.2 ((mem_prod.1 m).imp (h ·) (k ·))
theorem map_congr {g : A.Hom B} (h : ∀ x ∈ Y, f.app x = g.app x) : Y.map f = Y.map g := ext_mem (by simp only [mem_map]; grind)
theorem map_map (g : B.Hom C) : (Y.map f).map g = Y.map (g.comp f) := ext_mem (by simp [mem_map])
@[simp] theorem map_id : Y.map (.id A) = Y := ext_mem (by simp [mem_map])
@[simp] theorem pull_id : Y.pull (.id A) Z = Y ⊓ Z := rfl
@[simp] theorem map_bot : (⊥ : φ.State A).map f = ⊥ := bot_unique (map_le_iff.2 (by simp))
@[simp] protected theorem map_zero : Y.map (0 : A.Hom B) = ⊥ := bot_unique (map_le_iff.2 (by simp))

theorem map_coprod (f : A.Hom C) (g : B.Hom C) : (Y.prod Y').map (f.coprod g) = Y.map f ⊔ Y'.map g :=
  ext_mem fun _ => mem_coprod.trans (by simp [mem_sup, mem_map])

theorem map_sup : (Y ⊔ Z).map f = Y.map f ⊔ Z.map f := (map_map f).trans (.trans (map_congr (by simp)) (map_coprod f f))

theorem map_add_le (g : A.Hom B) : Y.map (f + g) ≤ Y.map f ⊔ Y.map g :=
  map_le_iff.2 fun _ m => mem_sup.2 ⟨_, app_mem_map f m, _, app_mem_map g m, by simp⟩

@[simp] theorem map_fst : (Y.prod Y').map (.fst A B) = Y := by rw [map_congr (g := .coprod (.id A) 0) (by simp), map_coprod]; simp
@[simp] theorem map_snd : (Y.prod Y').map (.snd A B) = Y' := by rw [map_congr (g := .coprod 0 (.id B)) (by simp), map_coprod]; simp

theorem ext_pair {V W : φ.State (A.prod B)} (h : ∀ x y, FinElements.pair x y ∈ V ↔ FinElements.pair x y ∈ W) : V = W :=
  ext_mem fun z => by obtain ⟨x, y, rfl⟩ := FinElements.exists_pair z; exact h x y

theorem map_inl : Y.map (.inl A B) = Y.prod ⊥ := ext_pair (by simp [mem_map, mem_prod, eq_comm])
theorem map_inr : Y'.map (.inr A B) = prod ⊥ Y' := ext_pair (by simp [mem_map, mem_prod, eq_comm, and_comm])
theorem map_le_smul_one (h : Y ≤ b • 1) (f : A.Hom B) : Y.map f ≤ b • 1 := map_le_iff.2 fun _ m => app_mem_smul_one f (h m)

instance instIsModularLattice : IsModularLattice (φ.State A) := ⟨fun {X} Y {Z} le x m => by
  obtain ⟨y, h, z, k, rfl⟩ := mem_sup.1 (mem_inf.1 m).1
  exact mem_sup.2 ⟨y, h, z, mem_inf.2 ⟨k, (add_mem_cancel_left (le h)).1 (mem_inf.1 m).2⟩, rfl⟩⟩

instance : AddCommMagma (φ.State A) where add_comm _ _ := State.ext (add_comm ..)

@[simp] theorem smul_bot : a • (⊥ : φ.State A) = ⊥ := State.ext Flag.smul_zero
@[simp] protected theorem zero_smul : (0 : I.K) • Y = ⊥ := State.ext Flag.zero_smul
@[simp] protected theorem one_smul : (1 : I.K) • Y = Y := State.ext Flag.one_smul
theorem smul_nonpos (h : a ≤ 0) : a • Y = ⊥ := State.ext (Flag.smul_nonpos h)
protected theorem smul_smul (h : 0 ≤ a) : a • b • Y = (a * b) • Y := State.ext (Flag.smul_smul h)
protected theorem smul_add : a • (Y + Z) = a • Y + a • Z := State.ext Flag.smul_add
protected theorem add_smul (h : 0 ≤ a) (k : 0 ≤ b) : (a + b) • Y = a • Y + b • Y := State.ext (Flag.add_smul h k)
theorem smul_prod : a • Y.prod Y' = (a • Y).prod (a • Y') := State.ext Flag.smul_oplus
theorem prod_add_prod : Y.prod Y' + Z.prod Z' = (Y + Z).prod (Y' + Z') := State.ext Flag.oplus_add_oplus

theorem shift_shift (h : 0 ≤ a) (k : 0 ≤ b) : Y + a • 1 + b • 1 = Y + (a + b) • 1 :=
  State.ext (by simp only [flag_add, flag_smul_one, h, k, add_nonneg h k, Y.isState.add_one_add_one])

theorem shift_add : Y + b • 1 + Z = Y + Z + b • 1 :=
  State.ext (by simp only [← max_smul (a := b), flag_add, flag_smul_one (le_max_right b 0), Y.isState.add_one_add Z.isState])

theorem add_smul_one_le_iff : Y + b • 1 ≤ Z + b • 1 ↔ Y ≤ Z :=
  ⟨fun h => le_iff_mor.2 (mor_of_shift (f := .id A) (Y := Y) (Y' := Z) (b := b) (le_iff_mor.1 h)), (add_le_add · le_rfl)⟩

theorem sup_le_add : Y ⊔ Z ≤ Y + Z :=
  sup_le (add_bot.ge.trans (add_le_add le_rfl bot_le)) (bot_add.ge.trans (add_le_add bot_le le_rfl))

theorem mor_map (Y : φ.State A) (f : A.Hom B) : Flag.Mor (fun i => f i) Y.flag (Y.map f).flag := mor_iff.2 le_rfl
theorem add_map_le : (Y + Z).map f ≤ Y.map f + Z.map f := by rw [← mor_iff]; exact (Y.mor_map f).sum (Z.mor_map f)

@[gcongr] theorem smul_le_smul (h : a ≤ b) (k : Y ≤ Z) : a • Y ≤ b • Z := by
  rcases le_total a 0 with l | l
  · simp [smul_nonpos l]
  rw [← add_sub_cancel a b, State.add_smul l (sub_nonneg.2 h)]
  exact .trans (by rw [le_iff_mor]; exact (le_iff_mor.1 k).smul a) (le_sup_left.trans sup_le_add)

protected theorem inv_smul_smul (h : 0 < a) : a⁻¹ • a • Y = Y := by simp [State.smul_smul (inv_pos.2 h).le, h.ne']
protected theorem smul_inv_smul (h : 0 < a) : a • a⁻¹ • Y = Y := by simp [State.smul_smul h.le, h.ne']

theorem smul_le_smul_iff (h : 0 < a) : a • Y ≤ a • Z ↔ Y ≤ Z :=
  ⟨fun k => by simpa only [State.inv_smul_smul h] using smul_le_smul (le_refl a⁻¹) k, smul_le_smul le_rfl⟩

theorem map_smul : (a • Y).map f = a • Y.map f := by
  have le (a : I.K) (Y : φ.State A) : (a • Y).map f ≤ a • Y.map f := by rw [← mor_iff]; exact (Y.mor_map f).smul a
  rcases le_or_gt a 0 with l | l
  · simp [smul_nonpos l]
  exact (le ..).antisymm (by simpa only [State.inv_smul_smul l, State.smul_inv_smul l] using smul_le_smul (le_refl a) (le a⁻¹ (a • Y)))

theorem smul_pull : a • Y.pull f Y' = (a • Y).pull f (a • Y') := by
  rcases le_or_gt a 0 with l | l
  · simpa only [smul_nonpos l] using (bot_unique pull_le).symm
  refine eq_of_forall_le_iff fun X => ?_
  rw [← State.smul_inv_smul (Y := X) l]
  simp only [le_pull_iff, map_smul, smul_le_smul_iff l]

theorem smul_sup : a • (Y ⊔ Z) = a • Y ⊔ a • Z := map_smul.symm.trans (by rw [smul_prod]; rfl)
theorem smul_inf : a • (Y ⊓ Z) = a • Y ⊓ a • Z := smul_pull

theorem shift_sup : Y ⊔ Z + b • 1 = (Y + b • 1) ⊔ (Z + b • 1) := by
  obtain ⟨X, e⟩ := exists_shift (b := b) (Y := (Y + b • 1) ⊔ (Z + b • 1)) (le_sup_of_le_left (le_sup_right.trans sup_le_add))
  refine le_antisymm ?_ (by simp [add_smul_one_le_iff])
  rw [← e, add_smul_one_le_iff]
  simpa [add_smul_one_le_iff] using e.ge

theorem shift_inf : Y ⊓ Z + b • 1 = (Y + b • 1) ⊓ (Z + b • 1) := by
  obtain ⟨X, e⟩ := exists_shift (b := b) (Y := (Y + b • 1) ⊓ (Z + b • 1))
    (le_inf (le_sup_right.trans sup_le_add) (le_sup_right.trans sup_le_add))
  refine le_antisymm (by simp [add_smul_one_le_iff]) ?_
  rw [← e, add_smul_one_le_iff]
  simpa [add_smul_one_le_iff] using e.le

theorem map_eq_moveBy (e : ∀ i, A i ≃+ B i) (h : ∀ i x, f i x = e i x) : Y.map f = Y.moveBy e := ext_mem fun x => by
  rw [mem_moveBy (fun i => (e i).symm) (by simp), mem_map]
  refine ⟨fun ⟨y, m, k⟩ => ?_, fun m => ⟨_, m, ?_⟩⟩
  · rwa [← k, FinAb.Hom.app_app (.id A) (by simp [h]), FinAb.Hom.id_app]
  · rw [FinAb.Hom.app_app (.id B) (by simp [h]), FinAb.Hom.id_app]

theorem flag_map (e : ∀ i, A i ≃+ B i) (Y : φ.State A) : (Y.map fun i => (e i : A i →+ B i)).flag = Y.flag.move fun i => e i :=
  congrArg flag (map_eq_moveBy e fun _ _ => rfl)

theorem flag_shear (V : φ.State (A.prod B)) (f : A.Hom B) :
    (V.map ((FinAb.Hom.fst A B).prod (f.coprod (.id B)))).flag = V.flag.move fun i => gate (f i) :=
  by rw [map_eq_moveBy (A := A.prod B) (B := A.prod B) (fun i => addGate (f i)) (by simp [add_comm])]; rfl

private theorem add_eq {V : φ.State (A.prod B)} (le : V ≤ b • 1) (k : ∀ x, x ∈ Y ↔ (FinAb.Hom.inl A B).app x ∈ V) :
    V + prod (b • 1) ⊥ = (Y + b • 1).prod (V.map (.snd A B)) := by
  obtain ⟨X, Z, l, r, e⟩ := exists_add_eq_prod le
  rw [e, show X = Y from ext_mem (by simp [l, k])]
  exact congrArg _ (ext_mem fun y => (r y).trans ⟨fun ⟨x, m⟩ => mem_map.2 ⟨_, m, by simp⟩, fun m => by
    obtain ⟨z, m, rfl⟩ := mem_map.1 m
    exact ⟨(FinAb.Hom.fst A B).app z, by simpa⟩⟩)

theorem parts_eq {V : φ.State (A.prod B)} (le : V ≤ b • 1) (h : 0 ≤ b) (k : ∀ x, x ∈ Y ↔ (FinAb.Hom.inl A B).app x ∈ V) :
    V.flag + (φ.one A b).oplus (0 : φ.Flag B) + (φ.one A (-b)).oplus (0 : φ.Flag B) = Y.flag.oplus (V.map (.snd A B)).flag := by
  have := congrArg flag (add_eq le k)
  simp only [flag_add, flag_prod, flag_smul_one h, flag_bot] at this
  rw [this, Flag.oplus_add_oplus, Y.isState.add_one_neg, add_zero]

theorem map_shearBy : (Y.shearBy f Z').map (.snd A B) = Y.map f ⊔ Z' := by
  rw [shearBy, ← map_eq_moveBy (f := (FinAb.Hom.fst A B).prod (f.coprod (.id B))) _ (by simp [add_comm]), map_map,
    map_congr (g := f.coprod (.id B)) (by simp), map_coprod, map_id]

theorem prod_le_smul_one (hY : Y ≤ b • 1) (hZ : Z' ≤ b • 1) : Y.prod Z' ≤ b • 1 := by grw [hY, hZ, ← smul_prod, one_prod_one]

theorem shearBy_le (hY : Y ≤ b • 1) (hZ : Z' ≤ b • 1) (f : A.Hom B) : Y.shearBy f Z' ≤ b • 1 := by
  rw [shearBy, ← map_eq_moveBy (f := (FinAb.Hom.fst A B).prod (f.coprod (.id B))) _ (by simp [add_comm])]
  exact map_le_smul_one (prod_le_smul_one hY hZ) _

theorem parts_shearBy (hb : 0 ≤ b) (le : Y.shearBy f Z' ≤ b • 1) :
    (Y.shearBy f Z').flag + (φ.one A b).oplus (0 : φ.Flag B) + (φ.one A (-b)).oplus (0 : φ.Flag B) =
      (Y.pull f Z').flag.oplus (Y.map f ⊔ Z').flag := by
  rw [parts_eq (Y := Y.pull f Z') le hb (by simp), map_shearBy]

private theorem is_parts {y z c} (h : Y.RepresentsState y) (k : Z'.RepresentsState z) (hc : I.IsTameRepresentative c b) (hb : 0 ≤ b) (hY : Y ≤ b • 1) (hZ : Z' ≤ b • 1) (f : A.Hom B) :
    ((Y.pull f Z').flag.oplus (Y.map f ⊔ Z').flag).RepresentsFlag fun i =>
      (φ.S i).parts (c i) ((φ.S i).move (gate (f i)) ((φ.S i).oplus (y i) (z i))) := by
  rw [← parts_shearBy hb (shearBy_le hY hZ f)]
  exact ((((Flag.RepresentsFlag.oplus h k).move (Ω' := A.toSpace.prod B) fun i => gate (f i)).add ((is_one hc).oplus Flag.is_zero)).add
    ((is_one hc.neg).oplus Flag.is_zero)).congr (by simp [System.parts])

theorem is_pull {y z c} (h : Y.RepresentsState y) (k : Z'.RepresentsState z) (hc : I.IsTameRepresentative c b) (hb : 0 ≤ b) (hY : Y ≤ b • 1) (hZ : Z' ≤ b • 1) (f : A.Hom B) :
    (Y.pull f Z').RepresentsState fun i => (φ.slices i).pull (c i) (f i) (y i) (z i) := by
  have := (is_parts h k hc hb hY hZ f).slice
  rwa [Flag.slice_oplus] at this

theorem is_push {y z c} (h : Y.RepresentsState y) (k : Z'.RepresentsState z) (hc : I.IsTameRepresentative c b) (hb : 0 ≤ b) (hY : Y ≤ b • 1) (hZ : Z' ≤ b • 1) (f : A.Hom B) :
    (Y.map f ⊔ Z').RepresentsState fun i => (φ.slices i).push (c i) (f i) (y i) (z i) := by
  have := ((is_parts h k hc hb hY hZ f).move (Ω' := B.toSpace.prod A) fun _ => .prodComm _ _).slice
  rwa [Flag.oplus_comm, Flag.slice_oplus] at this

@[gcongr] theorem dim_mono (h : Y ≤ Z) : Y.dim ≤ Z.dim := dim_strictMono.monotone h
theorem dim_nonneg (Y : φ.State A) : 0 ≤ Y.dim := dim_bot.ge.trans (dim_mono bot_le)
theorem eq_of_dim_le (h : Y ≤ Z) (k : Z.dim ≤ Y.dim) : Y = Z := h.eq_of_not_lt fun l => (dim_strictMono l).not_ge k

theorem dim_map_add_ker (Y : φ.State A) (f : A.Hom B) : (Y.map f).dim + (Y.pull f ⊥).dim = Y.dim := by
  rw [dim_map, dim_ker, pair_subgroup, neg_add_cancel_left]

theorem dim_map_le (Y : φ.State A) (f : A.Hom B) : (Y.map f).dim ≤ Y.dim := by linarith [dim_map_add_ker Y f, dim_nonneg (Y.pull f ⊥)]

theorem dim_map_eq_iff : (Y.map f).dim = Y.dim ↔ ∀ x ∈ Y, f.app x = 0 → x = 0 := by
  rw [← dim_map_add_ker Y f, left_eq_add]
  refine .trans (b := Y.pull f ⊥ ≤ ⊥) ⟨fun h => (eq_of_dim_le bot_le (by simp [h])).ge, fun h => by rw [bot_unique h, dim_bot]⟩ ?_
  simp only [le_iff, mem_pull, mem_bot, and_imp]

theorem dim_moveBy (e : ∀ i, A i ≃+ B i) : (Y.moveBy e).dim = Y.dim := by
  simp only [dim, State.pair, flag_one, moveBy]
  rw [← Flag.move_one (Ω := A) (e := fun i => e i), Flag.pair_move]

theorem dim_split (Y : φ.State A) (f : A.Hom B) (Z) : (Y.pull f Z).dim + (Y.map f ⊔ Z).dim = Y.dim + Z.dim := by
  obtain ⟨b, -, le⟩ := exists_le_smul_one (Y.shearBy f Z)
  have e := congrArg dim (add_eq (Y := Y.pull f Z) le (by simp))
  simp only [dim_add, dim_prod, dim_bot, map_shearBy] at e
  rw [shearBy, dim_moveBy, dim_prod] at e
  linarith

theorem dim_sup_add_inf (Y Z : φ.State A) : (Y ⊔ Z).dim + (Y ⊓ Z).dim = Y.dim + Z.dim := by
  simpa [add_comm] using dim_split Y (.id A) Z

theorem gap_eq (Y Z : φ.State A) : Y.gap Z = Y.dim - (Y ⊓ Z).dim := by rw [gap]; linarith [dim_sup_add_inf Y Z]
theorem gap_nonneg (Y Z : φ.State A) : 0 ≤ Y.gap Z := sub_nonneg.2 (dim_mono le_sup_right)

theorem gap_eq_zero : Y.gap Z = 0 ↔ Y ≤ Z :=
  ⟨fun h => le_sup_left.trans (eq_of_dim_le le_sup_right (sub_eq_zero.1 h).le).ge, fun h => by simp [gap, h]⟩

@[gcongr] theorem gap_mono (h : X ≤ Y) (k : N ≤ Z) : X.gap Z ≤ Y.gap N :=
  le_trans (b := Y.gap Z) (by unfold gap; gcongr) (by simp only [gap_eq]; gcongr)

theorem gap_sup_le (X Y Z : φ.State A) : (X ⊔ Y).gap Z ≤ X.gap Z + Y.gap Z := by
  grw [← gap_mono (le_refl X) (le_sup_right (a := Y) (b := Z))]
  simp [gap, sup_assoc]

theorem gap_triangle (X Y Z : φ.State A) : X.gap Z ≤ X.gap Y + Y.gap Z := by
  grw [← gap_mono (le_refl X) (le_sup_left (a := Y) (b := Z)), gap_mono (le_sup_left (a := X) (b := Y)) (le_refl Z)]
  simp [gap, sup_assoc]

theorem gap_inf_le (X Y Z : φ.State A) : X.gap (Y ⊓ Z) ≤ X.gap Y + X.gap Z := by
  grw [← gap_mono (inf_le_left (a := X) (b := Y)) (le_refl Z)]
  simp [gap_eq, inf_assoc]

theorem gap_map_le (Y Z : φ.State A) (f : A.Hom B) : (Y.map f).gap (Z.map f) ≤ Y.gap Z := by
  have : Y ⊓ Z ≤ Y.pull f (Z.map f) := le_pull_iff.2 ⟨inf_le_left, map_mono inf_le_right⟩
  rw [gap, gap_eq]
  linarith [dim_split Y f (Z.map f), dim_mono this]

theorem sqDist_shear_le_gap (h : Y ≤ b • 1) (hb : 0 ≤ b) (f : A.Hom B) (Z : φ.State B) :
    ((Y.prod Z).flag.move fun i => gate (f i)).sqDist₂ (Y.prod Z).flag ≤ 2 * b * (Y.map f).gap Z := by
  simpa only [map_coprod, map_id, gap] using sqDist_shear_le_dim h hb f Z

@[simp] theorem bot_prod_bot : (⊥ : φ.State A).prod (⊥ : φ.State B) = ⊥ := State.ext Flag.zero_oplus_zero
protected theorem pair_comm (Y Z : φ.State A) : Y.pair Z = Z.pair Y := Flag.pair_comm ..
@[simp] theorem pair_bot : Y.pair ⊥ = 0 := Flag.pair_zero
@[simp] theorem bot_pair : State.pair ⊥ Y = 0 := Flag.zero_pair
@[simp] theorem pair_one : Y.pair 1 = Y.dim := rfl
@[simp] theorem one_pair : State.pair 1 Y = Y.dim := State.pair_comm ..
theorem smul_pair (h : 0 ≤ a) : (a • Y).pair Z = a * Y.pair Z := Flag.pair_smul h ..
theorem pair_smul (h : 0 ≤ a) : Y.pair (a • Z) = a * Y.pair Z := Flag.pair_smul_right h ..

theorem shift_pair (h : 0 ≤ b) : (Y + b • 1).pair Z = Y.pair Z + b * Z.dim := by
  rw [State.pair, flag_add, flag_smul_one h, Y.isState.pair_add_one Z.isState]; rfl

protected theorem pair_add_add (Y Z : φ.State A) : (Y + Z).pair (Y + Z) = Y.pair Y + Z.pair Z + 2 * Y.pair Z := Flag.pair_add_add ..
theorem flag_shearBy : (Y.shearBy f Z').flag = (Y.flag.oplus Z'.flag).move (Ω' := A.toSpace.prod B) fun i => gate (f i) := rfl

theorem pair_self_split (Y : φ.State A) (f : A.Hom B) (Z) :
    (Y.pull f Z).pair (Y.pull f Z) + (Y.map f ⊔ Z).pair (Y.map f ⊔ Z) = Y.pair Y + Z.pair Z := by
  obtain ⟨b, hb, le⟩ := exists_le_smul_one (Y.shearBy f Z)
  have e := congrArg (fun V => V.pair V) (add_eq (Y := Y.pull f Z) le (by simp))
  have k : (Y.shearBy f Z).pair (prod (b • 1) ⊥) = b * (Y.pull f Z).dim := by
    rw [← smul_bot (a := b), ← smul_prod, pair_smul hb, ← subgroup_snd, ← dim_ker,
      show (Y.shearBy f Z).pull (.snd A B) ⊥ = (Y.pull f Z).prod ⊥ from ext_pair (by simp +contextual [mem_prod])]
    simp
  have n : (Y.shearBy f Z).pair (Y.shearBy f Z) = Y.pair Y + Z.pair Z := by simp only [State.pair, flag_shearBy, Flag.pair_move, Flag.pair_oplus]
  simp only [State.pair_add_add, pair_prod, k, n, pair_bot, pair_smul hb, pair_one, map_shearBy] at e
  linarith

theorem pair_le_split {X' : φ.State B} (h : X.map f ≤ X') (Y : φ.State A) (Z : φ.State B) :
    X.pair Y + X'.pair Z ≤ X.pair (Y.pull f Z) + X'.pair (Y.map f ⊔ Z) := by
  obtain ⟨b, hb, le⟩ := exists_le_smul_one (Y.shearBy f Z)
  have e : (Y.shearBy f Z).flag.pair (X.flag.oplus X'.flag) = X.pair Y + X'.pair Z := by
    rw [← mor_iff.2 h, flag_shearBy, Flag.pair_move, Flag.pair_comm, Flag.pair_oplus]; rfl
  rw [← pair_prod (Z := Y.pull f Z), State.pair_comm (X.prod X')]
  change _ ≤ ((Y.pull f Z).flag.oplus _).pair (X.flag.oplus X'.flag)
  grw [← parts_shearBy hb le, ← Flag.le_pair_add, ← Flag.le_pair_add, e]
  simp [Flag.pair_comm _ X.flag, pair_flag_one]

theorem pair_supermodular (h : X ≤ Y) (k : Z ≤ N) : X.pair N + Y.pair Z ≤ X.pair Z + Y.pair N := by
  simpa [k] using pair_le_split (map_id.trans_le h) N Z

@[gcongr] theorem pair_mono (h : X ≤ Y) (k : Z ≤ N) : X.pair Z ≤ Y.pair N :=
  le_trans (b := Y.pair Z) (by simpa using pair_supermodular h (bot_le (a := Z))) (by simpa using pair_supermodular (bot_le (a := Y)) k)

protected theorem pair_nonneg (Y Z : φ.State A) : 0 ≤ Y.pair Z := pair_bot.ge.trans (pair_mono le_rfl bot_le)

theorem is_subgroup (H : ∀ i, AddSubgroup (A i)) :
    (φ.subgroup H).RepresentsState fun i => (((φ.S i).quot (H i)) + ((φ.S i).whole (A i) (-1))) := (is_quot H).add (is_one I.is_one)

theorem subgroup_mono {H H' : ∀ i, AddSubgroup (A i)} (h : ∀ᶠ i in I.𝒰, H i ≤ H' i) : φ.subgroup H ≤ φ.subgroup H' := by
  rw [le_iff_mor, flag_subgroup, flag_subgroup, Flag.quot_congr (K := fun i => H i ⊓ H' i) (h.mono fun i h => by simp [h])]
  exact Flag.Mor.sum (Flag.mor_quot (.id A) fun _ _ m => m.2) (Flag.isState_one 1).refl

theorem subgroup_map_le {H : ∀ i, AddSubgroup (A i)} {H' : ∀ i, AddSubgroup (B i)} (h : ∀ i, ∀ x ∈ H i, f i x ∈ H' i) :
    (φ.subgroup H).map f ≤ φ.subgroup H' := by
  rw [← mor_iff, flag_subgroup, flag_subgroup]
  exact (Flag.mor_quot f h).sum (Flag.mor_one _ le_rfl)

@[simp] theorem subgroup_top : φ.subgroup (A := A) (fun _ => ⊤) = 1 := State.ext (by simp [flag_subgroup])
@[simp] theorem subgroup_bot : φ.subgroup (A := A) (fun _ => ⊥) = ⊥ := State.ext (by simp [flag_subgroup])

theorem is_dim_subgroup (H : ∀ i, AddSubgroup (A i)) : I.IsTameRepresentative (fun i => Real.log (Nat.card (H i)) / I.U i) (φ.subgroup H).dim := by
  rw [← one_pair, pair_subgroup, Flag.pair_comm, dim_one]
  refine (((is_quot H).pair (is_one I.is_one)).add A.is_size).congr (.of_forall fun i => ?_)
  rw [System.pair_quot_whole, ← (H i).card_mul_index, Nat.cast_mul,
    Real.log_mul (mod_cast Nat.card_pos.ne') (mod_cast AddSubgroup.index_ne_zero_of_finite)]
  ring

theorem isSelfPairedNoise_subgroup (H : ∀ i, AddSubgroup (A i)) : (φ.subgroup H).IsSelfPairedStateNoise := by
  refine ⟨(subgroup_mono (by simp)).trans subgroup_top.le, ?_⟩
  rw [pair_subgroup, add_eq_right, flag_subgroup, Flag.pair_add_self, Flag.pair_comm (φ.one _ _)]
  exact ((is_quot H).size.add ((is_quot H).pair (is_one I.is_one))).unique I.is_zero
    (by simp [System.pair_quot_whole, System.size_quot_sq, neg_div])

theorem subgroup_ker (f : A.Hom B) : φ.subgroup (fun i => (f i).ker) = pull 1 f ⊥ :=
  eq_of_dim_le (le_pull_iff.2 ⟨(isSelfPairedNoise_subgroup _).le_one, (subgroup_map_le (by simp)).trans subgroup_bot.le⟩) (by simp [dim_ker])

theorem subgroup_range (f : A.Hom B) : φ.subgroup (fun i => (f i).range) = map 1 f := by
  refine (eq_of_dim_le (subgroup_top (φ := φ) (A := A) ▸ subgroup_map_le (by simp)) ?_).symm
  have a := dim_map_add_ker (1 : φ.State A) f
  have b := ((is_dim_subgroup (φ := φ) fun i => (f i).ker).add (is_dim_subgroup (φ := φ) fun i => (f i).range)).unique A.is_size <|
    .of_forall fun i => by
      rw [← (f i).ker.card_mul_index, AddSubgroup.index_ker, Nat.cast_mul,
        Real.log_mul (mod_cast Nat.card_pos.ne') (mod_cast Nat.card_pos.ne'), add_div]
  rw [← subgroup_ker, dim_one] at a
  linarith

theorem isSelfPairedNoise_bot : (⊥ : φ.State A).IsSelfPairedStateNoise := ⟨bot_le, by simp⟩
theorem isSelfPairedNoise_one : (1 : φ.State A).IsSelfPairedStateNoise := ⟨le_rfl, rfl⟩

private theorem IsSelfPairedStateNoise.split (h : Y.IsSelfPairedStateNoise) (f : A.Hom B) (k : Y'.IsSelfPairedStateNoise) : (Y.pull f Y').IsSelfPairedStateNoise ∧ (Y.map f ⊔ Y').IsSelfPairedStateNoise := by
  have l := (pull_le (f := f) (Y' := Y')).trans h.le_one
  have r : Y.map f ⊔ Y' ≤ 1 := sup_le (by simpa using map_le_smul_one (b := 1) (Y := Y) (by simpa using h.le_one) f) k.le_one
  have a : _ ≤ (Y.pull f Y').dim := pair_mono le_rfl l
  have b : _ ≤ (Y.map f ⊔ Y').dim := pair_mono le_rfl r
  refine ⟨⟨l, ?_⟩, r, ?_⟩ <;> linarith [pair_self_split Y f Y', dim_split Y f Y', h.pair_self, k.pair_self]

theorem IsSelfPairedStateNoise.map (h : Y.IsSelfPairedStateNoise) (f : A.Hom B) : (Y.map f).IsSelfPairedStateNoise := by simpa using (h.split f isSelfPairedNoise_bot).2
theorem IsSelfPairedStateNoise.pull (h : Y.IsSelfPairedStateNoise) (f : A.Hom B) (k : Y'.IsSelfPairedStateNoise) : (Y.pull f Y').IsSelfPairedStateNoise := (h.split f k).1

theorem IsSelfPairedStateNoise.prod (h : Y.IsSelfPairedStateNoise) (k : Y'.IsSelfPairedStateNoise) : (Y.prod Y').IsSelfPairedStateNoise :=
  ⟨(prod_mono h.le_one k.le_one).trans one_prod_one.le, by simp [h.pair_self, k.pair_self]⟩

theorem IsSelfPairedStateNoise.sup (h : Y.IsSelfPairedStateNoise) (k : Z.IsSelfPairedStateNoise) : (Y ⊔ Z).IsSelfPairedStateNoise := (h.prod k).map _
theorem IsSelfPairedStateNoise.inf (h : Y.IsSelfPairedStateNoise) (k : Z.IsSelfPairedStateNoise) : (Y ⊓ Z).IsSelfPairedStateNoise := h.pull _ k

private theorem IsSelfPairedStateNoise.dim_le (h : N.IsSelfPairedStateNoise) (le : Y ≤ b • N) : Y.dim ≤ Y.pair N := by
  have := pair_supermodular (le.trans max_smul.ge) h.le_one
  simp only [smul_pair (le_max_right b 0), pair_one, h.pair_self] at this
  linarith [dim_smul (Y := N) (le_max_right b 0)]

theorem IsSelfPairedStateNoise.pair_eq (h : N.IsSelfPairedStateNoise) (le : Y ≤ b • 1) : Y.pair N = (Y ⊓ b • N).dim := by
  refine le_antisymm ?_ ((h.dim_le inf_le_right).trans (pair_mono inf_le_left le_rfl))
  have s := pair_le_split (map_id (Y := N)).le Y (b • N)
  have l := pair_mono h.le_one (le_refl (Y ⊓ b • N))
  have r := pair_mono (le_refl N) (sup_le le (smul_le_smul le_rfl h.le_one))
  have e : N.pair (b • N) = N.pair (b • 1) := by simp only [← max_smul (a := b), pair_smul (le_max_right b 0), h.pair_self, pair_one]
  simp only [map_id, pull_id, one_pair] at s l
  linarith [Y.pair_comm N]

theorem IsSelfPairedStateNoise.smul_inf (h : N.IsSelfPairedStateNoise) (le : a ≤ b) : b • N ⊓ a • 1 = a • N := by
  refine (eq_of_dim_le (le_inf (smul_le_smul le le_rfl) (smul_le_smul le_rfl h.le_one)) ?_).symm
  grw [h.dim_le inf_le_left, pair_mono inf_le_right le_rfl]
  simp only [← max_smul (a := a), smul_pair (le_max_right a 0), dim_smul (le_max_right a 0), one_pair, le_rfl]

instance : Plots I (φ.State A) where
  IsPlot Y := (IsPlot fun j => (Y j).flag) ∧ ∃ b : I.K, ∀ j, Y j ≤ b • 1
  const Y := ⟨Plots.const _, Y.exists_le_smul_one.imp fun _ h _ => h.2⟩
  comp {_ _ Y _} f e h := ⟨Plots.comp (p := fun j => (Y j).flag) f e h.1, h.2.imp fun _ h _ => h _⟩

section
variable {T : Type*} [Plots I T] {Y Z : T → φ.State A} {Y' : T → φ.State B} {t : T → I.K} {J : I → Type} {p : I.Seq J → T}

private theorem exists_bound (h : Internal Y) (k : Internal Y') (hp : IsPlot p) :
    ∃ b : I.K, 0 ≤ b ∧ (∀ j, Y (p j) ≤ b • 1) ∧ ∀ j, Y' (p j) ≤ b • 1 :=
  let ⟨a, h⟩ := (h.plot hp).2; let ⟨b, k⟩ := (k.plot hp).2
  ⟨max 0 (max a b), by simp, fun j => (h j).trans (smul_le_smul (by simp) le_rfl), fun j => (k j).trans (smul_le_smul (by simp) le_rfl)⟩

@[fun_prop] theorem internal_flag (h : Internal Y) : Internal fun x => (Y x).flag := ⟨fun p => (h.plot p).1⟩

@[fun_prop] theorem internal_pair (h : Internal Y) (k : Internal Z) : Internal fun x => (Y x).pair (Z x) :=
  Flag.internal_pair (internal_flag h) (internal_flag k)

@[fun_prop] theorem internal_dim (h : Internal Y) : Internal fun x => (Y x).dim := internal_pair h (internal_const _)

@[fun_prop] theorem internal_add (h : Internal Y) (k : Internal Z) : Internal fun x => Y x + Z x :=
  ⟨fun p => let ⟨b, hb, l, r⟩ := exists_bound h k p
    ⟨(Flag.internal_add (internal_flag h) (internal_flag k)).plot p, b + b, fun j => (add_le_add (l j) (r j)).trans (State.add_smul hb hb).ge⟩⟩

@[fun_prop] theorem internal_smul (h : Internal t) (k : Internal Y) : Internal fun x => t x • Y x := by
  refine ⟨fun {J q} p => ⟨(Flag.internal_smul h (internal_flag k)).plot p, ?_⟩⟩
  obtain ⟨b, le⟩ := (k.plot p).2
  obtain ⟨g, hg⟩ := h.plot p
  obtain e | ⟨⟨j⟩⟩ := isEmpty_or_nonempty (I.Seq J)
  · exact ⟨0, e.elim⟩
  have : ∀ i, Nonempty (J i) := fun i => ⟨j i⟩
  obtain ⟨c, hc, one, bound⟩ := DivisibilityMarkings.Index.tame_uniform (e := g) fun j => (hg j).tame
  exact ⟨I.st c * b, fun j => (smul_le_smul ((hg j).le hc.is (bound.mono fun _ h => (le_abs_self _).trans (h _))) (le j)).trans
    (State.smul_smul (I.is_zero.le hc.is (.of_forall fun i => zero_le_one.trans (one i)))).le⟩

@[fun_prop] theorem internal_prod (h : Internal Y) (k : Internal Y') : Internal fun x => (Y x).prod (Y' x) :=
  ⟨fun p => let ⟨b, _, l, r⟩ := exists_bound h k p
    ⟨(Flag.internal_oplus (internal_flag h) (internal_flag k)).plot p, b, fun j => prod_le_smul_one (l j) (r j)⟩⟩

theorem internal_map' {f : T → A.Hom B} (h : Internal Y) (k : Indexed f) : Internal fun x => (Y x).map (f x) := by
  refine ⟨fun {J q} p => ?_⟩
  obtain ⟨b, hb, le, -⟩ := exists_bound h h p
  obtain ⟨y, h⟩ := (h.plot p).1
  obtain ⟨g, k⟩ := k.plot p
  refine ⟨⟨fun i j => (φ.slices i).push (b.out i) (g i j) (y i j) 0, fun j => ?_⟩, b, fun j => map_le_smul_one (le j) _⟩
  have := is_push (Z' := ⊥) (h j) Flag.is_zero b.is_out hb (le j) bot_le (f (q j))
  rw [sup_bot_eq] at this
  exact Flag.RepresentsFlag.congr this ((k j).mono fun i k => by rw [k])

theorem internal_pull' {f : T → A.Hom B} (h : Internal Y) (k : Indexed f) (h' : Internal Y') :
    Internal fun x => (Y x).pull (f x) (Y' x) := by
  refine ⟨fun {J q} p => ?_⟩
  obtain ⟨b, hb, l, r⟩ := exists_bound h h' p
  obtain ⟨y, h⟩ := (h.plot p).1
  obtain ⟨z, h'⟩ := (h'.plot p).1
  obtain ⟨g, k⟩ := k.plot p
  exact ⟨⟨fun i j => (φ.slices i).pull (b.out i) (g i j) (y i j) (z i j), fun j =>
    Flag.RepresentsFlag.congr (is_pull (h j) (h' j) b.is_out hb (l j) (r j) (f (q j))) ((k j).mono fun i k => by rw [k])⟩, b, fun j => pull_le.trans (l j)⟩

@[fun_prop] theorem internal_map (f : A.Hom B) (h : Internal Y) : Internal fun x => (Y x).map f := internal_map' h (indexed_const f)

@[fun_prop] theorem internal_pull (f : A.Hom B) (h : Internal Y) (h' : Internal Y') : Internal fun x => (Y x).pull f (Y' x) :=
  internal_pull' h (indexed_const f) h'

@[fun_prop] theorem internal_sup (h : Internal Y) (k : Internal Z) : Internal fun x => Y x ⊔ Z x := internal_map _ (internal_prod h k)
@[fun_prop] theorem internal_inf (h : Internal Y) (k : Internal Z) : Internal fun x => Y x ⊓ Z x := internal_pull _ h k
@[fun_prop] theorem internal_gap (h : Internal Y) (k : Internal Z) : Internal fun x => (Y x).gap (Z x) := by unfold gap; fun_prop

theorem exists_is₂ {V : T → I.N → φ.State A} (h : Internal fun x : T × I.N => V x.1 x.2) (hp : IsPlot p) (n : I.N) :
    ∃ (y : ∀ i, J i → ℕ → (φ.S i).Flag (A i)) (b : I.K), 0 ≤ b ∧
      ∀ x : I.Seq J, ∀ j < n, ((V (p x) j).RepresentsState fun i => y i (x i) (j.out i)) ∧ V (p x) j ≤ b • 1 := by
  let r (x : I.Seq fun i => J i × ℕ) : I.N := .mk (fun i => min (x i).2 (n.out i)) (n.is_out.tame.of_le (.of_forall fun i => by
    rw [Nat.abs_cast]; exact mod_cast min_le_right ..))
  have hr : Internal r := (indexed_id.map fun i (x : J i × ℕ) => min x.2 (n.out i)).internalN fun _ => DivisibilityMarkings.Index.N.out_mk _
  have plot : IsPlot fun x : I.Seq fun i => J i × ℕ => (p fun i => (x i).1, r x) :=
    ⟨Plots.comp (p := p) (fun i (x : J i × ℕ) => x.1) (fun _ => .of_forall fun _ => rfl) hp, hr.isPlot⟩
  obtain ⟨b, hb, le, -⟩ := exists_bound h h plot
  obtain ⟨y, hy⟩ := (h.plot plot).1
  refine ⟨fun i x k => y i (x, k), b, hb, fun x j lt => ?_⟩
  have : r (fun i => (x i, j.out i)) = j := DivisibilityMarkings.Index.N.eq_iff_out.2 <| ((DivisibilityMarkings.Index.N.out_mk _).and (DivisibilityMarkings.Index.N.lt_iff_out.1 lt)).mono
    fun i h => h.1.trans (min_eq_left h.2.le)
  have k := And.intro (hy fun i => (x i, j.out i)) (le fun i => (x i, j.out i))
  dsimp only at k
  rwa [this] at k

end

variable {n : I.N} {V V' : I.N → φ.State A}

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Index.TameLen.sum {e : I → ℕ → ℝ} (h : ∀ j < n, I.TameLen fun i => e i (j.out i)) :
    I.TameLen fun i => ∑ k ∈ .range (n.out i), e i k := by
  simpa only [DivisibilityMarkings.Index.tameLen_iff, Finset.sum_div] using
    (n.is_sum (r := fun i k => e i k / √(I.U i)) fun j lt => (DivisibilityMarkings.Index.tameLen_iff.1 (h j lt)).is).tame

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Index.TinyLen.sum {e : I → ℕ → ℝ} (h : ∀ j < n, I.TinyLen fun i => e i (j.out i)) :
    I.TinyLen fun i => ∑ k ∈ .range (n.out i), e i k := by
  simpa only [DivisibilityMarkings.Index.tinyLen_iff, Finset.sum_div, n.sum_const, mul_zero, DivisibilityMarkings.Index.is_zero_iff] using
    n.is_sum (r := fun i k => e i k / √(I.U i)) fun j lt => DivisibilityMarkings.Index.is_zero_iff.2 (DivisibilityMarkings.Index.tinyLen_iff.1 (h j lt))

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Fibre.Flag.mor_range_sum {Ω : Space I} {Y : φ.Flag Ω} {Z : φ.Flag A} (f : ∀ i, ℕ → Ω i → A i)
    (h : ∀ j < n, Flag.Mor (fun i => f i (j.out i)) Y Z) : Flag.Mor (fun i x => ∑ k ∈ .range (n.out i), f i k x) Y Z :=
  Y.is_out.mor Z.is_out (.sum (e := fun i k => (φ.S i).sheared (f i k) (Y.out i) (Z.out i)) fun j lt => (h j lt).tiny)
    fun _ => System.sheared_sum_le ..

theorem exists_is (h : Internal V) (n : I.N) : ∃ y : ∀ i, ℕ → (φ.S i).Flag (A i), ∀ j < n, (V j).RepresentsState fun i => y i (j.out i) :=
  let ⟨y, _, _, k⟩ := exists_is₂ (V := fun _ : I.N => V) (by fun_prop) (Plots.const (J := fun _ => Unit) 0) n
  ⟨fun i => y i (), fun j lt => (k (fun _ => ()) j lt).1⟩

private def IsPi (n : I.N) (V : I.N → φ.Flag A) (P : φ.Flag (A.pow n)) : Prop :=
  ∃ y : ∀ i, ℕ → (φ.S i).Flag (A i), (∀ j < n, (V j).RepresentsFlag fun i => y i (j.out i)) ∧ P.RepresentsFlag fun i => (φ.S i).pi (y i) (n.out i)

section
variable {V V' : I.N → φ.Flag A} {P P' : φ.Flag (A.pow n)}

private theorem isPi_one (b : I.K) : IsPi n (fun _ => φ.one A b) (φ.one _ b) :=
  ⟨fun i _ => (φ.S i).whole _ (-b.out i), fun _ _ => is_one b.is_out, (is_one b.is_out).congr (by simp)⟩

private theorem IsPi.mor_eval (h : IsPi n V P) {j} (lt : j < n) {Z : φ.Flag A} (k : Flag.Mor (fun _ x => x) (V j) Z) :
    Flag.Mor (fun i => FinAb.Hom.eval A n j i) P Z := by
  obtain ⟨y, hy, h⟩ := h
  refine (h.mor_iff Z.is_out).2 ((((hy j lt).mor_iff Z.is_out).1 k).mono ((DivisibilityMarkings.Index.N.lt_iff_out.1 lt).mono fun i lt => ?_))
  rw [← (φ.S i).sheared_eval (fun x => x) _ _ _ (φ.exact i) ⟨_, lt⟩, FinAb.Hom.eval, dite_eq_left lt]
  rfl

private theorem IsPi.mor (h : IsPi n V P) {Ω : Space I} {Z : φ.Flag Ω} {f : ∀ i, Ω i → A.pow n i}
    (k : ∀ j < n, Flag.Mor (fun i x => FinAb.Hom.eval A n j i (f i x)) Z (V j)) : Flag.Mor f Z P := by
  obtain ⟨y, hy, h⟩ := h
  refine Z.is_out.mor h (.sum (n := n) (e := fun i k => (φ.S i).sheared (fun x =>
    (if h : k < n.out i then Pi.evalAddMonoidHom (fun _ : Fin _ => A i) ⟨k, h⟩ else 0) (f i x)) (Z.out i) (y i k))
      fun j lt => (Z.is_out.mor_iff (hy j lt)).1 (k j lt)) fun i => ?_
  simpa [Finset.sum_range] using (φ.S i).sheared_pi_le (Z.out i) (y i) _ (φ.exact i) (f i)

private theorem IsPi.mono (h : IsPi n V P) (h' : IsPi n V' P') (k : ∀ j < n, Flag.Mor (fun _ x => x) (V j) (V' j)) :
    Flag.Mor (fun _ x => x) P P' := h'.mor fun j lt => h.mor_eval lt (k j lt)

private theorem IsPi.pair_eq (h : IsPi n V P) (h' : IsPi n V' P') : P.pair P' = n.sum fun j => (V j).pair (V' j) := by
  obtain ⟨y, hy, h⟩ := h
  obtain ⟨z, hz, h'⟩ := h'
  simpa using ((h.pair h').sub (h.len_mul h')).unique (n.is_sum (r := fun i k => GaussianFoundations.Flag.pair (y i k) (z i k) / I.U i -
    GaussianFoundations.Flag.mean (y i k) * GaussianFoundations.Flag.mean (z i k) / I.U i) fun j lt => ((hy j lt).pair (hz j lt)).sub ((hy j lt).len_mul (hz j lt)))
    (.of_forall fun i => by simp only [← sub_div, ← Finset.sum_div, (φ.S i).pair_pi _ _ _ (φ.exact i)])

end

private theorem exists_pi (h : Internal V) (n : I.N) : ∃ P : φ.State (A.pow n), IsPi n (fun j => (V j).flag) P.flag := by
  obtain ⟨y, b, hb, k⟩ := exists_is₂ (V := fun _ : I.N => V) (by fun_prop) (Plots.const (J := fun _ => Unit) 0) n
  replace k := k fun _ => ()
  have t : φ.Tame (Ω := A.pow n) fun i => (φ.S i).pi (y i ()) (n.out i) :=
    ⟨(DivisibilityMarkings.Index.TameLen.sum (e := fun i k => ‖y i () k‖) fun j lt => (k j lt).1.tame.size).le (fun _ => GaussianFoundations.Flag.norm_nonneg _) fun i => by
      simpa [FiniteCoverTheory.Flags.norm_eq_dist] using (φ.S i).dist_pi_le (y i ()) (fun _ => 0) (n.out i), by
      simpa only [System.len_pi] using DivisibilityMarkings.Index.TinyLen.sum (e := fun i k => GaussianFoundations.Flag.mean (y i () k)) fun j lt => (k j lt).1.tame.len⟩
  have p : IsPi n (fun j => (V j).flag) _ := ⟨_, fun j lt => (k j lt).1, t.is⟩
  have pos := (isPi_one 0).mono p fun j _ => by simpa using (V j).nonneg
  refine ⟨⟨_, ⟨p.mono p fun j _ => (V j).isState.refl, ⟨b, (Flag.mor_one _ (neg_nonpos.2 hb)).trans pos,
    p.mono (isPi_one b) fun j lt => flag_smul_one (φ := φ) hb ▸ le_iff_mor.1 (k j lt).2⟩, ?_⟩, by simpa using pos⟩, p⟩
  simp only [p.pair_eq (isPi_one _), pair_flag_one]
  rw [← n.sum_add]
  simp

open Classical in
def pi (n : I.N) (Y : I.N → φ.State A) : φ.State (A.pow n) := if h : Internal Y then (exists_pi h n).choose else ⊥

private theorem isPi (h : Internal V) : IsPi n (fun j => (V j).flag) (pi n V).flag := by
  rw [pi, dite_eq_left h]; exact (exists_pi h n).choose_spec

attribute [irreducible] pi

theorem is_pi {y : ∀ i, ℕ → (φ.S i).Flag (A i)} (h : Internal V) (k : ∀ j < n, (V j).RepresentsState fun i => y i (j.out i)) :
    (pi n V).RepresentsState fun i => (φ.S i).pi (y i) (n.out i) :=
  let ⟨z, hz, p⟩ := isPi (n := n) h
  p.of_near (.of_le (.sum (e := fun i k => dist (z i k) (y i k)) fun j lt => ((hz j lt).eq_iff (k j lt)).1 rfl) fun i => (φ.S i).dist_pi_le ..)

theorem mem_pi (h : Internal V) {x} : x ∈ pi n V ↔ ∀ j < n, (FinAb.Hom.eval A n j).app x ∈ V j :=
  ⟨fun m j lt => (mor_iff_mem (f := .eval A n j)).1 ((isPi h).mor_eval lt (V j).isState.refl) x m, fun m =>
    mem_of_generic fun _ k => le_iff_mor.2 ((isPi h).mor fun j lt => mor_iff.2 (k _ _ (m j lt)))⟩

theorem pi_le_iff (h : Internal V) {Z} : pi n V ≤ Z ↔ ∀ j < n, (V j).map (.single A n j) ≤ Z := by
  refine ⟨fun le j lt => map_le_iff.2 fun x m => le ((mem_pi h).2 fun k lt' => ?_), fun k => le_iff_mor.2 ?_⟩
  · have a := DivisibilityMarkings.Index.N.lt_iff_out.1 lt
    by_cases e : k = j
    · rwa [e, FinAb.Hom.app_app (.id A) (a.mono fun i a => by simp [FinAb.Hom.eval, FinAb.Hom.single, a]), FinAb.Hom.id_app]
    rw [FinAb.Hom.app_app 0, FinAb.Hom.zero_app]
    · exact zero_mem _
    filter_upwards [a, DivisibilityMarkings.Index.N.lt_iff_out.1 lt', Ultrafilter.eventually_not.2 (DivisibilityMarkings.Index.N.eq_iff_out.not.1 e)] with i a b c
    simp [FinAb.Hom.eval, FinAb.Hom.single, a, b, c]
  · refine (Flag.mor_range_sum (n := n) (Ω := A.pow n) (A := A.pow n) (fun i k x l => if l = k then x l else 0) fun j lt =>
      ((mor_iff.2 (k j lt)).comp ((isPi h).mor_eval lt (V j).isState.refl)).congr
        ((DivisibilityMarkings.Index.N.lt_iff_out.1 lt).mono fun i a x => funext fun l => ?_)).congr (.of_forall fun i x => funext (by simp))
    simp only [FinAb.Hom.eval, FinAb.Hom.single, a, dite_true, AddMonoidHom.single_apply, Pi.evalAddMonoidHom_apply, Pi.single_apply]
    grind

theorem pair_pi (h : Internal V) (k : Internal V') : (pi n V).pair (pi n V') = n.sum fun j => (V j).pair (V' j) := (isPi h).pair_eq (isPi k)
theorem dim_pi (h : Internal V) : (pi n V).dim = n.sum fun j => (V j).dim := (isPi h).pair_eq (isPi_one 1)

theorem pi_le_smul_one (h : Internal V) (k : ∀ j < n, V j ≤ b • 1) : pi n V ≤ b • 1 :=
  (pi_le_iff h).2 fun j lt => map_le_smul_one (k j lt) _

theorem isSelfPairedNoise_pi (h : Internal V) (k : ∀ j < n, (V j).IsSelfPairedStateNoise) : (pi n V).IsSelfPairedStateNoise :=
  ⟨by simpa using pi_le_smul_one (b := 1) h fun j lt => by simpa using (k j lt).le_one, by
    rw [pair_pi h h, dim_pi h]; exact n.sum_congr fun j lt => (k j lt).pair_self⟩

@[fun_prop] theorem internal_pi {T : Type*} [Plots I T] {V : T → I.N → φ.State A} (n : I.N)
    (h : Internal fun x : T × I.N => V x.1 x.2) : Internal fun x => pi n (V x) := by
  have i (x) : Internal (V x) := h.comp₂ (internal_const x) internal_id
  refine ⟨fun p => ?_⟩
  obtain ⟨y, b, -, k⟩ := exists_is₂ h p n
  exact ⟨⟨fun i x => (φ.S i).pi (y i x) _, fun x => is_pi (y := fun i => y i (x i)) (i _) fun j lt => (k x j lt).1⟩, b,
    fun x => pi_le_smul_one (i _) fun j lt => (k x j lt).2⟩

end Fibre.State
end FiniteCoverTheory.DivisibilityMarkings
