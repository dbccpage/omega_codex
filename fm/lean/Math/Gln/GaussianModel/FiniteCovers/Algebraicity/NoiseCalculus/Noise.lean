import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Homomorphisms
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.BoxLinearAlgebra

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Index Filter

variable {I : Index} {M : Model I} {A B C : Carrier I} {S : Type*} [Plots I S] {n j : I.N}

namespace Model.Noise

def prod (Y : M.Noise A) (Z : M.Noise B) : M.Noise (A.prod B) := Y.map (.inl A B) ⊔ Z.map (.inr A B)

def iSup (n : I.N) (Y : I.N → M.Noise A) : M.Noise A := M.iSup n Y

def iInf (Z : M.Noise A) (n : I.N) (Y : I.N → M.Noise A) : M.Noise A := Z.pull (.pi n fun _ => .id A) (pi n Y)

section
variable {Y Y' : M.Noise A} {Z Z' : M.Noise B} {f : A.Hom B} {x : M.E A} {N : I.Z}

theorem le_iff : Y ≤ Y' ↔ ∀ x ∈ Y, x ∈ Y' := ⟨fun h _ m => h m, fun h _ m => h _ m⟩
@[ext] theorem ext (h : ∀ x, x ∈ Y ↔ x ∈ Y') : Y = Y' := SetLike.ext h
@[simp] theorem mem_bot : x ∈ (⊥ : M.Noise A) ↔ x = 0 := ⟨fun h => let ⟨y, _, e⟩ := M.mem_map.1 h; e ▸ Hom.zero_app y, (· ▸ zero_mem _)⟩
@[simp] theorem mem_inf : x ∈ Y ⊓ Y' ↔ x ∈ Y ∧ x ∈ Y' := M.mem_pull.trans (by rw [M.hom_id])
theorem mem_sup : x ∈ Y ⊔ Y' ↔ ∃ y ∈ Y, ∃ z ∈ Y', y + z = x := M.mem_sup
theorem mem_sup_left (h : x ∈ Y) : x ∈ Y ⊔ Y' := le_sup_left (a := Y) h
theorem mem_sup_right (h : x ∈ Y') : x ∈ Y ⊔ Y' := le_sup_right (a := Y) h
theorem add_mem_sup {y} (h : x ∈ Y) (k : y ∈ Y') : x + y ∈ Y ⊔ Y' := mem_sup.2 ⟨x, h, y, k, rfl⟩
@[simp] theorem mem_map {z} : z ∈ Y.map f ↔ ∃ y ∈ Y, f y = z := M.mem_map
theorem app_mem_map (f : A.Hom B) (h : x ∈ Y) : f x ∈ Y.map f := mem_map.2 ⟨x, h, rfl⟩
@[simp] theorem mem_pull : x ∈ Y.pull f Z ↔ x ∈ Y ∧ f x ∈ Z := M.mem_pull
theorem smul_def : N • Y = Y.map (N • .id A) := rfl
@[simp] theorem mem_smul : x ∈ N • Y ↔ ∃ y ∈ Y, N • y = x := M.mem_map
theorem smul_mem_smul (N : I.Z) (h : x ∈ Y) : N • x ∈ N • Y := app_mem_map _ h
@[simp] theorem mem_prod {z} : z ∈ Y.prod Z ↔ Hom.fst A B z ∈ Y ∧ Hom.snd A B z ∈ Z := by
  obtain ⟨x, y, rfl⟩ := exists_couple z
  simp [prod, mem_sup]

instance instIsModularLattice : IsModularLattice (M.Noise A) := ⟨fun {X} Y Z le x h => by
  obtain ⟨h, k⟩ := mem_inf.1 h
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 h
  exact add_mem_sup ha (mem_inf.2 ⟨hb, (add_mem_cancel_left (le ha)).1 k⟩)⟩
instance : MulAction I.Z (M.Noise A) where
  one_smul := fun _ => ext (by simp)
  mul_smul := fun _ _ _ => ext (by simp [mul_smul])

theorem map_le_iff : Y.map f ≤ Z ↔ ∀ x ∈ Y, f x ∈ Z := by simp [le_iff]
theorem smul_le_iff : N • Y ≤ Y' ↔ ∀ x ∈ Y, N • x ∈ Y' := map_le_iff
theorem le_pull_iff : Y' ≤ Y.pull f Z ↔ Y' ≤ Y ∧ Y'.map f ≤ Z := by simp [le_iff, forall_and]
theorem pull_le : Y.pull f Z ≤ Y := fun _ h => (mem_pull.1 h).1
theorem map_pull : (Y.pull f Z).map f = Y.map f ⊓ Z := ext fun _ => by simp only [mem_map, mem_pull, mem_inf]; grind
@[gcongr] theorem map_mono (h : Y ≤ Y') : Y.map f ≤ Y'.map f := map_le_iff.2 fun _ m => app_mem_map f (h m)
@[gcongr] theorem pull_mono (h : Y ≤ Y') (k : Z ≤ Z') : Y.pull f Z ≤ Y'.pull f Z' := fun _ m => mem_pull.2 ((mem_pull.1 m).imp (h ·) (k ·))
@[gcongr] theorem smul_mono (h : Y ≤ Y') : N • Y ≤ N • Y' := map_mono h
@[gcongr] theorem prod_mono (h : Y ≤ Y') (k : Z ≤ Z') : Y.prod Z ≤ Y'.prod Z' := sup_le_sup (map_mono h) (map_mono k)
theorem map_congr {g : A.Hom B} (h : ∀ x ∈ Y, f x = g x) : Y.map f = Y.map g := ext fun _ => by simp only [mem_map]; grind
theorem map_map (g : B.Hom C) : (Y.map f).map g = Y.map (g.comp f) := ext (by simp)
@[simp] theorem map_id : Y.map (.id A) = Y := ext (by simp)
@[simp] theorem pull_id : Y.pull (.id A) Y' = Y ⊓ Y' := rfl
@[simp] theorem map_bot : (⊥ : M.Noise A).map f = ⊥ := ext (by simp [eq_comm])
@[simp] theorem map_zero : Y.map (0 : A.Hom B) = ⊥ := le_bot_iff.1 (by rw [map_le_iff]; simp)
@[simp] theorem smul_bot : N • (⊥ : M.Noise A) = ⊥ := map_bot
@[simp] theorem zero_smul : (0 : I.Z) • Y = ⊥ := le_bot_iff.1 (by rw [smul_le_iff]; simp)
theorem map_sup : (Y ⊔ Y').map f = Y.map f ⊔ Y'.map f :=
  le_antisymm (map_le_iff.2 fun _ m => by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 m
    exact Hom.app_add f a b ▸ add_mem_sup (app_mem_map f ha) (app_mem_map f hb)) (sup_le (map_mono le_sup_left) (map_mono le_sup_right))
theorem smul_sup : N • (Y ⊔ Y') = N • Y ⊔ N • Y' := map_sup
theorem map_smul : (N • Y).map f = N • Y.map f := ext (by simp)
theorem map_add_le (g : A.Hom B) : Y.map (f + g) ≤ Y.map f ⊔ Y.map g :=
  map_le_iff.2 fun x m => Hom.add_app f g x ▸ add_mem_sup (app_mem_map f m) (app_mem_map g m)
theorem map_coprod (f : A.Hom C) (g : B.Hom C) : (Y.prod Z).map (f.coprod g) = Y.map f ⊔ Z.map g := by
  rw [prod, map_sup, map_map, map_map]
  congr 1 <;> exact map_congr (by simp)
@[simp] theorem map_fst : (Y.prod Z).map (.fst A B) = Y :=
  le_antisymm (map_le_iff.2 fun _ m => (mem_prod.1 m).1) fun x m => mem_map.2 ⟨couple x 0, by simpa [zero_mem], by simp⟩
@[simp] theorem map_snd : (Y.prod Z).map (.snd A B) = Z :=
  le_antisymm (map_le_iff.2 fun _ m => (mem_prod.1 m).2) fun x m => mem_map.2 ⟨couple 0 x, by simpa [zero_mem], by simp⟩
theorem map_hom_int (Y : M.Noise (int I)) (α : Point (int I)) : Y.map α.hom = α.val • Y := map_congr (by simp)

end

end Model.Noise

namespace Internal
open Model
variable {Y Y' : S → M.Noise A} {Z : S → M.Noise B}

@[fun_prop] theorem noise_internal_sup₂ (h : Internal Y) (k : Internal Y') : Internal fun x => Y x ⊔ Y' x := M.internal_sup.comp₂ h k
@[fun_prop] theorem noise_internal_map₂ {f : S → A.Hom B} (h : Internal Y) (hf : Internal f) : Internal fun x => (Y x).map (f x) :=
  M.internal_map.comp₂ hf h
@[fun_prop] theorem noise_internal_pull₂ {f : S → A.Hom B} (h : Internal Y) (hf : Internal f) (k : Internal Z) :
    Internal fun x => (Y x).pull (f x) (Z x) := M.internal_pull.comp₂ hf (h.prodMk k)
@[fun_prop] theorem noise_internal_inf₂ (h : Internal Y) (k : Internal Y') : Internal fun x => Y x ⊓ Y' x :=
  h.noise_internal_pull₂ (internal_const (Hom.id A)) k
@[fun_prop] theorem noise_internal_smul₂ {N : S → I.Z} (hN : Internal N) (h : Internal Y) : Internal fun x => N x • Y x :=
  h.noise_internal_map₂ (hN.hom_smul (internal_const _))
@[fun_prop] theorem noise_internal_prod₂ (h : Internal Y) (k : Internal Z) : Internal fun x => (Y x).prod (Z x) := by
  unfold Noise.prod; fun_prop

end Internal

namespace Model.Noise

instance : Glues (M.Noise A) := ⟨fun {J} Q f g k hf hg yes no => by
  classical
  have q : InternalSet fun j : I.Seq J => ∀ᶠ i in I.𝒰, Q i (j i) := (indexed_id.map Q).internalSet fun _ => .rfl
  refine ((((Internal.ite q (internal_const 1) (internal_const 0)).noise_internal_smul₂ hf.internal).noise_internal_sup₂
    ((Internal.ite q (internal_const 0) (internal_const 1)).noise_internal_smul₂ hg.internal)).congr fun j => ?_).isPlot
  split_ifs with h
  · simp [yes j h]
  · simp [no j (Ultrafilter.eventually_not.2 h)]⟩

section
variable {Y Y' : I.N → M.Noise A} {Z Z' : M.Noise A}

theorem iSup_le_iff (hY : Internal Y := by fun_prop) : iSup n Y ≤ Z ↔ ∀ j < n, Y j ≤ Z := by
  simpa only [le_iff, iSup] using M.iSup_le hY
theorem iSup_le (h : ∀ j < n, Y j ≤ Z) (hY : Internal Y := by fun_prop) : iSup n Y ≤ Z := (iSup_le_iff hY).2 h
theorem le_iSup (Y : I.N → M.Noise A) (h : j < n) (hY : Internal Y := by fun_prop) : Y j ≤ iSup n Y :=
  (iSup_le_iff hY).1 le_rfl j h
theorem iSup_zero (hY : Internal Y := by fun_prop) : iSup 0 Y = ⊥ := le_bot_iff.1 (iSup_le (by simp))
theorem iSup_succ (hY : Internal Y := by fun_prop) : iSup (n + 1) Y = iSup n Y ⊔ Y n :=
  eq_of_forall_ge_iff fun _ => by simp [iSup_le_iff hY, N.lt_add_one_iff, le_iff_lt_or_eq (α := I.N), or_imp, forall_and]
theorem map_iSup (f : A.Hom B) (hY : Internal Y := by fun_prop) : (iSup n Y).map f = iSup n fun j => (Y j).map f :=
  le_antisymm (le_pull_iff.1 (iSup_le fun _ h => le_pull_iff.2 ⟨le_iSup Y h, le_iSup (fun j => (Y j).map f) h⟩)).2
    (iSup_le fun _ h => map_mono (le_iSup Y h))
theorem smul_iSup (N : I.Z) (hY : Internal Y := by fun_prop) : N • iSup n Y = iSup n fun j => N • Y j := map_iSup _
theorem mem_pi {x} (hY : Internal Y := by fun_prop) : x ∈ pi n Y ↔ ∀ j < n, Hom.eval A n j x ∈ Y j := by
  refine ⟨fun m j _ => map_le_iff.1 ?_ x m, M.mem_pi hY⟩
  refine (map_iSup _).trans_le (iSup_le fun k _ => ?_)
  rw [map_map, map_le_iff]
  intro x m
  rw [Hom.comp_app, Hom.eval_single]
  split_ifs with h
  exacts [h.1 ▸ m, zero_mem _]
theorem map_total (hY : Internal Y := by fun_prop) : (pi n Y).map (.total A n) = iSup n Y :=
  (map_iSup _).trans <| eq_of_forall_ge_iff fun _ => by
    rw [iSup_le_iff, iSup_le_iff]
    exact forall₂_congr fun j lt => by simp [le_iff, Hom.total_single lt]
theorem mem_iInf {x} (hY : Internal Y := by fun_prop) : x ∈ Z.iInf n Y ↔ x ∈ Z ∧ ∀ j < n, x ∈ Y j := by
  rw [iInf, mem_pull, mem_pi hY]
  exact and_congr_right' (forall₂_congr fun j lt => by rw [Hom.eval_pi lt x, Hom.id_app])
theorem iInf_le_left : Z.iInf n Y ≤ Z := pull_le
theorem iInf_le (Y : I.N → M.Noise A) (h : j < n) (hY : Internal Y := by fun_prop) : Z.iInf n Y ≤ Y j :=
  fun _ m => ((mem_iInf hY).1 m).2 j h
theorem le_iInf (k : Z' ≤ Z) (h : ∀ j < n, Z' ≤ Y j) (hY : Internal Y := by fun_prop) : Z' ≤ Z.iInf n Y :=
  fun _ m => (mem_iInf hY).2 ⟨k m, fun j lt => h j lt m⟩
theorem iInf_zero (hY : Internal Y := by fun_prop) : Z.iInf 0 Y = Z := ext (by simp [mem_iInf hY])
theorem iInf_succ (hY : Internal Y := by fun_prop) : Z.iInf (n + 1) Y = Z.iInf n Y ⊓ Y n :=
  ext (by simp [mem_iInf hY, N.lt_add_one_iff, le_iff_lt_or_eq (α := I.N), or_imp, forall_and, and_assoc])
theorem sum_mem {f : I.N → B.Hom A} {x : M.E B} (h : ∀ j < n, f j x ∈ Z) (hf : Internal f := by fun_prop) :
    Hom.sum n f x ∈ Z := by
  refine ((map_total (n := n) (Y := fun _ => Z)).trans_le (iSup_le fun _ _ => le_rfl)) ?_
  rw [Hom.sum, Hom.comp_app]
  exact app_mem_map _ ((mem_pi).2 fun j lt => by rw [Hom.eval_pi lt x]; exact h j lt)

end
end Model.Noise

namespace Internal
open Model
variable {Y' : S → M.Noise A}

@[fun_prop] theorem noise_internal_iSup₂ {n : S → I.N} {Y : S → I.N → M.Noise A} (hn : Internal n)
    (h : Internal fun x : S × I.N => Y x.1 x.2) : Internal fun x => Noise.iSup (n x) (Y x) := .of_seq fun p hp => by
  classical
  obtain ⟨m, le⟩ := (hn.plot hp.isPlot).exists_ge
  refine (M.internal_iSup m (Y := fun x j => if j < n (p x) then Y (p x) j else ⊥) (by fun_prop)).internal.congr fun x =>
    eq_of_forall_ge_iff fun Z => (Noise.iSup_le_iff).trans (.trans (forall_congr' fun j => ?_) (Noise.iSup_le_iff).symm)
  by_cases lt : j < n (p x)
  · simp [lt, lt.trans_le (le x)]
  · simp [lt]
@[fun_prop] theorem noise_internal_pi₂ {Y : S → I.N → M.Noise A} (h : Internal fun x : S × I.N => Y x.1 x.2) :
    Internal fun x => Noise.pi n (Y x) :=
  noise_internal_iSup₂ (Y := fun x j => (Y x j).map (.single A n j)) (internal_const n) (by fun_prop)
@[fun_prop] theorem noise_internal_iInf {n : S → I.N} {Y : S → I.N → M.Noise A} (k : Internal Y') (hn : Internal n)
    (h : Internal fun x : S × I.N => Y x.1 x.2) : Internal fun x => (Y' x).iInf (n x) (Y x) := .of_seq fun p hp => by
  classical
  obtain ⟨m, le⟩ := (hn.plot hp.isPlot).exists_ge
  refine .congr (f := fun x => (Y' (p x)).iInf m fun j => if j < n (p x) then Y (p x) j else Y' (p x))
    (by unfold Noise.iInf; fun_prop) fun x => Noise.ext fun y => ?_
  rw [Noise.mem_iInf, Noise.mem_iInf]
  refine and_congr_right fun mem => forall_congr' fun j => ?_
  by_cases lt : j < n (p x)
  · simp [lt, lt.trans_le (le x)]
  · simp [lt, mem]
@[fun_prop] theorem box {w : A.Widths} {t : S → I.K} (h : Internal t) : Internal fun x => M.box w (t x) :=
  (M.internal_box w).comp h

end Internal

namespace Model
variable {N u : I.Z} {w w' t t' : I.K} {x : M.E (int I)}

open Noise

instance : M.toElements.Separated := ⟨fun {A n x} h => mem_bot.1 <|
  Noise.iSup_le (n := n) (Y := fun j => (⊥ : M.Noise A).map (.single A n j)) (by simp) (by fun_prop)
    ((Noise.mem_pi (Y := fun _ => ⊥)).2 (by simpa using h))⟩

theorem smul_mem (h : x ∈ M.β w) (k : w + N.size ≤ w') : N • x ∈ M.β w' := M.hom_mem h k
theorem smul_β_le (k : w + N.size ≤ w') : N • M.β w ≤ M.β w' := smul_le_iff.2 fun _ h => smul_mem h k
@[gcongr] theorem β_mono (k : w ≤ w') : M.β w ≤ M.β w' := by simpa using smul_β_le (M := M) (N := 1) (by simpa using k)
theorem β_nonpos (k : w ≤ 0) : M.β w = ⊥ := le_bot_iff.1 fun _ h => mem_bot.2 (M.β_zero (β_mono k h))
theorem le_β (Y : M.Noise (int I)) : ∃ w ≥ 0, Y ≤ M.β w :=
  let ⟨t, h⟩ := M.le_box Y
  ⟨_, le_max_right ((0 : (int I).Widths).val (fun _ => some ()) + t) 0, fun x m => β_mono (le_max_left _ _) <| by
    rw [← Hom.id_app x]; exact M.mem_box.1 (h x m) fun _ => some ()⟩

theorem divide (hN : N ≠ 0) (h : x ∈ M.β w) : ∃ y ∈ M.β (w - N.size), ∃ z ∈ M.β N.size, x = N • y + z :=
  M.hom_divide hN (by simpa using h)
theorem cancel (hN : N ≠ 0) (h : N • x ∈ M.β w) : x ∈ M.β (w - N.size) := M.hom_cancel hN (by simpa using h)
theorem β_le_smul_sup (hN : N ≠ 0) (h : w ≤ w' + N.size) (k : N.size ≤ t) : M.β w ≤ N • M.β w' ⊔ M.β t := fun x m => by
  obtain ⟨y, a, z, b, rfl⟩ := divide hN m
  exact add_mem_sup (smul_mem_smul N (β_mono (by linarith) a)) (β_mono k b)
theorem smul_eq_zero {x : M.E A} (hN : N ≠ 0) : N • x = 0 ↔ x = 0 := by
  refine ⟨fun h => proj_ext fun j => ?_, fun h => by simp [h]⟩
  have := cancel (w := 0) (x := Hom.proj A j x) hN (by rw [← Hom.app_smul, h]; simp [zero_mem])
  simpa [β_nonpos (M := M) (neg_nonpos.2 N.size_nonneg)] using this
theorem mem_smul_β (hN : N ≠ 0) : x ∈ N • M.β (w - N.size) ↔ x ∈ M.β w ∧ ∃ y, x = N • y :=
  mem_smul.trans ⟨fun ⟨y, m, e⟩ => ⟨e ▸ smul_mem m (by simp), y, e.symm⟩, fun ⟨m, y, e⟩ => ⟨y, cancel hN (e ▸ m), e.symm⟩⟩

theorem β_le_smul_sup_smul (h : IsCoprime u N) (k : u.size + N.size ≤ w) (hu : w ≤ t + u.size) (hN : w ≤ t' + N.size) :
    M.β w ≤ u • M.β t ⊔ N • M.β t' := fun x m => by
  obtain ⟨a, b, e, -, hb⟩ := Z.bezout_one h
  have split : x = u • a • x + N • b • x := by linear_combination (norm := module) -e • x
  by_cases z : u = 0
  · rw [split, z, _root_.zero_smul, zero_add]
    have : N.size ≤ 0 := by simpa using Z.size_le_of_dvd (Dvd.intro_left b (by simpa [z] using e)) one_ne_zero
    exact mem_sup_right (smul_mem_smul N (smul_mem m (by rw [z, Z.size_zero] at hb; linarith)))
  obtain ⟨y, -, r, hr, d⟩ := divide z (smul_mem (N := b) m le_rfl)
  have e : u • (a • x + N • y) = x - N • r := by linear_combination (norm := module) -split - N • d
  have := cancel z (e ▸ sub_mem m (smul_mem hr k))
  rw [eq_add_of_sub_eq e.symm]
  exact add_mem_sup (smul_mem_smul u (β_mono (by linarith) this)) (smul_mem_smul N (β_mono (by linarith) hr))

theorem mem_box_iff {w : A.Widths} {x : M.E A} : x ∈ M.box w t ↔ ∀ j, Hom.proj A j x ∈ M.β (w.val j + t) := M.mem_box

theorem app_mem_box {w : A.Widths} {w' : B.Widths} (f : A.Hom B) {x} (m : x ∈ M.box w t)
    (h : ∀ i k, (∀ x, B.coord i (f.out i x) k = 0) ∨ ∃ j, w.out i j = w'.out i k ∧ ∀ x, B.coord i (f.out i x) k = A.coord i x j) :
    f x ∈ M.box w' t := mem_box_iff.2 fun k => by
  have (i : I) : ∃ j : Option (A.J i), (∀ x, (k i).elim 0 (B.coord i (f.out i x)) = j.elim 0 (A.coord i x)) ∧
      (j = none ∨ (k i).elim 0 (w'.out i) = j.elim 0 (w.out i)) := by
    rcases k i with _ | k
    · exact ⟨none, fun _ => rfl, .inl rfl⟩
    · exact (h i k).elim (⟨none, ·, .inl rfl⟩) fun ⟨j, a, b⟩ => ⟨j, b, .inr a.symm⟩
  choose j e o using this
  rw [← Hom.comp_app, Hom.app_congr (g := .proj A j) (.of_forall fun i x => by rw [Hom.comp_out, Hom.proj_out, Hom.proj_out, e])]
  rcases (Ultrafilter.eventually_or (f := I.𝒰)).1 (.of_forall o) with o | o
  · rw [Hom.proj_none o]; exact zero_mem _
  · rw [(w'.is_val k).unique (w.is_val j) o]; exact mem_box_iff.1 m j

theorem box_int (w : (int I).Widths) : M.box w t = M.β (w.val (fun _ => some ()) + t) := Noise.ext fun x => by
  refine mem_box_iff.trans ⟨fun h => (Hom.id_app x ▸ h fun _ => some () :), fun h j => ?_⟩
  rcases I.𝒰.em (j · = none) with o | o
  · rw [Hom.proj_none o]; exact zero_mem _
  · have o : ∀ᶠ i in I.𝒰, j i = some () := o.mono fun _ h => (Option.ne_none_iff_exists'.1 h).elim fun _ => id
    rwa [Hom.app_congr (g := .id _) (o.mono fun i o x => by rw [Hom.proj_out, o]; rfl), Hom.id_app,
      (w.is_val j).unique (w.is_val fun _ => some ()) (o.mono fun i o => by rw [o])]

@[simp] theorem box_zero : M.box (0 : (int I).Widths) t = M.β t := 
  (box_int _).trans (congrArg M.β (add_eq_right.2 I.is_zero.eq))
@[simp] theorem box_const : M.box (.const (int I) w) t = M.β (w + t) := 
  (box_int _).trans (congrArg (fun w => M.β (w + t)) w.is_out.eq)
@[simp] theorem box_prod {w : A.Widths} {w' : B.Widths} : M.box (w.prod w') t = (M.box w t).prod (M.box w' t) := by
  refine le_antisymm (fun x m => mem_prod.2 ⟨?_, ?_⟩) (sup_le (map_le_iff.2 fun x m => ?_) (map_le_iff.2 fun x m => ?_)) <;>
    refine app_mem_box _ m fun i k => ?_
  · exact .inr ⟨.inl k, rfl, fun _ => rfl⟩
  · exact .inr ⟨.inr k, rfl, fun _ => rfl⟩
  · exact k.rec (fun k => .inr ⟨k, rfl, fun _ => rfl⟩) fun k => .inl fun _ => congrFun (_root_.map_zero (B.coord i)) k
  · exact k.rec (fun k => .inl fun _ => congrFun (_root_.map_zero (A.coord i)) k) fun k => .inr ⟨k, rfl, fun _ => rfl⟩
@[simp] theorem box_pow {w : A.Widths} : M.box (w.pow n) t = .pi n fun _ => M.box w t := by
  refine le_antisymm (fun x m => (Noise.mem_pi).2 fun j _ => ?_) (Noise.iSup_le fun j _ => map_le_iff.2 fun x m => ?_) <;>
    refine app_mem_box _ m fun i k => ?_ <;> by_cases lt : j.out i < n.out i
  · exact .inr ⟨(⟨_, lt⟩, k), rfl, fun _ => by rw [Hom.eval_out lt]; rfl⟩
  · exact .inl (by simp [Hom.eval, lt])
  · by_cases e : k.1 = ⟨_, lt⟩
    · exact .inr ⟨k.2, rfl, fun _ => by rw [pow_coord, Hom.single_out lt, e, Pi.single_eq_same]⟩
    · exact .inl fun _ => by rw [pow_coord, Hom.single_out lt, Pi.single_eq_of_ne e]; simp
  · exact .inl (by simp only [Hom.single, lt, dite_false, AddMonoidHom.zero_apply]; exact fun _ => congrFun (_root_.map_zero _) k)
theorem smul_box_le {w : A.Widths} (k : t + N.size ≤ t') : N • M.box w t ≤ M.box w t' :=
  smul_le_iff.2 fun x m => mem_box_iff.2 fun j => by rw [Hom.app_smul]; exact smul_mem (mem_box_iff.1 m j) (by linarith)
@[gcongr] theorem box_mono {w : A.Widths} (k : t ≤ t') : M.box w t ≤ M.box w t' := by
  simpa using smul_box_le (M := M) (w := w) (N := 1) (by simpa using k)

theorem mem_box_of_smul {w : A.Widths} {x : M.E A} (hN : N ≠ 0) (h : N • x ∈ M.box w t) : x ∈ M.box w t :=
  mem_box_iff.2 fun j => β_mono (sub_le_self _ N.size_nonneg) (cancel hN (by simpa using mem_box_iff.1 h j))

end Model

@[fun_prop] theorem Internal.β {t : S → I.K} (h : Internal t) : Internal fun x => M.β (t x) :=
  (h.box (w := 0)).congr fun _ => Model.box_zero

end FiniteCoverTheory.DivisibilityMarkings
