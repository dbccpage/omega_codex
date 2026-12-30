import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Noise

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Index Model.Noise

variable {I : Index} {M : Model I} {A B : Carrier I} {S : Type*} [Plots I S] {n : I.N}

@[fun_prop] theorem Internal.dim {r : M.Rank} {Y : S → M.Noise A} (h : Internal Y) : Internal fun x => r.dim (Y x) :=
  r.internal.comp h
@[fun_prop] theorem Internal.gap {r : M.Rank} {Y Z : S → M.Noise A} (h : Internal Y) (k : Internal Z) :
    Internal fun x => r.gap (Y x) (Z x) := by unfold Model.Rank.gap; fun_prop

namespace Model.Rank
variable (r : M.Rank)

section
variable (Y Y' Z Z' W : M.Noise A) (V V' : M.Noise B) (f g : A.Hom B)

@[simp] theorem dim_bot : r.dim (⊥ : M.Noise A) = 0 := by
  have := r.dim_map (⊥ : M.Noise A) (.id A)
  simpa using this
theorem dim_nonneg : 0 ≤ r.dim Y := r.dim_bot.ge.trans (r.mono (bot_le (a := Y)))
theorem dim_sup_add_inf : r.dim (Y ⊔ Z) + r.dim (Y ⊓ Z) = r.dim Y + r.dim Z := by
  have inj {A B : Carrier I} (Y : M.Noise A) (f : A.Hom B) (h : ∀ x : M.E A, f x = 0 → x = 0) : r.dim (Y.map f) = r.dim Y := by
    rw [← r.dim_map Y f, (le_bot_iff (a := Y.pull f ⊥)).1 fun x m => mem_bot.2 (h x (mem_bot.1 (Noise.mem_pull.1 m).2)), dim_bot, add_zero]
  have a := r.dim_map (Y.prod Z) ((Hom.id A).coprod (.id A))
  have b := r.dim_map (Y.prod Z) (.fst A A)
  rw [show (Y.prod Z).pull _ ⊥ = (Y ⊓ Z).map ((Hom.id A).prod (-.id A)) from Noise.ext fun z => by
    obtain ⟨x, y, rfl⟩ := exists_couple z
    simp [add_eq_zero_iff_neg_eq]; rintro rfl; simp, inj _ (Hom.prod _ _) (by simp), map_coprod, map_id, map_id] at a
  rw [show (Y.prod Z).pull _ ⊥ = Z.map (.inr A A) from Noise.ext fun z => by
    obtain ⟨x, y, rfl⟩ := exists_couple z
    simp [eq_comm]; rintro rfl; simp [zero_mem], inj _ (.inr A A) (by simp), map_fst] at b
  rw [a, b]
theorem dim_sup_le : r.dim (Y ⊔ Z) ≤ r.dim Y + r.dim Z := by linarith [r.dim_sup_add_inf Y Z, r.dim_nonneg (Y ⊓ Z)]
theorem dim_map_le : r.dim (Y.map f) ≤ r.dim Y := by linarith [r.dim_map Y f, r.dim_nonneg (Y.pull f ⊥)]
theorem dim_map_of_injective {Y : M.Noise A} {f : A.Hom B} (h : ∀ x ∈ Y, f x = 0 → x = 0) : r.dim (Y.map f) = r.dim Y := by
  rw [← r.dim_map Y f, (le_bot_iff (a := Y.pull f ⊥)).1 (by simpa only [le_iff, Noise.mem_pull, mem_bot, and_imp] using h), dim_bot, add_zero]
theorem dim_smul {N : I.Z} (h : N ≠ 0) : r.dim (N • Y) = r.dim Y :=
  r.dim_map_of_injective fun _ _ => (Model.smul_eq_zero h).1
@[simp] theorem dim_prod : r.dim (Y.prod V) = r.dim Y + r.dim V := by
  have := r.dim_sup_add_inf (Y.map (.inl A B)) (V.map (.inr A B))
  rwa [(le_bot_iff (a := Y.map (.inl A B) ⊓ V.map (.inr A B))).1 (by rw [le_iff]; simp; grind), dim_bot, add_zero,
    r.dim_map_of_injective (by simp), r.dim_map_of_injective (by simp)] at this
theorem dim_pull : r.dim (Y.pull f V) + r.dim (Y.map f ⊔ V) = r.dim Y + r.dim V := by
  have := r.dim_map (Y.pull f V) f
  rw [map_pull, show (Y.pull f V).pull f ⊥ = Y.pull f ⊥ from Noise.ext (by simp +contextual [zero_mem])] at this
  linarith [r.dim_map Y f, r.dim_sup_add_inf (Y.map f) V]
theorem dim_β_eq_max (w : I.K) : r.dim (M.β w) = max w 0 :=
  (le_total w 0).elim (fun h => by simp [β_nonpos h, h]) fun h => by simp [r.dim_β h, h]

theorem gap_eq : r.gap Y Z = r.dim Y - r.dim (Y ⊓ Z) := by rw [gap]; linarith [r.dim_sup_add_inf Y Z]
theorem gap_map_eq : r.gap (Y.map f) V = r.dim Y - r.dim (Y.pull f V) := by rw [gap]; linarith [r.dim_pull Y V f]

variable {Y Y' Z Z'} in
@[gcongr] theorem dim_mono (h : Y ≤ Z) : r.dim Y ≤ r.dim Z := r.mono h
variable {Y Z} in
theorem gap_of_le (h : Y ≤ Z) : r.gap Y Z = 0 := by rw [gap, sup_of_le_right h, sub_self]
variable {Y Z} in
theorem gap_of_ge (h : Z ≤ Y) : r.gap Y Z = r.dim Y - r.dim Z := by rw [gap, sup_of_le_left h]
variable {Y Y' Z Z'} in
@[gcongr] theorem gap_mono (h : Y ≤ Y') (k : Z' ≤ Z) : r.gap Y Z ≤ r.gap Y' Z' :=
  le_trans (b := r.gap Y' Z) (by unfold gap; gcongr) (by rw [gap_eq, gap_eq]; gcongr)

theorem gap_comm : r.gap Y Z + r.dim Z = r.gap Z Y + r.dim Y := by simp [gap, sup_comm]
theorem gap_nonneg : 0 ≤ r.gap Y Z := sub_nonneg.2 (r.mono le_sup_right)
theorem gap_le_dim : r.gap Y Z ≤ r.dim Y := sub_le_iff_le_add.2 (r.dim_sup_le Y Z)
theorem dim_le_add_gap : r.dim Y ≤ r.dim Z + r.gap Y Z := by linarith [r.gap_comm Y Z, r.gap_nonneg Z Y]
@[simp] theorem gap_self : r.gap Y Y = 0 := r.gap_of_le le_rfl
@[simp] theorem gap_bot : r.gap Y ⊥ = r.dim Y := by simp [gap]
@[simp] theorem bot_gap : r.gap ⊥ Y = 0 := r.gap_of_le bot_le
theorem gap_triangle : r.gap Y W ≤ r.gap Y Z + r.gap Z W := by
  have a := r.gap_mono (le_refl Y) (le_sup_left (a := Z) (b := W))
  have b := r.mono (sup_le_sup_left (le_sup_right (a := Z) (b := W)) Y)
  simp only [gap] at *; linarith
theorem gap_sup : r.gap (Y ⊔ Y') Z = r.gap Y (Y' ⊔ Z) + r.gap Y' Z := by simp [gap, sup_assoc]
theorem gap_inf : r.gap Y (Z ⊓ Z') = r.gap Y Z + r.gap (Y ⊓ Z) Z' := by simp [gap_eq, inf_assoc]
theorem gap_sup_le : r.gap (Y ⊔ Y') Z ≤ r.gap Y Z + r.gap Y' Z := by rw [gap_sup]; gcongr; exact le_sup_right
theorem gap_inf_le : r.gap Y (Z ⊓ Z') ≤ r.gap Y Z + r.gap Y Z' := by rw [gap_inf]; gcongr; exact inf_le_left
theorem gap_sup_sup : r.gap (Y ⊔ Y') (Z ⊔ Z') ≤ r.gap Y Z + r.gap Y' Z' := (r.gap_sup_le ..).trans (by gcongr <;> simp)
theorem gap_inf_inf : r.gap (Y ⊓ Y') (Z ⊓ Z') ≤ r.gap Y Z + r.gap Y' Z' := (r.gap_inf_le ..).trans (by gcongr <;> simp)
theorem gap_map_le : r.gap (Y.map f) (Z.map f) ≤ r.gap Y Z := by
  rw [gap_map_eq, gap_eq]; gcongr; exact le_pull_iff.2 ⟨inf_le_left, map_mono inf_le_right⟩
theorem gap_smul_le (N : I.Z) : r.gap (N • Y) (N • Z) ≤ r.gap Y Z := r.gap_map_le ..
theorem gap_smul {N : I.Z} (h : N ≠ 0) : r.gap (N • Y) (N • Z) = r.gap Y Z := by simp only [gap, ← Noise.smul_sup, r.dim_smul _ h]
theorem gap_pull_le : r.gap (Y.pull f V) (Z.pull f V') ≤ r.gap Y Z + r.gap V V' := by
  refine (r.gap_mono le_rfl (show Z ⊓ (Y.pull f V).pull f V' ≤ _ by rw [le_iff]; simp +contextual)).trans
    ((r.gap_inf_le ..).trans (add_le_add (r.gap_mono pull_le le_rfl) ?_))
  rw [r.gap_of_ge pull_le, ← gap_map_eq, map_pull]; gcongr; exact inf_le_right
theorem gap_prod : r.gap (Y.prod V) (Z.prod V') = r.gap Y Z + r.gap V V' := by
  simp only [gap_eq, show Y.prod V ⊓ Z.prod V' = (Y ⊓ Z).prod (V ⊓ V') from Noise.ext (by simp; tauto), dim_prod]; ring
theorem gap_add_le : r.gap (Y.map (f + g)) V ≤ r.gap (Y.map f) V + r.gap (Y.map g) V :=
  (r.gap_mono (map_add_le g) le_rfl).trans (r.gap_sup_le ..)

end

section
variable (n) (Y Y' : I.N → M.Noise A) (Z Z' : M.Noise A)

theorem dim_pi (hY : Internal Y := by fun_prop) : r.dim (.pi n Y) = n.sum fun j => r.dim (Y j) := by
  let W (j) := (Y j).map (.single A n j)
  have iW : Internal W := by fun_prop
  refine (n.eq_add_sum (fun k => r.dim (.iSup k W)) (g := fun j => r.dim (Y j)) fun j lt => ?_).trans (by simp [iSup_zero iW])
  have zero : (Noise.iSup j W).map (.eval A n j) ≤ ⊥ :=
    (Noise.map_iSup _).trans_le (Noise.iSup_le fun k h => by rw [map_le_iff]; simp [W, h.ne'])
  have : Noise.iSup j W ⊓ W j = ⊥ := le_bot_iff.1 fun x m => by
    obtain ⟨y, -, rfl⟩ := Noise.mem_map.1 (mem_inf.1 m).2
    obtain rfl : y = 0 := by simpa [lt] using map_le_iff.1 zero _ (mem_inf.1 m).1
    simp
  rw [iSup_succ iW, ← r.dim_map_of_injective (Y := Y j) (f := .single A n j) fun x _ h => by simpa [lt] using congr(Hom.eval A n j $h),
    ← dim_sup_add_inf, this, dim_bot, add_zero]
theorem gap_iSup_le (hY : Internal Y := by fun_prop) : r.gap (.iSup n Y) Z ≤ n.sum fun j => r.gap (Y j) Z := by
  simpa [iSup_zero hY] using n.le_add_sum (fun k => r.gap (.iSup k Y) Z) (g := fun j => r.gap (Y j) Z) fun j _ =>
    iSup_succ (n := j) hY ▸ r.gap_sup_le ..
theorem gap_iInf_le (hY : Internal Y := by fun_prop) :
    r.gap Z' (Z.iInf n Y) ≤ r.gap Z' Z + n.sum fun j => r.gap Z' (Y j) := by
  simpa [iInf_zero hY] using n.le_add_sum (fun k => r.gap Z' (Z.iInf k Y)) (g := fun j => r.gap Z' (Y j)) fun j _ =>
    iInf_succ (n := j) (Z := Z) hY ▸ r.gap_inf_le ..
theorem dim_iInf (hY : Internal Y := by fun_prop) :
    r.dim (Z.iInf n Y) + (n.sum fun j => r.gap (Z.iInf j Y) (Y j)) = r.dim Z := by
  have := n.eq_add_sum (fun k => -r.dim (Z.iInf k Y)) (g := fun j => r.gap (Z.iInf j Y) (Y j)) fun j _ => by
    rw [iInf_succ hY, gap_eq]; ring
  rw [iInf_zero hY] at this; linarith
theorem gap_chain (hY : Internal Y := by fun_prop) : r.gap (Y 0) (Y n) ≤ n.sum fun j => r.gap (Y j) (Y (j + 1)) := by
  simpa using n.le_add_sum (fun k => r.gap (Y 0) (Y k)) (g := fun j => r.gap (Y j) (Y (j + 1))) fun _ _ => r.gap_triangle ..
theorem gap_chain' (hY : Internal Y := by fun_prop) : r.gap (Y n) (Y 0) ≤ n.sum fun j => r.gap (Y (j + 1)) (Y j) := by
  simpa using n.le_add_sum (fun k => r.gap (Y k) (Y 0)) (g := fun j => r.gap (Y (j + 1)) (Y j)) fun j _ =>
    (r.gap_triangle _ (Y j) _).trans_eq (add_comm _ _)

end

structure Same (Y Z : M.Noise A) : Prop where
  le : r.gap Y Z = 0
  ge : r.gap Z Y = 0

namespace Same
variable {r} {Y Y' Z Z' : M.Noise A} {V V' : M.Noise B}

theorem of_le (h : r.gap Y Z ≤ 0) (k : r.gap Z Y ≤ 0) : r.Same Y Z := ⟨h.antisymm (r.gap_nonneg ..), k.antisymm (r.gap_nonneg ..)⟩

protected theorem rfl : r.Same Y Y := ⟨r.gap_self Y, r.gap_self Y⟩
protected theorem symm (h : r.Same Y Z) : r.Same Z Y := ⟨h.2, h.1⟩
protected theorem trans (h : r.Same Y Z) (k : r.Same Z Z') : r.Same Y Z' :=
  ⟨(r.gap_nonneg ..).antisymm' (by linarith [r.gap_triangle Y Z Z', h.1, k.1]),
    (r.gap_nonneg ..).antisymm' (by linarith [r.gap_triangle Z' Z Y, h.2, k.2])⟩
theorem dim_eq (h : r.Same Y Z) : r.dim Y = r.dim Z := by linarith [r.gap_comm Y Z, h.1, h.2]
theorem gap_eq (h : r.Same Y Y') (k : r.Same Z Z') : r.gap Y Z = r.gap Y' Z' := by
  linarith [r.gap_triangle Y Y' Z, r.gap_triangle Y' Z' Z, r.gap_triangle Y' Y Z', r.gap_triangle Y Z Z', h.1, h.2, k.1, k.2]
protected theorem sup (h : r.Same Y Y') (k : r.Same Z Z') : r.Same (Y ⊔ Z) (Y' ⊔ Z') :=
  of_le (by linarith [r.gap_sup_sup Y Z Y' Z', h.1, k.1]) (by linarith [r.gap_sup_sup Y' Z' Y Z, h.2, k.2])
protected theorem inf (h : r.Same Y Y') (k : r.Same Z Z') : r.Same (Y ⊓ Z) (Y' ⊓ Z') :=
  of_le (by linarith [r.gap_inf_inf Y Z Y' Z', h.1, k.1]) (by linarith [r.gap_inf_inf Y' Z' Y Z, h.2, k.2])
protected theorem map (h : r.Same Y Y') (f : A.Hom B) : r.Same (Y.map f) (Y'.map f) :=
  of_le (h.1 ▸ r.gap_map_le ..) (h.2 ▸ r.gap_map_le ..)
protected theorem smul (h : r.Same Y Y') (N : I.Z) : r.Same (N • Y) (N • Y') := h.map _
protected theorem pull (h : r.Same Y Y') (f : A.Hom B) (k : r.Same V V') : r.Same (Y.pull f V) (Y'.pull f V') :=
  of_le (by linarith [r.gap_pull_le Y Y' V V' f, h.1, k.1]) (by linarith [r.gap_pull_le Y' Y V' V f, h.2, k.2])

end Same

def Nearly (Y : M.Noise A) (η : I.K) (P : M.E A → Prop) : Prop := ∃ Z, r.gap Y Z ≤ η ∧ ∀ x ∈ Y, x ∈ Z → P x

section
variable {Y Z : M.Noise A} {V : M.Noise B} {f : A.Hom B} {η η' : I.K} {P Q : M.E A → Prop}

theorem nearly (h : ∀ x ∈ Y, P x) : r.Nearly Y 0 P := ⟨Y, by simp, fun x m _ => h x m⟩
theorem nearly_mem : r.Nearly Y η (· ∈ Z) ↔ r.gap Y Z ≤ η :=
  ⟨fun ⟨W, le, h⟩ => le.trans' (by simp only [gap_eq]; gcongr ?_ - r.dim ?_; rw [le_iff]; simpa +contextual using h),
    fun h => ⟨Z, h, fun _ _ => id⟩⟩
theorem nearly_app_mem : r.Nearly Y η (f · ∈ V) ↔ r.gap (Y.map f) V ≤ η := by
  rw [gap_map_eq, ← r.gap_of_ge pull_le, ← nearly_mem]; simp +contextual [Nearly]

variable {r}

theorem Nearly.mono (h : r.Nearly Y η P) (le : η ≤ η') (k : ∀ x ∈ Y, P x → Q x) : r.Nearly Y η' Q :=
  h.imp fun _ h => ⟨h.1.trans le, fun x a b => k x a (h.2 x a b)⟩
theorem Nearly.and (h : r.Nearly Y η P) (k : r.Nearly Y η' Q) : r.Nearly Y (η + η') fun x => P x ∧ Q x :=
  let ⟨Z, a, h⟩ := h; let ⟨W, b, k⟩ := k
  ⟨Z ⊓ W, (r.gap_inf_le ..).trans (add_le_add a b), fun x m n => (mem_inf.1 n).imp (h x m) (k x m)⟩
theorem Nearly.comp (h : r.Nearly Y η P) (g : B.Hom A) (mem : ∀ x ∈ V, g x ∈ Y) : r.Nearly V η fun x => P (g x) := by
  obtain ⟨Z, le, h⟩ := h
  exact (r.nearly_app_mem.2 ((r.gap_mono (map_le_iff.2 mem) le_rfl).trans le)).mono le_rfl fun x m => h _ (mem x m)
theorem Nearly.map (h : r.Nearly Y η P) (f : A.Hom B) : r.Nearly (Y.map f) η fun y => ∃ x ∈ Y, f x = y ∧ P x :=
  let ⟨Z, le, h⟩ := h
  ⟨(Y ⊓ Z).map f, (r.gap_map_le ..).trans (by simpa [gap_eq] using le), fun _ _ m =>
    let ⟨x, m, e⟩ := Noise.mem_map.1 m; ⟨x, (mem_inf.1 m).1, e, (mem_inf.1 m).elim (h x)⟩⟩

end
end Model.Rank

namespace Model

class Faithful (M : Model I) : Prop where
  le {A : Carrier I} {Y Z : M.Noise A} : (∀ r : M.Rank, r.gap Y Z = 0) → Y ≤ Z

variable [M.Faithful]

theorem Noise.le_of_chain (n : I.N) (Y : I.N → M.Noise A) (h : ∀ j < n, Y j ≤ Y (j + 1)) (hY : Internal Y := by fun_prop) :
    Y 0 ≤ Y n := Faithful.le fun r => (r.gap_nonneg _ _).antisymm' <|
  (r.gap_chain n Y).trans_eq (by rw [n.sum_congr fun j lt => r.gap_of_le (h j lt)]; simp)

theorem Noise.ge_of_chain (n : I.N) (Y : I.N → M.Noise A) (h : ∀ j < n, Y (j + 1) ≤ Y j) (hY : Internal Y := by fun_prop) :
    Y n ≤ Y 0 := Faithful.le fun r => (r.gap_nonneg _ _).antisymm' <|
  (r.gap_chain' n Y).trans_eq (by rw [n.sum_congr fun j lt => r.gap_of_le (h j lt)]; simp)

theorem β_le_iSup {t : I.K} {N : I.N → I.Z} (h : ∀ j < n, N j ≠ 0 ∧ (N (j + 1)).size ≤ (N j).size + t)
    (hN : Internal N := by fun_prop) : M.β (N n).size ≤ M.β (N 0).size ⊔ .iSup n fun j => N j • M.β t :=
  le_sup_left.trans <| Noise.ge_of_chain n (fun k => M.β (N k).size ⊔ .iSup n fun j => N j • M.β t) fun j lt =>
    sup_le ((β_le_smul_sup (w' := t) (h j lt).1 (by linarith [(h j lt).2]) le_rfl).trans
      (sup_le (le_sup_of_le_right (Noise.le_iSup (fun j => N j • M.β t) lt)) le_sup_left)) le_sup_right

end Model
end FiniteCoverTheory.DivisibilityMarkings
