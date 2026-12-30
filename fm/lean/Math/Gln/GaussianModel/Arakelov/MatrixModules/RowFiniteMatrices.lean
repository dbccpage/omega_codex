import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace Arakelov
open Function
open scoped Classical

structure Rows (α A : Type) [CommRing A] where
  row : α → α →₀ A

namespace Rows
variable {α β γ A B : Type} [CommRing A] [CommRing B]

@[ext] theorem ext {f g : Rows α A} (h : ∀ x, f.row x = g.row x) : f = g := congrArg mk (funext h)
def equiv : Rows α A ≃ (α → α →₀ A) := ⟨row, mk, fun _ => rfl, fun _ => rfl⟩
instance instAddCommGroup : AddCommGroup (Rows α A) := equiv.addCommGroup
instance instOne : One (Rows α A) := ⟨⟨fun x => .single x 1⟩⟩
instance instMul : Mul (Rows α A) := ⟨fun f g => ⟨fun x => Finsupp.linearCombination A g.row (f.row x)⟩⟩

variable (f g : Rows α A) (x y : α)
@[simp] theorem zero_row : (0 : Rows α A).row x = 0 := rfl
@[simp] theorem add_row : (f + g).row x = f.row x + g.row x := rfl
@[simp] theorem neg_row : (-f).row x = -f.row x := rfl
@[simp] theorem one_row : (1 : Rows α A).row x = .single x 1 := rfl
theorem mul_row : (f * g).row x = Finsupp.linearCombination A g.row (f.row x) := rfl

instance instRing : Ring (Rows α A) where
  mul_assoc _ _ _ := ext fun _ => Finsupp.linearCombination_linearCombination ..
  one_mul _ := ext (by simp [mul_row])
  mul_one _ := ext (by simp [mul_row, Finsupp.linearCombination_apply])
  left_distrib _ _ _ := ext (by simp [mul_row, Finsupp.linearCombination_apply, Finsupp.sum_add])
  right_distrib _ _ _ := ext (by simp [mul_row])
  zero_mul _ := ext (by simp [mul_row])
  mul_zero _ := ext (by simp [mul_row, Finsupp.linearCombination_apply])

def scalar : A →+* Rows α A where
  toFun a := ⟨fun x => .single x a⟩
  map_one' := rfl
  map_mul' _ _ := ext (by simp [mul_row])
  map_zero' := ext (by simp)
  map_add' _ _ := ext (by simp)

@[simp] theorem scalar_row (a : A) : (scalar a).row x = .single x a := rfl
theorem commute_scalar (a : A) : Commute (scalar a) f := ext fun x => by
  ext y; simp +contextual [mul_row, Finsupp.linearCombination_apply, Finsupp.single_apply, mul_comm]

@[simp] theorem sum_row {ι : Type*} (s : Finset ι) (f : ι → Rows α A) : (∑ j ∈ s, f j).row x = ∑ j ∈ s, (f j).row x :=
  map_sum (AddMonoidHom.mk' (row · x) fun _ _ => rfl) ..

theorem mul_apply {s : Finset α} (h : (f.row x).support ⊆ s) : (f * g).row x y = ∑ z ∈ s, f.row x z * g.row z y := by
  rw [mul_row, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ h _ (by simp)]; simp

def map (φ : A →+ B) : Rows α A →+ Rows α B := .mk' (fun f => ⟨fun x => (f.row x).mapRange φ φ.map_zero⟩) fun _ _ => by ext; simp
@[simp] theorem map_apply (φ : A →+ B) : (map φ f).row x y = φ (f.row x y) := rfl
@[simp] theorem map_scalar (φ : A →+ B) (a) : map φ (scalar a : Rows α A) = scalar (φ a) := ext fun _ => Finsupp.mapRange_single (hf := φ.map_zero)

theorem map_mul_eq {ι : Type} [Fintype ι] (φ : A →+ B) (u v : ι → A →+ B)
    (h : ∀ x y z, φ (f.row x y * g.row y z) = ∑ j, u j (f.row x y) * v j (g.row y z)) : map φ (f * g) = ∑ j, map (u j) f * map (v j) g := by
  ext x z
  have (j : ι) := mul_apply (map (u j) f) (map (v j) g) x z (s := (f.row x).support) (Finsupp.support_mapRange (hf := map_zero _))
  simp only [map_apply, mul_apply f g x z le_rfl, map_sum, h, sum_row, Finsupp.finsetSum_apply, this]
  exact Finset.sum_comm

def mapRing (φ : A →+* B) : Rows α A →+* Rows α B where
  __ := map (α := α) φ.toAddMonoidHom
  map_one' := (map_scalar φ.toAddMonoidHom 1).trans (by simp)
  map_mul' f g := by simpa using map_mul_eq f g (ι := Unit) φ.toAddMonoidHom (fun _ => φ) (fun _ => φ) (by simp)

def single (p q : α) : Rows α A := ⟨fun x => if x = p then .single q 1 else 0⟩
theorem single_apply (p q : α) : (single p q).row x y = if x = p ∧ y = q then (1 : A) else 0 := by
  by_cases x = p <;> simp [single, Finsupp.single_apply, @eq_comm _ q, *]
theorem single_mul_single (p q r s : α) : (single p q * single r s : Rows α A) = if q = r then single p s else 0 := ext fun x => by
  by_cases x = p <;> by_cases q = r <;> simp [single, mul_row, *]
theorem sum_single [Fintype α] : ∑ p : α, (single p p : Rows α A) = 1 := ext (by simp [single])

structure Lens (α β : Type) where
  get : α → β
  put : α → β → α
  get_put : ∀ x y, get (put x y) = y
  put_get : ∀ x, put x (get x) = x
  put_put : ∀ x y z, put (put x y) z = put x z

attribute [simp] Lens.get_put Lens.put_get Lens.put_put

def Lens.hom (L : Lens α β) : Rows β A →+* Rows α A where
  toFun f := ⟨fun x => (f.row (L.get x)).mapDomain (L.put x)⟩
  map_one' := ext (by simp)
  map_zero' := ext (by simp)
  map_add' _ _ := ext (by simp [Finsupp.mapDomain_add])
  map_mul' f g := ext fun x => by
    have (y : β) : L.put (L.put x y) = L.put x := funext (L.put_put x y)
    simp only [mul_row]
    induction f.row (L.get x) using Finsupp.induction_linear <;> simp_all [Finsupp.mapDomain_add, Finsupp.mapDomain_smul]

theorem Lens.hom_row (L : Lens α β) (f : Rows β A) : (L.hom f).row x = (f.row (L.get x)).mapDomain (L.put x) := rfl

theorem Lens.hom_apply (L : Lens α β) (f : Rows β A) : (L.hom f).row x y = if L.put x (L.get y) = y then f.row (L.get x) (L.get y) else 0 := by
  rw [hom_row]; split_ifs with h
  · conv_lhs => rw [← h]
    exact Finsupp.mapDomain_apply_of_injective (LeftInverse.injective (L.get_put x)) ..
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨z, rfl⟩; simp at h)

@[simp] theorem Lens.hom_scalar (L : Lens α β) (a : A) : L.hom (scalar a) = scalar a := ext (by simp [hom_row])
theorem Lens.map_hom (L : Lens α β) (φ : A →+ B) (f : Rows β A) : map φ (L.hom f) = L.hom (map φ f) := by ext; simp [hom_apply, apply_ite φ]

variable {Λ Λ' Λ'' n : Type} {S T : Set Λ}

@[simps] def lens (e : Λ' ↪ Λ) : Lens (Λ → n) (Λ' → n) where
  get x := x ∘ e
  put x y := extend e y x
  get_put _ _ := extend_comp e.injective ..
  put_get x := funext fun s => by
    by_cases h : ∃ l, e l = s
    · obtain ⟨l, rfl⟩ := h; simp [e.injective.extend_apply]
    · exact extend_apply' _ _ _ h
  put_put x y z := funext fun s => by by_cases h : ∃ l, e l = s <;> simp [extend_def, h]

def shift (e : Λ' ↪ Λ) : Rows (Λ' → n) A →+* Rows (Λ → n) A := (lens e).hom

@[simp] theorem shift_scalar (e : Λ' ↪ Λ) (a : A) : shift (n := n) e (scalar a) = scalar a := Lens.hom_scalar ..
theorem map_shift (e : Λ' ↪ Λ) (φ : A →+ B) (f : Rows (Λ' → n) A) : map φ (shift e f) = shift e (map φ f) := Lens.map_hom ..

theorem shift_shift (e : Λ' ↪ Λ) (e' : Λ'' ↪ Λ') (f : Rows (Λ'' → n) A) : shift e (shift e' f) = shift (e'.trans e) f := ext fun x => by
  simp only [shift, Lens.hom_row, ← Finsupp.mapDomain_comp]
  congr 1; ext y s
  change extend e (extend e' y (x ∘ e)) x s = extend (e'.trans e) y x s
  by_cases h : ∃ l, e l = s
  · obtain ⟨l, rfl⟩ := h
    rw [e.injective.extend_apply]
    by_cases h : ∃ m, e' m = l
    · obtain ⟨m, rfl⟩ := h; rw [e'.injective.extend_apply]; exact ((e'.trans e).injective.extend_apply ..).symm
    · rw [extend_apply' _ _ _ h, extend_apply' _ _ _ (by simpa using h)]; rfl
  · rw [extend_apply' _ _ _ h, extend_apply' _ _ _ fun ⟨_, k⟩ => h ⟨_, k⟩]

@[simp] theorem shift_refl (f : Rows (Λ → n) A) : shift (.refl Λ) f = f := ext fun x => by
  have : (lens (.refl Λ)).put x = @id (Λ → n) := funext fun y => extend_id ..
  rw [shift, Lens.hom_row, this, Finsupp.mapDomain_id]; rfl

theorem extend_comp_of_ne {e : Λ' ↪ Λ} {e' : Λ'' ↪ Λ} (d : ∀ l m, e l ≠ e' m) (y) (x : Λ → n) : extend e y x ∘ e' = x ∘ e' :=
  funext fun _ => extend_apply' _ _ _ (by simp [d])

theorem shift_mul_shift {e : Λ' ↪ Λ} {e' : Λ'' ↪ Λ} (d : ∀ l m, e l ≠ e' m) (f : Rows (Λ' → n) A) (g x) : (shift e f * shift e' g).row x =
    (f.row (x ∘ e)).sum fun y a => (g.row (x ∘ e')).sum fun z b => .single (extend e' z (extend e y x)) (a * b) := by
  simp only [mul_row, shift, Lens.hom_row, Finsupp.linearCombination_mapDomain]
  simp [Finsupp.linearCombination_apply, Lens.hom_row, lens, extend_comp_of_ne d, Finsupp.mapDomain, Finsupp.smul_sum]

theorem commute_shift {e : Λ' ↪ Λ} {e' : Λ'' ↪ Λ} (d : ∀ l m, e l ≠ e' m) (f : Rows (Λ' → n) A) (g) : Commute (shift e f) (shift e' g) := ext fun x => by
  rw [shift_mul_shift d, shift_mul_shift fun _ _ => (d _ _).symm, Finsupp.sum_comm]
  refine Finsupp.sum_congr fun z _ => Finsupp.sum_congr fun y _ => congrArg₂ _ (funext fun s => ?_) (mul_comm ..)
  simp only [extend_def]; split_ifs with h k <;> try rfl
  exact (d _ _ (k.choose_spec.trans h.choose_spec.symm)).elim

def lying (S : Set Λ) : Subring (Rows (Λ → n) A) := (shift (.subtype (· ∈ S))).range

theorem shift_mem {e : Λ' ↪ Λ} (h : ∀ l, e l ∈ S) (f : Rows (Λ' → n) A) : shift e f ∈ lying S := ⟨shift (e.codRestrict S h) f, shift_shift ..⟩
variable {f g : Rows (Λ → n) A}
theorem on_mono (h : f ∈ lying S) (l : S ⊆ T) : f ∈ lying T := by obtain ⟨f, rfl⟩ := h; exact shift_mem (fun s => l s.2) f
theorem shift_on (h : f ∈ lying S) (e : Λ ↪ Λ') : shift e f ∈ lying (e '' S) := by
  obtain ⟨f, rfl⟩ := h; rw [shift_shift]; exact shift_mem (fun s : S => Set.mem_image_of_mem e s.2) _
theorem scalar_on (a : A) : (scalar a : Rows (Λ → n) A) ∈ lying S := ⟨_, shift_scalar _ a⟩
theorem map_on (h : f ∈ lying S) (φ : A →+ B) : map φ f ∈ lying S := let ⟨_, e⟩ := h; ⟨_, e ▸ (map_shift ..).symm⟩
theorem commute_on (h : f ∈ lying S) (k : g ∈ lying T) (d : Disjoint S T) : Commute f g := by
  obtain ⟨⟨f, rfl⟩, g, rfl⟩ := h, k; exact commute_shift (fun s t => d.ne_of_mem s.2 t.2) ..
theorem shift_congr (h : f ∈ lying S) {e e' : Λ ↪ Λ'} (k : S.EqOn e e') : shift e f = shift e' f := by
  obtain ⟨f, rfl⟩ := h; simp only [shift_shift]; congr 2; ext s; exact k s.2

theorem card_support_le [Fintype n] {S : Finset Λ} (h : f ∈ lying (S : Set Λ)) (x) : (f.row x).support.card ≤ Fintype.card n ^ S.card := by
  obtain ⟨f, rfl⟩ := h
  exact (Finset.card_le_card Finsupp.mapDomain_support).trans (Finset.card_image_le.trans ((Finset.card_le_univ _).trans (by simp)))

end Rows
end Arakelov
