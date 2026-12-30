import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {D : Type} [Group D] {g n : ℕ}
def conjByPartialProd (y t : Fin n → D) (j : Fin n) : D := Fin.partialProd y j.castSucc * t j * (Fin.partialProd y j.castSucc)⁻¹
def dbR (a b : Fin g → D) : D := (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod

theorem prod_ofFn_eq_partialProd_last (y : Fin n → D) : (List.ofFn y).prod = Fin.partialProd y (Fin.last n) := by
  unfold Fin.partialProd
  rw [List.take_of_length_le (by simp)]

theorem map_conjByPartialProd₂ {E : Type} [Group E] (f : D →* E) (y t : Fin n → D) (j : Fin n) : f (conjByPartialProd y t j) = conjByPartialProd (f ∘ y) (f ∘ t) j := by
  have : ∀ k, f (Fin.partialProd y k) = Fin.partialProd (f ∘ y) k := fun k => by
    induction k using Fin.induction with
    | zero => simp
    | succ k ih => simp [Fin.partialProd_succ, ih]
  simp [conjByPartialProd, this]

theorem conjByPartialProd_injective {y t y' t' : Fin n → D} (h : conjByPartialProd y y = conjByPartialProd y' y') (h' : conjByPartialProd y t = conjByPartialProd y' t') : y = y' ∧ t = t' := by
  have : ∀ k, Fin.partialProd y k = Fin.partialProd y' k := fun k => by
    induction k using Fin.induction with
    | zero => simp
    | succ k ih =>
      have := congrFun h k
      simp only [conjByPartialProd, ih, mul_left_inj, mul_right_inj] at this
      simp [Fin.partialProd_succ, ih, this]
  constructor
  · funext k; simpa [conjByPartialProd, this] using congrFun h k
  · funext k; simpa [conjByPartialProd, this] using congrFun h' k

theorem conjByPartialProd_surjective (A B : Fin n → D) : ∃ y t, conjByPartialProd y y = B ∧ conjByPartialProd y t = A := by
  have : ∀ k, Fin.partialProd (conjByPartialProd B⁻¹ B) k = (Fin.partialProd B⁻¹ k)⁻¹ := fun k => by
    induction k using Fin.induction with
    | zero => simp
    | succ k ih => simp [Fin.partialProd_succ, ih, conjByPartialProd, mul_assoc]
  refine ⟨conjByPartialProd B⁻¹ B, conjByPartialProd B⁻¹ A, ?_, ?_⟩ <;> funext k <;> rw [conjByPartialProd, this] <;> simp [conjByPartialProd, mul_assoc]

theorem commutatorProd_conjByPartialProd (y t : Fin n → D) : dbR (conjByPartialProd y t) (conjByPartialProd y y) = (List.ofFn fun j => t j * y j * (t j)⁻¹).prod * (List.ofFn y).prod⁻¹ := by
  have : ∀ k, Fin.partialProd (fun i => conjByPartialProd y t i * conjByPartialProd y y i * (conjByPartialProd y t i)⁻¹ * (conjByPartialProd y y i)⁻¹) k =
      Fin.partialProd (fun j => t j * y j * (t j)⁻¹) k * (Fin.partialProd y k)⁻¹ := fun k => by
    induction k using Fin.induction with
    | zero => simp
    | succ k ih => rw [Fin.partialProd_succ, ih]; simp [Fin.partialProd_succ, conjByPartialProd, mul_assoc]
  simp only [dbR, prod_ofFn_eq_partialProd_last, this]

theorem commutatorProd_rev (a b : Fin g → D) : dbR (fun i => b i.rev) (fun i => a i.rev) = (dbR a b)⁻¹ := by
  rw [dbR, dbR, List.prod_inv_reverse]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [mul_assoc, Fin.rev, Nat.sub_sub, Nat.add_comm]

theorem commutatorProd_add (A B : Fin (g + n) → D) : dbR A B = dbR (fun i => A (Fin.castAdd n i)) (fun i => B (Fin.castAdd n i)) *
    dbR (fun i => A (Fin.natAdd g i)) (fun i => B (Fin.natAdd g i)) := by
  simp only [dbR, List.ofFn_add, List.prod_append]; rfl

theorem rel_eq_one_iff_last_eq (a b : Fin g → D) (c : Fin (n + 1) → D) :
    rel a b c = 1 ↔ c (Fin.last n) = (dbR a b * (List.ofFn fun j : Fin n => c j.castSucc).prod)⁻¹ := by
  rw [rel, List.ofFn_succ', List.concat_eq_append, List.prod_append, eq_inv_iff_mul_eq_one, mul_eq_one_comm (a := c _)]
  simp [dbR, mul_assoc]

theorem doubled_rel_eq_one_iff (a b a' b' : Fin g → D) (y t : Fin n → D) (c : Fin 0 → D) :
    rel (Fin.append (Fin.append (fun i => b' i.rev) a) (conjByPartialProd y t)) (Fin.append (Fin.append (fun i => a' i.rev) b) (conjByPartialProd y y)) c = 1 ↔
    dbR a b * (List.ofFn fun j => t j * y j * (t j)⁻¹).prod = dbR a' b' * (List.ofFn y).prod := by
  change dbR _ _ * _ = 1 ↔ _
  rw [commutatorProd_add, commutatorProd_add]
  simp only [Fin.append_left, Fin.append_right, commutatorProd_rev, List.ofFn_zero, List.prod_nil, mul_one]
  change _ * dbR a b * dbR (conjByPartialProd y t) (conjByPartialProd y y) = 1 ↔ _
  rw [commutatorProd_conjByPartialProd, ← mul_assoc, mul_inv_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul]

theorem map_surface_rel {E : Type} [Group E] (f : D →* E) (a b : Fin g → D) (c : Fin n → D) :
    f (rel a b c) = rel (fun i => f (a i)) (fun i => f (b i)) (fun i => f (c i)) := by
  simp [rel, map_list_prod, List.map_ofFn, Function.comp_def]
end
end ProPGrothendieck.CuspidalExtension
