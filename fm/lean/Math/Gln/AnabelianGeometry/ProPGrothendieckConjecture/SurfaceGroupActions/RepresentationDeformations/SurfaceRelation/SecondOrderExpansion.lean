import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.SquareZeroExpansion

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
section
variable {A B n : Type} [CommRing A] [CommRing B] [Fintype n] [DecidableEq n] {J : Ideal A}

theorem one_add_mul_mul_one_sub_of_sq_zero (hJ : J ^ 2 = ⊥) {x z : Matrix n n A} (hx : entriesMemIdealPow J 1 x) (hz : entriesMemIdealPow J 1 z) (M : Matrix n n A) :
    (1 + x) * M * (1 - z) = M + x * M - M * z := by
  have h0 := mul_eq_zero_of_entriesMemIdealPow hJ (by norm_num) (entriesMemIdealPow_mul_right M hx) hz
  simp only [add_mul, mul_sub, one_mul, mul_one, h0]; abel
theorem commutatorDerivative_eq_of_one_add (hJ : J ^ 2 = ⊥) {a b : GL n A} {x y : Matrix n n A} (hx : entriesMemIdealPow J 1 x) (hy : entriesMemIdealPow J 1 y)
    (ha : a.1 = 1 + x) (hb : b.1 = 1 + y) (p q : Matrix n n A) : commutatorDerivative a b p q = (x * q - y * p) + (p * y - q * x) := by
  have hJ3 : J ^ 3 = ⊥ := by rw [show J ^ 3 = J ^ 2 * J from pow_succ J 2, hJ, Submodule.bot_mul]
  have cm1 : a * b * a⁻¹ * b⁻¹ = 1 := Units.ext (by
    rw [group_commutator_eq_one_add_lie hJ3 hx hy ha hb, eq_zero_of_entriesMemIdealPow hJ (entriesMemIdealPow_sub (entriesMemIdealPow_mul hx hy) (entriesMemIdealPow_mul hy hx)), add_zero, Units.val_one])
  have h2 : a * b * a⁻¹ = b := mul_inv_eq_one.1 cm1
  have xx := mul_eq_zero_of_entriesMemIdealPow hJ (by norm_num) hx hx
  have yy := mul_eq_zero_of_entriesMemIdealPow hJ (by norm_num) hy hy
  have xy := mul_eq_zero_of_entriesMemIdealPow hJ (by norm_num) hx hy
  have yx := mul_eq_zero_of_entriesMemIdealPow hJ (by norm_num) hy hx
  have ia : (a⁻¹).1 = 1 - x := Units.inv_eq_of_mul_eq_one_right (by rw [ha, add_mul, one_mul, mul_sub, mul_one, xx]; abel)
  have ib : (b⁻¹).1 = 1 - y := Units.inv_eq_of_mul_eq_one_right (by rw [hb, add_mul, one_mul, mul_sub, mul_one, yy]; abel)
  have e1 : (1 + x) * (q * (1 - y)) * (1 - x) = (1 + x) * q * (1 - (y + x)) + (1 + x) * q * (y * x) := by noncomm_ring
  have e2 : (1 + y) * (p * (1 - x)) * (1 - y) = (1 + y) * p * (1 - (x + y)) + (1 + y) * p * (x * y) := by noncomm_ring
  rw [yx, mul_zero, add_zero, one_add_mul_mul_one_sub_of_sq_zero hJ hx (entriesMemIdealPow_add hy hx)] at e1
  rw [xy, mul_zero, add_zero, one_add_mul_mul_one_sub_of_sq_zero hJ hy (entriesMemIdealPow_add hx hy)] at e2
  rw [commutatorDerivative, cm1, h2, adjoint_one_apply]
  simp only [ad]
  rw [ia, ib, ha, hb, e1, e2]
  noncomm_ring
theorem relationDerivative_eq_symplectic_sum (hJ : J ^ 2 = ⊥) {g : ℕ} (α β : Fin g → GL n A) (h : ∀ i, entriesMemIdealPow J 1 (vl α β i - 1)) (ξ : Fin g ⊕ Fin g → Matrix n n A) :
    RelationDerivative α β ξ = mu (vl α β - 1) ξ + mu ξ (vl α β - 1) := by
  have hJ3 : J ^ 3 = ⊥ := by rw [show J ^ 3 = J ^ 2 * J from pow_succ J 2, hJ, Submodule.bot_mul]
  have cm1 : ∀ i, cm α β i = 1 := fun i => Units.ext (by
    rw [show (cm α β i).1 = _ from group_commutator_eq_one_add_lie (a := α i) (b := β i) hJ3 (h (.inl i)) (h (.inr i)) (by simp [vl]) (by simp [vl]),
      eq_zero_of_entriesMemIdealPow hJ (entriesMemIdealPow_sub (entriesMemIdealPow_mul (h _) (h _)) (entriesMemIdealPow_mul (h _) (h _))), add_zero, Units.val_one])
  have pf1 : ∀ i, pf α β i = 1 := fun i => List.prod_eq_one fun x hx => by
    have := List.mem_of_mem_take hx
    rw [List.mem_ofFn] at this
    obtain ⟨j, rfl⟩ := this
    exact cm1 j
  rw [relationDerivative_eq_sum, mu, mu, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pf1, adjoint_one_apply, commutatorDerivative_eq_of_one_add (a := α i) (b := β i) hJ (h (.inl i)) (h (.inr i)) (by simp [vl]) (by simp [vl])]; rfl

theorem map_quotient_pow_pow_eq_bot (K : Ideal A) (m : ℕ) : (K.map (Ideal.Quotient.mk (K ^ m))) ^ m = ⊥ := by
  rw [← Ideal.map_pow, Ideal.map_quotient_self]
theorem entriesMemIdealPow_map_one {K : Ideal A} (f : A →+* B) {M : Matrix n n A} (h : ∀ k l, M k l ∈ K) : entriesMemIdealPow (K.map f) 1 (M.map f) := fun k l => by
  rw [pow_one]; exact Ideal.mem_map_of_mem f (h k l)
theorem sub_apply_mem_pow_of_map_quotient_eq {K : Ideal A} {m : ℕ} {M N : Matrix n n A} (e : M.map (Ideal.Quotient.mk (K ^ m)) = N.map (Ideal.Quotient.mk (K ^ m)))
    (k l : n) : (M - N) k l ∈ K ^ m := by
  rw [Matrix.sub_apply, ← Ideal.Quotient.eq]; exact congrArg (· k l) e
theorem symplectic_sum_matrix_map (f : A →+* B) {g : ℕ} (Y Z : Fin g ⊕ Fin g → Matrix n n A) :
    mu (fun i => (Y i).map f) (fun i => (Z i).map f) = (mu Y Z).map f := by
  simp only [mu]; show _ = f.mapMatrix _; rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, map_mul, map_mul]; rfl
theorem generator_values_map_sub_one (f : A →+* B) {g : ℕ} (α β : Fin g → GL n A) :
    vl (fun j => generalLinearMapOfRingHom f (α j)) (fun j => generalLinearMapOfRingHom f (β j)) - 1 = fun i => ((vl α β - 1) i).map f := funext fun i => by
  simp only [Pi.sub_apply, Pi.one_apply]; rw [generator_values_generalLinearMapOfRingHom]; show f.mapMatrix _ - 1 = f.mapMatrix (_ - 1); rw [map_sub, map_one]
theorem entriesMemIdealPow_generator_values_map_sub_one {K : Ideal A} (f : A →+* B) {g : ℕ} (α β : Fin g → GL n A) (h : ∀ i k l, (vl α β i - 1) k l ∈ K) (i : Fin g ⊕ Fin g) :
    entriesMemIdealPow (K.map f) 1 (vl (fun j => generalLinearMapOfRingHom f (α j)) (fun j => generalLinearMapOfRingHom f (β j)) i - 1) := by
  have := congrFun (generator_values_map_sub_one f α β) i; rw [Pi.sub_apply, Pi.one_apply] at this; rw [this]; exact entriesMemIdealPow_map_one f (h i)

theorem relationDerivative_map {g : ℕ} (α β : Fin g → GL n A) (f : A →+* B) (α' β' : Fin g → GL n B) (h : ∀ i, vl α' β' i = (vl α β i).map f)
    (ξ : Fin g ⊕ Fin g → Matrix n n A) : RelationDerivative α' β' (fun i => (ξ i).map f) = (RelationDerivative α β ξ).map f := by
  obtain rfl : α' = fun j => generalLinearMapOfRingHom f (α j) := funext fun j => Units.ext (h (.inl j))
  obtain rfl : β' = fun j => generalLinearMapOfRingHom f (β j) := funext fun j => Units.ext (h (.inr j))
  exact relationDerivative_generalLinearMapOfRingHom f α β ξ
theorem taylor_relation_sub_linearisation_mem_sq {g : ℕ} (α β : Fin g → GL n A) (K : Ideal A) (α' β' : Fin g → GL n A) (h : ∀ i k l, (vl α' β' i - vl α β i) k l ∈ K)
    (k l : n) : ((rel α' β').1 - (1 + RelationDerivative α β (vl α' β' - vl α β)) * (rel α β).1) k l ∈ K ^ 2 := by
  set f := Ideal.Quotient.mk (K ^ 2)
  have e := taylor_relation_eq_one_add_relationDerivative_mul (map_quotient_pow_pow_eq_bot K 2) (fun j => generalLinearMapOfRingHom f (α j)) (fun j => generalLinearMapOfRingHom f (β j)) (fun j => generalLinearMapOfRingHom f (α' j)) (fun j => generalLinearMapOfRingHom f (β' j)) (fun i => by
    rw [generator_values_generalLinearMapOfRingHom, generator_values_generalLinearMapOfRingHom]; show entriesMemIdealPow _ 1 (f.mapMatrix _ - f.mapMatrix _); rw [← map_sub]; exact entriesMemIdealPow_map_one f (h i))
  have d : vl (fun j => generalLinearMapOfRingHom f (α' j)) (fun j => generalLinearMapOfRingHom f (β' j)) - vl (fun j => generalLinearMapOfRingHom f (α j)) (fun j => generalLinearMapOfRingHom f (β j)) =
      fun i => ((vl α' β' - vl α β) i).map f := funext fun i => by
    rw [Pi.sub_apply, Pi.sub_apply, generator_values_generalLinearMapOfRingHom, generator_values_generalLinearMapOfRingHom]; exact (map_sub f.mapMatrix _ _).symm
  rw [linearisation_relationMap, linearisation_relationMap, val_generalLinearMapOfRingHom, val_generalLinearMapOfRingHom, d, relationDerivative_generalLinearMapOfRingHom] at e
  apply sub_apply_mem_pow_of_map_quotient_eq; rw [e]; show _ = f.mapMatrix _; rw [map_mul, map_add, map_one]; rfl
theorem relationDerivative_sub_symplectic_sum_mem_sq {g : ℕ} (α β : Fin g → GL n A) (K : Ideal A) (ξ : Fin g ⊕ Fin g → Matrix n n A) (h : ∀ i k l, (vl α β i - 1) k l ∈ K)
    (k l : n) : (RelationDerivative α β ξ - (mu (vl α β - 1) ξ + mu ξ (vl α β - 1))) k l ∈ K ^ 2 := by
  set f := Ideal.Quotient.mk (K ^ 2)
  have e := relationDerivative_eq_symplectic_sum (map_quotient_pow_pow_eq_bot K 2) (fun j => generalLinearMapOfRingHom f (α j)) (fun j => generalLinearMapOfRingHom f (β j)) (entriesMemIdealPow_generator_values_map_sub_one f α β h) (fun i => (ξ i).map f)
  rw [relationDerivative_generalLinearMapOfRingHom, generator_values_map_sub_one, symplectic_sum_matrix_map, symplectic_sum_matrix_map] at e
  apply sub_apply_mem_pow_of_map_quotient_eq; rw [e]; show f.mapMatrix _ + f.mapMatrix _ = f.mapMatrix _; rw [map_add]
theorem relation_sub_symplectic_sum_mem_cube {g : ℕ} (α β : Fin g → GL n A) (K : Ideal A) (h : ∀ i k l, (vl α β i - 1) k l ∈ K)
    (k l : n) : ((rel α β).1 - 1 - mu (vl α β - 1) (vl α β - 1)) k l ∈ K ^ 3 := by
  set f := Ideal.Quotient.mk (K ^ 3)
  have e := relation_eq_one_add_symplectic_sum (map_quotient_pow_pow_eq_bot K 3) (fun j => generalLinearMapOfRingHom f (α j)) (fun j => generalLinearMapOfRingHom f (β j)) (entriesMemIdealPow_generator_values_map_sub_one f α β h)
  rw [linearisation_relationMap, val_generalLinearMapOfRingHom, generator_values_map_sub_one, symplectic_sum_matrix_map] at e
  rw [sub_sub]; apply sub_apply_mem_pow_of_map_quotient_eq; rw [e]; show _ = f.mapMatrix _; rw [map_add, map_one]; rfl
end
end ProPGrothendieck.SurfaceGroupOuterActions.B
