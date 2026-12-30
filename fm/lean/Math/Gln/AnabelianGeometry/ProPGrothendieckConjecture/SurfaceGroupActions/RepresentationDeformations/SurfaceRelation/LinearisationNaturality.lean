import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.StableLevelsDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
section
variable {A n : Type} [CommRing A] [Fintype n] [DecidableEq n]

def entriesMemIdealPow (J : Ideal A) (m : ℕ) (M : Matrix n n A) : Prop := ∀ k l, M k l ∈ J ^ m

variable {J : Ideal A}

theorem entriesMemIdealPow_mul {i j : ℕ} {M N : Matrix n n A} (h : entriesMemIdealPow J i M) (h' : entriesMemIdealPow J j N) : entriesMemIdealPow J (i + j) (M * N) := fun k l => by
  rw [mul_apply, pow_add]; exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_mul (h k m) (h' m l)
theorem entriesMemIdealPow_mul_left {j : ℕ} (M : Matrix n n A) {N : Matrix n n A} (h : entriesMemIdealPow J j N) : entriesMemIdealPow J j (M * N) := fun k l => by
  rw [mul_apply]; exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (h m l)
theorem entriesMemIdealPow_mul_right {j : ℕ} {M : Matrix n n A} (N : Matrix n n A) (h : entriesMemIdealPow J j M) : entriesMemIdealPow J j (M * N) := fun k l => by
  rw [mul_apply]; exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_right _ _ (h k m)
theorem entriesMemIdealPow_add {j : ℕ} {M N : Matrix n n A} (h : entriesMemIdealPow J j M) (h' : entriesMemIdealPow J j N) : entriesMemIdealPow J j (M + N) := fun k l => Ideal.add_mem _ (h k l) (h' k l)
theorem entriesMemIdealPow_sub {j : ℕ} {M N : Matrix n n A} (h : entriesMemIdealPow J j M) (h' : entriesMemIdealPow J j N) : entriesMemIdealPow J j (M - N) := fun k l => Ideal.sub_mem _ (h k l) (h' k l)
theorem entriesMemIdealPow_neg {j : ℕ} {M : Matrix n n A} (h : entriesMemIdealPow J j M) : entriesMemIdealPow J j (-M) := fun k l => Submodule.neg_mem _ (h k l)
theorem entriesMemIdealPow_zero {j : ℕ} : entriesMemIdealPow J j (0 : Matrix n n A) := fun _ _ => Submodule.zero_mem _
theorem entriesMemIdealPow_sum {j : ℕ} {ι : Type} (s : Finset ι) {f : ι → Matrix n n A} (h : ∀ i, entriesMemIdealPow J j (f i)) : entriesMemIdealPow J j (∑ i ∈ s, f i) := fun k l => by
  rw [Matrix.sum_apply]; exact Ideal.sum_mem _ fun i _ => h i k l
theorem entriesMemIdealPow_of_le {i j : ℕ} (hm : i ≤ j) {M : Matrix n n A} (h : entriesMemIdealPow J j M) : entriesMemIdealPow J i M := fun k l => Ideal.pow_le_pow_right hm (h k l)
theorem mul_eq_zero_of_entriesMemIdealPow {m i j : ℕ} (hJ : J ^ m = ⊥) (hm : m ≤ i + j) {M N : Matrix n n A} (h : entriesMemIdealPow J i M) (h' : entriesMemIdealPow J j N) : M * N = 0 := by
  ext k l; have := Ideal.pow_le_pow_right hm (entriesMemIdealPow_mul h h' k l); rw [hJ, Ideal.mem_bot] at this; simpa using this
theorem eq_zero_of_entriesMemIdealPow {m : ℕ} (hJ : J ^ m = ⊥) {M : Matrix n n A} (h : entriesMemIdealPow J m M) : M = 0 := by
  ext k l; have := h k l; rw [hJ, Ideal.mem_bot] at this; simpa using this

theorem adjoint_mul_apply (u v : GL n A) (x : Matrix n n A) : ad (u * v) x = ad u (ad v x) := by
  simp only [ad, Units.val_mul, _root_.mul_inv_rev, mul_assoc]
theorem adjoint_one_apply (x : Matrix n n A) : ad 1 x = x := by simp [ad]
theorem adjoint_apply_add (u : GL n A) (x y : Matrix n n A) : ad u (x + y) = ad u x + ad u y := by simp only [ad, mul_add, add_mul]
theorem adjoint_apply_sub (u : GL n A) (x y : Matrix n n A) : ad u (x - y) = ad u x - ad u y := by simp only [ad, mul_sub, sub_mul]
theorem adjoint_apply_neg (u : GL n A) (x : Matrix n n A) : ad u (-x) = -ad u x := by simp only [ad, mul_neg, neg_mul]
theorem adjoint_apply_smul (u : GL n A) (c : A) (x : Matrix n n A) : ad u (c • x) = c • ad u x := by simp only [ad, Matrix.mul_smul, Matrix.smul_mul]
theorem adjoint_apply_sum {ι : Type} (s : Finset ι) (u : GL n A) (f : ι → Matrix n n A) : ad u (∑ i ∈ s, f i) = ∑ i ∈ s, ad u (f i) := by
  simp only [ad, Finset.mul_sum, Finset.sum_mul]
theorem trace_adjoint_apply (u : GL n A) (x : Matrix n n A) : (ad u x).trace = x.trace := by
  rw [ad, trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
theorem entriesMemIdealPow_adjoint {j : ℕ} (u : GL n A) {x : Matrix n n A} (h : entriesMemIdealPow J j x) : entriesMemIdealPow J j (ad u x) := entriesMemIdealPow_mul_right _ (entriesMemIdealPow_mul_left _ h)

theorem mul_eq_one_add_ad_mul_of_sq_zero (hJ : J ^ 2 = ⊥) {u u' v v' : GL n A} {x y : Matrix n n A} (hx : entriesMemIdealPow J 1 x) (hy : entriesMemIdealPow J 1 y)
    (hu : u'.1 = (1 + x) * u.1) (hv : v'.1 = (1 + y) * v.1) : (u' * v').1 = (1 + (x + ad u y)) * (u * v).1 := by
  have h0 : x * (u.1 * (y * v.1)) = 0 := by
    rw [← mul_assoc u.1, ← mul_assoc, mul_eq_zero_of_entriesMemIdealPow hJ (by norm_num) hx (entriesMemIdealPow_mul_left _ hy), zero_mul]
  simp only [Units.val_mul, hu, hv, ad, add_mul, mul_add, one_mul, mul_one, mul_assoc, Units.inv_mul_cancel_left, h0, add_zero]
  abel
theorem inv_eq_one_add_neg_ad_mul_of_sq_zero (hJ : J ^ 2 = ⊥) {u u' : GL n A} {x : Matrix n n A} (hx : entriesMemIdealPow J 1 x) (hu : u'.1 = (1 + x) * u.1) :
    (u'⁻¹).1 = (1 + -ad u⁻¹ x) * (u⁻¹).1 := by
  have h0 : x * x = 0 := mul_eq_zero_of_entriesMemIdealPow hJ (by norm_num) hx hx
  rw [Units.inv_eq_of_mul_eq_one_right (a := (u⁻¹).1 - (u⁻¹).1 * x) ?_]
  · simp only [ad, inv_inv, add_mul, one_mul, neg_mul, mul_assoc, Units.mul_inv, mul_one]; abel
  · rw [hu, mul_assoc, mul_sub, Units.mul_inv, Units.mul_inv_cancel_left, add_mul, one_mul, mul_sub, mul_one, h0]; abel
theorem eq_one_add_mul_inv_mul_of_eq_add {u u' : GL n A} (d : Matrix n n A) (h : u'.1 = u.1 + d) : u'.1 = (1 + d * (u⁻¹).1) * u.1 := by
  rw [h, add_mul, one_mul, mul_assoc, Units.inv_mul, mul_one]
theorem commutator_perturbation_first_order (hJ : J ^ 2 = ⊥) {a a' b b' : GL n A} {x y : Matrix n n A} (hx : entriesMemIdealPow J 1 x) (hy : entriesMemIdealPow J 1 y)
    (ha : a'.1 = (1 + x) * a.1) (hb : b'.1 = (1 + y) * b.1) :
    (a' * b' * a'⁻¹ * b'⁻¹).1 = (1 + (x + ad a y - ad (a * b * a⁻¹) x - ad (a * b * a⁻¹ * b⁻¹) y)) * (a * b * a⁻¹ * b⁻¹).1 := by
  have h1 := mul_eq_one_add_ad_mul_of_sq_zero hJ hx hy ha hb
  have p1 : entriesMemIdealPow J 1 (x + ad a y) := entriesMemIdealPow_add hx (entriesMemIdealPow_adjoint _ hy)
  have h3 := mul_eq_one_add_ad_mul_of_sq_zero hJ p1 (entriesMemIdealPow_neg (entriesMemIdealPow_adjoint _ hx)) h1 (inv_eq_one_add_neg_ad_mul_of_sq_zero hJ hx ha)
  have h5 := mul_eq_one_add_ad_mul_of_sq_zero hJ (entriesMemIdealPow_add p1 (entriesMemIdealPow_adjoint _ (entriesMemIdealPow_neg (entriesMemIdealPow_adjoint _ hx)))) (entriesMemIdealPow_neg (entriesMemIdealPow_adjoint _ hy)) h3 (inv_eq_one_add_neg_ad_mul_of_sq_zero hJ hy hb)
  rw [h5]; congr 2; rw [adjoint_apply_neg, adjoint_apply_neg, ← adjoint_mul_apply, ← adjoint_mul_apply]; abel
end

section
variable {A B n : Type} [CommRing A] [CommRing B] [Fintype n] [DecidableEq n] {J : Ideal A}
def commutatorDerivative (a b : GL n A) (p q : Matrix n n A) : Matrix n n A :=
  p * (a⁻¹).1 + ad a (q * (b⁻¹).1) - ad (a * b * a⁻¹) (p * (a⁻¹).1) - ad (a * b * a⁻¹ * b⁻¹) (q * (b⁻¹).1)
theorem relationDerivative_eq_sum {g : ℕ} (α β : Fin g → GL n A) (ξ : Fin g ⊕ Fin g → Matrix n n A) :
    RelationDerivative α β ξ = ∑ i, ad (pf α β i) (commutatorDerivative (α i) (β i) (ξ (.inl i)) (ξ (.inr i))) := rfl
theorem partial_product_zero_eq_one {G : Type} [Group G] {g : ℕ} (α β : Fin (g + 1) → G) : pf α β 0 = 1 := by simp [pf]
theorem prefix_product_succ {G : Type} [Group G] {g : ℕ} (α β : Fin (g + 1) → G) (i : Fin g) :
    pf α β i.succ = cm α β 0 * pf (fun j => α j.succ) (fun j => β j.succ) i := by
  simp only [pf, List.ofFn_succ, Fin.val_succ, List.take_succ_cons, List.prod_cons]; rfl
theorem surface_relation_succ {G : Type} [Group G] {g : ℕ} (α β : Fin (g + 1) → G) :
    rel α β = cm α β 0 * rel (fun j => α j.succ) (fun j => β j.succ) := by
  simp only [rel, List.ofFn_succ, List.prod_cons]; rfl
theorem relationDerivative_succ {g : ℕ} (α β : Fin (g + 1) → GL n A) (ξ : Fin (g + 1) ⊕ Fin (g + 1) → Matrix n n A) :
    RelationDerivative α β ξ = commutatorDerivative (α 0) (β 0) (ξ (.inl 0)) (ξ (.inr 0)) +
      ad (cm α β 0) (RelationDerivative (fun j => α j.succ) (fun j => β j.succ) (fun j => ξ (Sum.map Fin.succ Fin.succ j))) := by
  rw [relationDerivative_eq_sum, relationDerivative_eq_sum, Fin.sum_univ_succ, partial_product_zero_eq_one, adjoint_one_apply, adjoint_apply_sum]
  simp only [prefix_product_succ, adjoint_mul_apply, Sum.map_inl, Sum.map_inr]
theorem generator_values_succ {g : ℕ} (α β : Fin (g + 1) → GL n A) (i : Fin g ⊕ Fin g) :
    vl (fun j => α j.succ) (fun j => β j.succ) i = vl α β (Sum.map Fin.succ Fin.succ i) := by cases i <;> rfl
theorem entriesMemIdealPow_commutatorDerivative {j : ℕ} (a b : GL n A) {p q : Matrix n n A} (hp : entriesMemIdealPow J j p) (hq : entriesMemIdealPow J j q) : entriesMemIdealPow J j (commutatorDerivative a b p q) :=
  entriesMemIdealPow_sub (entriesMemIdealPow_sub (entriesMemIdealPow_add (entriesMemIdealPow_mul_right _ hp) (entriesMemIdealPow_adjoint _ (entriesMemIdealPow_mul_right _ hq))) (entriesMemIdealPow_adjoint _ (entriesMemIdealPow_mul_right _ hp))) (entriesMemIdealPow_adjoint _ (entriesMemIdealPow_mul_right _ hq))
theorem entriesMemIdealPow_relationDerivative {j g : ℕ} (α β : Fin g → GL n A) {ξ : Fin g ⊕ Fin g → Matrix n n A} (h : ∀ i, entriesMemIdealPow J j (ξ i)) : entriesMemIdealPow J j (RelationDerivative α β ξ) :=
  entriesMemIdealPow_sum _ fun i => entriesMemIdealPow_adjoint _ (entriesMemIdealPow_commutatorDerivative _ _ (h _) (h _))
theorem taylor_relation_eq_one_add_relationDerivative_mul (hJ : J ^ 2 = ⊥) {g : ℕ} (α β α' β' : Fin g → GL n A) (h : ∀ i, entriesMemIdealPow J 1 (vl α' β' i - vl α β i)) :
    (rel α' β').1 = (1 + RelationDerivative α β (vl α' β' - vl α β)) * (rel α β).1 := by
  induction g with
  | zero => simp [rel, RelationDerivative]
  | succ g ih =>
    have ev : vl (fun j => α' j.succ) (fun j => β' j.succ) - vl (fun j => α j.succ) (fun j => β j.succ) =
        fun j => (vl α' β' - vl α β) (Sum.map Fin.succ Fin.succ j) := funext fun j => by cases j <;> rfl
    have e := ih (fun j => α j.succ) (fun j => β j.succ) (fun j => α' j.succ) (fun j => β' j.succ) (fun i => by rw [generator_values_succ, generator_values_succ]; exact h _)
    rw [ev] at e
    have c := commutator_perturbation_first_order hJ (entriesMemIdealPow_mul_right _ (h (.inl 0))) (entriesMemIdealPow_mul_right _ (h (.inr 0)))
      (eq_one_add_mul_inv_mul_of_eq_add (u := α 0) (u' := α' 0) _ (by simp [vl])) (eq_one_add_mul_inv_mul_of_eq_add (u := β 0) (u' := β' 0) _ (by simp [vl]))
    rw [surface_relation_succ, surface_relation_succ α β, relationDerivative_succ]
    exact mul_eq_one_add_ad_mul_of_sq_zero hJ (entriesMemIdealPow_commutatorDerivative _ _ (h _) (h _)) (entriesMemIdealPow_relationDerivative _ _ fun _ => h _) c e
def generalLinearMapOfRingHom (f : A →+* B) : GL n A →* GL n B := Units.map f.mapMatrix.toMonoidHom
theorem val_generalLinearMapOfRingHom (f : A →+* B) (u : GL n A) : (generalLinearMapOfRingHom f u).1 = u.1.map f := rfl
theorem val_inv_generalLinearMapOfRingHom (f : A →+* B) (u : GL n A) : ((generalLinearMapOfRingHom f u)⁻¹).1 = (u⁻¹).1.map f := rfl
theorem adjoint_generalLinearMapOfRingHom_map (f : A →+* B) (u : GL n A) (x : Matrix n n A) : ad (generalLinearMapOfRingHom f u) (x.map f) = (ad u x).map f := by
  simp only [ad, val_generalLinearMapOfRingHom, val_inv_generalLinearMapOfRingHom, Matrix.map_mul]
theorem commutatorDerivative_map (f : A →+* B) (a b : GL n A) (p q : Matrix n n A) :
    commutatorDerivative (generalLinearMapOfRingHom f a) (generalLinearMapOfRingHom f b) (p.map f) (q.map f) = (commutatorDerivative a b p q).map f := by
  have e1 : generalLinearMapOfRingHom f a * generalLinearMapOfRingHom f b * (generalLinearMapOfRingHom f a)⁻¹ = generalLinearMapOfRingHom (n := n) f (a * b * a⁻¹) := by simp
  have e2 : generalLinearMapOfRingHom f a * generalLinearMapOfRingHom f b * (generalLinearMapOfRingHom f a)⁻¹ * (generalLinearMapOfRingHom f b)⁻¹ = generalLinearMapOfRingHom (n := n) f (a * b * a⁻¹ * b⁻¹) := by simp
  have e3 : p.map f * ((generalLinearMapOfRingHom f a)⁻¹).1 = (p * (a⁻¹).1).map f := by rw [val_inv_generalLinearMapOfRingHom, Matrix.map_mul]
  have e4 : q.map f * ((generalLinearMapOfRingHom f b)⁻¹).1 = (q * (b⁻¹).1).map f := by rw [val_inv_generalLinearMapOfRingHom, Matrix.map_mul]
  rw [commutatorDerivative, commutatorDerivative, e2, e1, e3, e4, adjoint_generalLinearMapOfRingHom_map, adjoint_generalLinearMapOfRingHom_map, adjoint_generalLinearMapOfRingHom_map]
  show _ = f.mapMatrix _
  simp only [map_sub, map_add]; rfl
theorem linearisation_commutatorMap {G H : Type} [Group G] [Group H] (φ : G →* H) {g : ℕ} (a b : Fin g → G) :
    cm (fun j => φ (a j)) (fun j => φ (b j)) = fun i => φ (cm a b i) := funext fun i => by simp [cm]
theorem linearisation_prefixProdMap {G H : Type} [Group G] [Group H] (φ : G →* H) {g : ℕ} (a b : Fin g → G) (i : Fin g) :
    pf (fun j => φ (a j)) (fun j => φ (b j)) i = φ (pf a b i) := by
  rw [pf, pf, linearisation_commutatorMap, map_list_prod, List.map_take, List.map_ofFn]; rfl
theorem linearisation_relationMap {G H : Type} [Group G] [Group H] (φ : G →* H) {g : ℕ} (a b : Fin g → G) :
    rel (fun j => φ (a j)) (fun j => φ (b j)) = φ (rel a b) := by
  simp only [rel, map_list_prod, List.map_ofFn, Function.comp_def, map_mul, map_inv]
theorem generator_values_generalLinearMapOfRingHom (f : A →+* B) {g : ℕ} (α β : Fin g → GL n A) (i : Fin g ⊕ Fin g) :
    vl (fun j => generalLinearMapOfRingHom f (α j)) (fun j => generalLinearMapOfRingHom f (β j)) i = (vl α β i).map f := by cases i <;> rfl
theorem relationDerivative_generalLinearMapOfRingHom (f : A →+* B) {g : ℕ} (α β : Fin g → GL n A) (ξ : Fin g ⊕ Fin g → Matrix n n A) :
    RelationDerivative (fun j => generalLinearMapOfRingHom f (α j)) (fun j => generalLinearMapOfRingHom f (β j)) (fun i => (ξ i).map f) = (RelationDerivative α β ξ).map f := by
  rw [relationDerivative_eq_sum, relationDerivative_eq_sum]
  show _ = f.mapMatrix _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [linearisation_prefixProdMap, commutatorDerivative_map, adjoint_generalLinearMapOfRingHom_map]; rfl
end
end ProPGrothendieck.SurfaceGroupOuterActions.B
