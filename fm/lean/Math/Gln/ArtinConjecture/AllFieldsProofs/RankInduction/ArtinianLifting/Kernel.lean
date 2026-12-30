import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.ObstructionRepresentation
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.FirstOrderGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftOfKilledObstruction
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinAllFields.Gal.Pres TensorProduct

variable {n : ℕ} {C R₀ : Type} [CommRing C] [CommRing R₀] (N : Ideal C) [Module R₀ N]

def ιpair : MatrixVectorAlgebra n R₀ →+ N →+ El n C :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun z => ⟨Matrix.of fun i k => ((a.y i k • z : N) : C), fun j => ((a.u j • z : N) : C)⟩)
    (by intro z z'; refine El.ext (Matrix.ext fun i k => ?_) (funext fun j => ?_) <;> simp [smul_add]))
    (by intro a a'; refine AddMonoidHom.ext fun z => El.ext (Matrix.ext fun i k => ?_) (funext fun j => ?_) <;> simp [add_smul])

def ιN : MatrixVectorAlgebra n R₀ ⊗[R₀] N →+ El n C :=
  TensorProduct.liftAddHom (ιpair N) fun r a z => by
    refine El.ext (Matrix.ext fun i k => ?_) (funext fun j => ?_) <;> simp [ιpair, mul_smul, smul_comm r]

def Resid (g : El n C) (X : MatrixVectorAlgebra n R₀) : Prop :=
  ∀ z : N, (∀ i k, g.y i k * z = ((X.y i k • z : N) : C)) ∧ ∀ j, g.e j * z = (((toEl X).e j • z : N) : C)

theorem ιN_mem (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N) : ιN N m ∈ el N := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul a z => exact ⟨fun i k => (a.y i k • z).2, fun j => (a.u j • z).2⟩
  | add x y hx hy => rw [map_add]; exact add_mem hx hy


@[simp] theorem ιN_tmul_y (a : MatrixVectorAlgebra n R₀) (z : N) (i k) : (ιN N (a ⊗ₜ z)).y i k = ((a.y i k • z : N) : C) := by
  simp [ιN, ιpair]
@[simp] theorem ιN_tmul_e (a : MatrixVectorAlgebra n R₀) (z : N) (j) : (ιN N (a ⊗ₜ z)).e j = ((a.u j • z : N) : C) := by
  simp [ιN, ιpair]

def ιL (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N) : MatrixVectorAlgebra n C := MatrixVectorAlgebra.mk (ιN N m).y (ιN N m).e

def ResidL (B : MatrixVectorAlgebra n C) (X : MatrixVectorAlgebra n R₀) : Prop :=
  ∀ z : N, (∀ i k, B.y i k * z = ((X.y i k • z : N) : C)) ∧ ∀ j, B.u j * z = ((X.u j • z : N) : C)

theorem ιL_mul (B : MatrixVectorAlgebra n C) (X : MatrixVectorAlgebra n R₀) (hB : ResidL N B X) (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N) :
    ιL N m * B = ιL N ((LinearMap.mulRight R₀ X).rTensor N m) := by
  induction m using TensorProduct.induction_on with
  | zero => ext <;> simp [ιL]
  | add x y hx hy =>
    have e1 : ιL N (x + y) = ιL N x + ιL N y := by ext <;> simp [ιL]
    rw [e1, add_mul, hx, hy, map_add]; ext <;> simp [ιL]
  | tmul a z =>
    have r1 (i k) (c : R₀) : (((c • z : N) : C)) * B.y i k = (((X.y i k * c) • z : N) : C) := by
      rw [mul_comm, (hB (c • z)).1, mul_smul]
    have r2 (j) (c : R₀) : (((c • z : N) : C)) * B.u j = (((X.u j * c) • z : N) : C) := by
      rw [mul_comm, (hB (c • z)).2, mul_smul]
    ext i k
    · simp only [ιL, MatrixVectorAlgebra.mul_y, MatrixVectorAlgebra.mk_y, orderMul_apply, LinearMap.rTensor_tmul, LinearMap.mulRight_apply, ιN_tmul_y,
        Finset.sum_smul, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_assoc, r1]
      simp only [cst_zero]; split_ifs <;> simp [mul_comm]
    · simp only [ιL, MatrixVectorAlgebra.mul_u, MatrixVectorAlgebra.mk_y, MatrixVectorAlgebra.mk_u, LinearMap.rTensor_tmul, LinearMap.mulRight_apply, ιN_tmul_y, ιN_tmul_e,
        add_smul, Submodule.coe_add, r1, r2]
      ring_nf


theorem mul_ιL (B : MatrixVectorAlgebra n C) (X : MatrixVectorAlgebra n R₀) (hB : ResidL N B X) (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N) :
    B * ιL N m = ιL N ((LinearMap.mulLeft R₀ X).rTensor N m) := by
  induction m using TensorProduct.induction_on with
  | zero => ext <;> simp [ιL]
  | add x y hx hy =>
    have e1 : ιL N (x + y) = ιL N x + ιL N y := by ext <;> simp [ιL]
    rw [e1, mul_add, hx, hy, map_add]; ext <;> simp [ιL]
  | tmul a z =>
    have r1 (i k) (c : R₀) : B.y i k * (((c • z : N) : C)) = (((X.y i k * c) • z : N) : C) := by
      rw [(hB (c • z)).1, mul_smul]
    have r2 (j) (c : R₀) : B.u j * (((c • z : N) : C)) = (((X.u j * c) • z : N) : C) := by
      rw [(hB (c • z)).2, mul_smul]
    ext i k
    · simp only [ιL, MatrixVectorAlgebra.mul_y, MatrixVectorAlgebra.mk_y, orderMul_apply, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, ιN_tmul_y,
        Finset.sum_smul, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_assoc, r1]
      simp only [cst_zero]; split_ifs <;> simp
    · simp only [ιL, MatrixVectorAlgebra.mul_u, MatrixVectorAlgebra.mk_y, MatrixVectorAlgebra.mk_u, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, ιN_tmul_y, ιN_tmul_e,
        add_smul, Submodule.coe_add, r1, r2]

theorem tail_one_add (δ : Mat n C) (hδ : ∀ i k, δ i k ∈ N) (j : Fin n) : tail j (1 + δ) - 1 ∈ N := by
  rw [← Ideal.Quotient.eq, map_one, tail, map_prod]
  exact Finset.prod_eq_one fun i _ => by
    rw [Matrix.add_apply, Matrix.one_apply_eq, map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.2 (hδ i i), add_zero]

theorem toEl_one_add_of_mul_self_eq_bot (hN : N * N = ⊥) (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N) : toEl (1 + ιL N m) = 1 + ιN N m := by
  have hJ : ∀ a ∈ N, ∀ z ∈ N, a * z = 0 := fun a ha z hz => by
    have := Ideal.mul_mem_mul ha hz; rwa [hN, Ideal.mem_bot] at this
  have h := ιN_mem N m
  refine El.ext (by simp [ιL]) (funext fun j => ?_)
  have t1 := tail_one_add N (ιN N m).y h.1 j
  simp only [toEl_e, MatrixVectorAlgebra.add_u, MatrixVectorAlgebra.one_u, ιL, MatrixVectorAlgebra.mk_u, MatrixVectorAlgebra.add_y, MatrixVectorAlgebra.one_y, MatrixVectorAlgebra.mk_y, zero_add, add_e, Pi.add_apply]
  have : (ιN N m).e j * (tail j (1 + (ιN N m).y) - 1) = 0 := hJ _ (h.2 j) _ t1
  simp [El.one_e] at *; linear_combination this


theorem prod_act (g : El n C) (X : MatrixVectorAlgebra n R₀) (hg : Resid N g X) (s : Finset (Fin (n + 1))) (z : N) :
    (∏ i ∈ s, g.y i i) * z = (((∏ i ∈ s, X.y i i) • z : N) : C) := by
  induction s using Finset.induction_on generalizing z with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_assoc, ih, (hg _).1, mul_smul]

def liftOfGroupElement (g : El n C) : MatrixVectorAlgebra n C := MatrixVectorAlgebra.mk g.y fun j => g.e j * Ring.inverse (tail j g.y)

theorem toEl_liftA_of_isUnit_tail (g : El n C) (hgu : ∀ j, IsUnit (tail j g.y)) : toEl (liftOfGroupElement g) = g := by
  refine El.ext (by simp [liftOfGroupElement]) (funext fun j => ?_)
  simp [liftOfGroupElement, mul_assoc, Ring.inverse_mul_cancel _ (hgu j)]

theorem residL_liftOfGroupElement (g : El n C) (X : MatrixVectorAlgebra n R₀) (hg : Resid N g X) (hgu : ∀ j, IsUnit (tail j g.y)) :
    ResidL N (liftOfGroupElement g) X := fun z => ⟨(hg z).1, fun j => by
  let z' : N := ⟨Ring.inverse (tail j g.y) * z, N.mul_mem_left _ z.2⟩
  have e1 : tail j X.y • z' = z := Subtype.ext <| by
    have e0 : ((tail j X.y • z' : N) : C) = tail j g.y * z' := by simp only [tail]; rw [prod_act N g X hg]
    rw [e0]
    change tail j g.y * (Ring.inverse (tail j g.y) * z) = z
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (hgu j), one_mul]
  have e2 := (hg z').2 j
  simp only [toEl_e] at e2
  simp only [liftOfGroupElement, MatrixVectorAlgebra.mk_u, mul_assoc]
  change g.e j * (z' : C) = _
  rw [e2, mul_smul, e1]⟩


theorem groupElement_sum_matrix_apply {ι : Type} (s : Finset ι) (f : ι → El n C) (i k) : (∑ x ∈ s, f x).y i k = ∑ x ∈ s, (f x).y i k :=
  map_sum (AddMonoidHom.mk' (fun w : El n C => w.y i k) fun _ _ => rfl) f s
theorem groupElement_sum_e_apply {ι : Type} (s : Finset ι) (f : ι → El n C) (j) : (∑ x ∈ s, f x).e j = ∑ x ∈ s, (f x).e j :=
  map_sum (AddMonoidHom.mk' (fun w : El n C => w.e j) fun _ _ => rfl) f s

def ofCoords (a : Fin (n + 1) → Fin (n + 1) → N) (b : Fin n → N) : MatrixVectorAlgebra n R₀ ⊗[R₀] N :=
  ∑ i, ∑ k, MatrixVectorAlgebra.e i k ⊗ₜ a i k + ∑ j, MatrixVectorAlgebra.z j ⊗ₜ b j

theorem ιN_ofCoords (a : Fin (n + 1) → Fin (n + 1) → N) (b : Fin n → N) :
    ιN N (ofCoords (R₀ := R₀) N a b) = ⟨Matrix.of fun i k => (a i k : C), fun j => (b j : C)⟩ := by
  refine El.ext (Matrix.ext fun i k => ?_) (funext fun j => ?_)
  · simp [ofCoords, map_sum, groupElement_sum_matrix_apply, MatrixVectorAlgebra.e, MatrixVectorAlgebra.z, Matrix.single_apply, ite_smul]
    simp only [apply_ite (fun x : N => (x : C)), ite_and, ZeroMemClass.coe_zero]
    rw [Finset.sum_eq_single i (fun x _ hx => by simp [hx]) (by simp)]; simp
  · simp [ofCoords, map_sum, groupElement_sum_e_apply, MatrixVectorAlgebra.e, MatrixVectorAlgebra.z, Pi.single_apply, ite_smul]
    simp only [apply_ite (fun x : N => (x : C)), ZeroMemClass.coe_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem ofCoords_ιN (k : MatrixVectorAlgebra n R₀ ⊗[R₀] N) :
    ofCoords N (fun i l => ⟨(ιN N k).y i l, (ιN_mem N k).1 i l⟩) (fun j => ⟨(ιN N k).e j, (ιN_mem N k).2 j⟩) = k := by
  induction k using TensorProduct.induction_on with
  | zero => simp [ofCoords, show ∀ h, (⟨0, h⟩ : N) = 0 from fun _ => rfl]
  | add x y hx hy =>
    conv_rhs => rw [← hx, ← hy]
    have ey : ∀ i l, (⟨(ιN N (x + y)).y i l, (ιN_mem N _).1 i l⟩ : N) =
        ⟨(ιN N x).y i l, (ιN_mem N _).1 i l⟩ + ⟨(ιN N y).y i l, (ιN_mem N _).1 i l⟩ := fun i l => Subtype.ext (by simp)
    have ee : ∀ j, (⟨(ιN N (x + y)).e j, (ιN_mem N _).2 j⟩ : N) =
        ⟨(ιN N x).e j, (ιN_mem N _).2 j⟩ + ⟨(ιN N y).e j, (ιN_mem N _).2 j⟩ := fun j => Subtype.ext (by simp)
    simp only [ofCoords, ey, ee, TensorProduct.tmul_add, Finset.sum_add_distrib]
    abel
  | tmul a z =>
    have e1 : ∀ i l, (⟨(ιN N (a ⊗ₜ z)).y i l, (ιN_mem N _).1 i l⟩ : N) = a.y i l • z := fun i l => Subtype.ext (by simp)
    have e2 : ∀ j, (⟨(ιN N (a ⊗ₜ z)).e j, (ιN_mem N _).2 j⟩ : N) = a.u j • z := fun j => Subtype.ext (by simp)
    simp only [ofCoords, e1, e2, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, ← TensorProduct.add_tmul]
    congr 1; exact (MatrixVectorAlgebra.eq_sum a).symm

theorem ιN_injective : Function.Injective (ιN (n := n) (R₀ := R₀) N) := fun k k' e => by
  rw [← ofCoords_ιN N k, ← ofCoords_ιN N k']
  congr 1 <;> funext <;> apply Subtype.ext <;> simp [e]


theorem tail_add_sub (y δ : Mat n C) (hδ : ∀ i k, δ i k ∈ N) (j : Fin n) : tail j (y + δ) - tail j y ∈ N := by
  rw [← Ideal.Quotient.eq, tail, tail, map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Matrix.add_apply, map_add, Ideal.Quotient.eq_zero_iff_mem.2 (hδ i i), add_zero]

theorem toEl_liftA_add_sub (hN : N * N = ⊥) (g : El n C) (hgu : ∀ j, IsUnit (tail j g.y)) (k : MatrixVectorAlgebra n R₀ ⊗[R₀] N) :
    toEl (liftOfGroupElement g + ιL N k) - g = ⟨(ιN N k).y, fun j => (ιN N k).e j * tail j g.y +
      (liftOfGroupElement g).u j * (tail j (g.y + (ιN N k).y) - tail j g.y)⟩ := by
  have hJ : ∀ a ∈ N, ∀ z ∈ N, a * z = 0 := fun a ha z hz => by
    have := Ideal.mul_mem_mul ha hz; rwa [hN, Ideal.mem_bot] at this
  have h := ιN_mem N k
  refine El.ext (by simp [liftOfGroupElement, ιL]) (funext fun j => ?_)
  have t1 := tail_add_sub N g.y (ιN N k).y h.1 j
  have z1 : (ιN N k).e j * (tail j (g.y + (ιN N k).y) - tail j g.y) = 0 := hJ _ (h.2 j) _ t1
  have z2 : (liftOfGroupElement g).u j * tail j g.y = g.e j := by
    simp [liftOfGroupElement, mul_assoc, Ring.inverse_mul_cancel _ (hgu j)]
  simp only [sub_e, toEl_e, MatrixVectorAlgebra.add_u, MatrixVectorAlgebra.add_y, Pi.sub_apply]
  have ey : (liftOfGroupElement g).y = g.y := rfl
  have eu : (ιL N k).u j = (ιN N k).e j := rfl
  have ey' : (ιL N k).y = (ιN N k).y := rfl
  rw [Pi.add_apply, eu, ey', ey]
  linear_combination z1 + z2

theorem rTensor_mulLeft_inv (X Xi : MatrixVectorAlgebra n R₀) (h : X * Xi = 1) (k : MatrixVectorAlgebra n R₀ ⊗[R₀] N) :
    (LinearMap.mulLeft R₀ X).rTensor N ((LinearMap.mulLeft R₀ Xi).rTensor N k) = k := by
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have : LinearMap.mulLeft R₀ X ∘ₗ LinearMap.mulLeft R₀ Xi = LinearMap.id :=
    LinearMap.ext fun a => by simp [← mul_assoc, h]
  rw [this, LinearMap.rTensor_id, LinearMap.id_apply]

theorem gmul_one_add_one_add (hN : N * N = ⊥) (t : Fin n → C) (m m' : MatrixVectorAlgebra n R₀ ⊗[R₀] N) :
    groupLaw₂ t (1 + ιN N m) (1 + ιN N m') = 1 + ιN N (m + m') := by
  have hJ : ∀ a ∈ N, ∀ z ∈ N, a * z = 0 := fun a ha z hz => by
    have := Ideal.mul_mem_mul ha hz; rwa [hN, Ideal.mem_bot] at this
  rw [groupMul_add_add hJ le_rfl (by simp) (by simp) (ιN_mem N m) (ιN_mem N m'), groupMul_one, map_add, add_assoc]

theorem one_add_gmul_eq_gmul_one_add (hN : N * N = ⊥) (t : Fin n → C) (ht : ∀ j, ∀ z ∈ N, t j * z = 0) (g : El n C) (X : MatrixVectorAlgebra n R₀)
    (hg : Resid N g X) (hgu : ∀ j, IsUnit (tail j g.y)) (hXu : ∀ j, IsUnit (tail j X.y)) (m m' : MatrixVectorAlgebra n R₀ ⊗[R₀] N)
    (h : (LinearMap.mulLeft R₀ X).rTensor N m' = (LinearMap.mulRight R₀ X).rTensor N m) :
    groupLaw₂ t (1 + ιN N m) g = groupLaw₂ t g (1 + ιN N m') := by
  have hJ : ∀ a ∈ N.annihilator, ∀ z ∈ N, a * z = 0 := fun a ha z hz => (Submodule.mem_annihilator.1 ha) z hz
  have ht' : ∀ j, t j - (0 : Fin n → C) j ∈ N.annihilator := fun j =>
    Submodule.mem_annihilator.2 fun z hz => by simpa using ht j z hz
  have f1 := first_order hJ (t := t) (t' := 0) (g := 1) (g' := 1) (h := g) (h' := g) (z := ιN N m) (w := 0) ht'
    (by simp) (by simp) (ιN_mem N m) (zero_mem _)
  have f2 := first_order hJ (t := t) (t' := 0) (g := g) (g' := g) (h := 1) (h' := 1) (z := 0) (w := ιN N m') ht'
    (by simp) (by simp) (zero_mem _) (ιN_mem N m')
  simp only [add_zero, zero_add, one_groupMul, groupMul_one] at f1 f2
  have hAX := residL_liftOfGroupElement N g X hg hgu
  have key : groupLaw₂ 0 (1 + ιN N m) g = groupLaw₂ 0 g (1 + ιN N m') := by
    rw [← toEl_one_add_of_mul_self_eq_bot N hN, ← toEl_one_add_of_mul_self_eq_bot N hN, ← toEl_liftA_of_isUnit_tail g hgu, ← toEl_mul_eq_gmul, ← toEl_mul_eq_gmul]
    congr 1
    rw [add_mul, mul_add, one_mul, mul_one, ιL_mul N _ X hAX, mul_ιL N _ X hAX, h]
  rw [← sub_left_inj (a := g), f1, f2, key]

theorem existsUnique_eq_gmul_one_add (hN : N * N = ⊥) (t : Fin n → C) (ht : ∀ j, ∀ z ∈ N, t j * z = 0) (g : El n C) (X : MatrixVectorAlgebra n R₀)
    (hg : Resid N g X) (hgu : ∀ j, IsUnit (tail j g.y)) (hXu : IsUnit X) (g' : El n C) (hg' : g' - g ∈ el N) :
    ∃! m : MatrixVectorAlgebra n R₀ ⊗[R₀] N, g' = groupLaw₂ t g (1 + ιN N m) := by
  have hJ : ∀ a ∈ N.annihilator, ∀ z ∈ N, a * z = 0 := fun a ha z hz => (Submodule.mem_annihilator.1 ha) z hz
  have ht' : ∀ j, t j - (0 : Fin n → C) j ∈ N.annihilator := fun j =>
    Submodule.mem_annihilator.2 fun z hz => by simpa using ht j z hz
  have hAX := residL_liftOfGroupElement N g X hg hgu
  obtain ⟨Xi, hXi⟩ : ∃ Xi, X * Xi = 1 := ⟨↑hXu.unit⁻¹, hXu.mul_val_inv⟩
  obtain ⟨Xi', hXi'⟩ : ∃ Xi', Xi' * X = 1 := ⟨↑hXu.unit⁻¹, hXu.val_inv_mul⟩
  have key : ∀ m : MatrixVectorAlgebra n R₀ ⊗[R₀] N, groupLaw₂ t g (1 + ιN N m) - g = toEl (liftOfGroupElement g + ιL N ((LinearMap.mulLeft R₀ X).rTensor N m)) - g := by
    intro m
    have f2 := first_order hJ (t := t) (t' := 0) (g := g) (g' := g) (h := 1) (h' := 1) (z := 0) (w := ιN N m) ht'
      (by simp) (by simp) (zero_mem _) (ιN_mem N m)
    simp only [add_zero, zero_add, groupMul_one] at f2
    rw [f2, ← toEl_one_add_of_mul_self_eq_bot N hN, ← toEl_liftA_of_isUnit_tail g hgu, ← toEl_mul_eq_gmul, mul_add, mul_one, mul_ιL N _ X hAX, toEl_liftA_of_isUnit_tail g hgu]
  have hΦ := toEl_liftA_add_sub (R₀ := R₀) N hN g hgu
  have inj : ∀ k k' : MatrixVectorAlgebra n R₀ ⊗[R₀] N, toEl (liftOfGroupElement g + ιL N k) - g = toEl (liftOfGroupElement g + ιL N k') - g → k = k' := by
    intro k k' e
    rw [hΦ, hΦ] at e
    have ey := congrArg El.y e
    have ee := fun j => congrFun (congrArg El.e e) j
    dsimp only at ey ee
    simp only [ey] at ee
    apply ιN_injective N
    refine El.ext ey (funext fun j => ?_)
    have := add_right_cancel (ee j)
    exact (hgu j).mul_left_injective this
  have injX : ∀ m m' : MatrixVectorAlgebra n R₀ ⊗[R₀] N, (LinearMap.mulLeft R₀ X).rTensor N m = (LinearMap.mulLeft R₀ X).rTensor N m' → m = m' := by
    intro m m' e
    have := congrArg ((LinearMap.mulLeft R₀ Xi').rTensor N) e
    rwa [rTensor_mulLeft_inv N Xi' X hXi', rTensor_mulLeft_inv N Xi' X hXi'] at this
  have hd := hg'
  let bcoord : Fin n → N := fun j => ⟨Ring.inverse (tail j g.y) * ((g' - g).e j - (liftOfGroupElement g).u j *
      (tail j (g.y + (g' - g).y) - tail j g.y)), N.mul_mem_left _ (N.sub_mem (hd.2 j)
      (N.mul_mem_left _ (tail_add_sub N g.y _ hd.1 j)))⟩
  let k := ofCoords (R₀ := R₀) N (fun i l => ⟨(g' - g).y i l, hd.1 i l⟩) bcoord
  have hk : ιN N k = ⟨(g' - g).y, fun j => (bcoord j : C)⟩ := by
    rw [ιN_ofCoords]; rfl
  have ek : toEl (liftOfGroupElement g + ιL N k) - g = g' - g := by
    rw [hΦ, hk]
    refine El.ext rfl (funext fun j => ?_)
    simp only [bcoord]
    have u := hgu j
    calc _ = Ring.inverse (tail j g.y) * tail j g.y * ((g' - g).e j - (liftOfGroupElement g).u j *
          (tail j (g.y + (g' - g).y) - tail j g.y)) + (liftOfGroupElement g).u j * (tail j (g.y + (g' - g).y) - tail j g.y) := by ring
      _ = (g' - g).e j := by rw [Ring.inverse_mul_cancel _ u]; ring
  refine ⟨(LinearMap.mulLeft R₀ Xi).rTensor N k, ?_, fun m hm => ?_⟩
  · have := key ((LinearMap.mulLeft R₀ Xi).rTensor N k)
    rw [rTensor_mulLeft_inv N X Xi hXi, ek] at this
    exact (sub_left_inj.1 this).symm
  · apply injX
    rw [rTensor_mulLeft_inv N X Xi hXi]
    apply inj
    rw [← key, ← hm, ek]

end ArtinAllFieldsProofs.LiftOfKilledObstruction
