import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.Bilinearity

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open Matrix

section
variable {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] {g : ℕ}

theorem prod_commutatorFactor_map {B m : Type} [CommRing B] [Fintype m] [DecidableEq m]
    (Φ : Matrix (Fin 3) (Fin 3) (Matrix n n A) →+* Matrix (Fin 3) (Fin 3) (Matrix m m B)) (ψ : Matrix n n A → Matrix m m B)
    (hΦ : ∀ r x y, Φ (upperTriangularThree r x y 0) = upperTriangularThree (ψ r) (ψ x) (ψ y) 0) (r x y : Fin g ⊕ Fin g → Matrix n n A)
    (hr : ∀ i, IsUnit (r i)) :
    (List.ofFn (triangularCommutatorFactor (fun i => ψ (r i)) (fun i => ψ (x i)) (fun i => ψ (y i)))).prod = Φ (List.ofFn (triangularCommutatorFactor r x y)).prod := by
  rw [map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  simp only [Function.comp_apply, triangularCommutatorFactor, map_mul, map_ringInverse_of_isUnit Φ ((upperTriangularThree_isUnit_and_inverse (hr (.inl i)) _ _ _).1),
    map_ringInverse_of_isUnit Φ ((upperTriangularThree_isUnit_and_inverse (hr (.inr i)) _ _ _).1), hΦ]

theorem cup_map₂ {B : Type} [CommRing B] (f : A →+* B) (r x y : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) :
    cup (fun i => (r i).map f) (fun i => (x i).map f) (fun i => (y i).map f) = f (cup r x y) := by
  rw [cup_eq_trace_prod_corner, cup_eq_trace_prod_corner, prod_commutatorFactor_map f.mapMatrix.mapMatrix (fun M => M.map f) (fun r x y => by
    ext i j : 1; fin_cases i <;> fin_cases j <;> first | rfl | exact Matrix.map_zero f (map_zero f)) r x y hr]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.trace, Matrix.diag_apply, map_sum]

def conjRingHomOfInverse {S : Type} [Ring S] (u v : S) (h : v * u = 1) (h' : u * v = 1) : S →+* S where
  toFun x := u * x * v
  map_one' := by simp [h']
  map_mul' x y := by simp only [mul_assoc]; rw [← mul_assoc v u, h, one_mul]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]

theorem cup_ad_comp (r x y : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) (P : GL n A) :
    cup (ad P ∘ r) (ad P ∘ x) (ad P ∘ y) = cup r x y := by
  have h : (diagonal fun _ : Fin 3 => P⁻¹.1) * diagonal (fun _ => P.1) = 1 := by simp
  have h' : (diagonal fun _ : Fin 3 => P.1) * diagonal (fun _ => P⁻¹.1) = 1 := by simp
  rw [cup_eq_trace_prod_corner, cup_eq_trace_prod_corner, show ad P ∘ r = fun i => ad P (r i) from rfl, show ad P ∘ x = fun i => ad P (x i) from rfl,
    show ad P ∘ y = fun i => ad P (y i) from rfl, prod_commutatorFactor_map (conjRingHomOfInverse _ _ h h') (ad P) (fun r x y => by
      ext i j : 1
      simp only [conjRingHomOfInverse, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, diagonal_mul, mul_diagonal]
      fin_cases i <;> fin_cases j <;> simp [upperTriangularThree, ad]) r x y hr]
  simp only [conjRingHomOfInverse, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, diagonal_mul, mul_diagonal]
  rw [Matrix.trace_mul_cycle, Units.inv_mul, one_mul]

theorem isUnit_of_isUnit_map_fst {N : Type} [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N]
    (M : Matrix n n (TrivSqZeroExt A N)) (h : IsUnit (M.map TrivSqZeroExt.fst)) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  have e := RingHom.map_det (TrivSqZeroExt.fstHom A A N).toRingHom M
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TrivSqZeroExt.fstHom_apply] at e
  rw [e]; exact h

def trivSqZeroExtMatrixFamily (N : Type) [AddCommGroup N] [Module A N] (r : Fin g ⊕ Fin g → Matrix n n A) (u : Fin g ⊕ Fin g → Matrix n n N)
    (i : Fin g ⊕ Fin g) : Matrix n n (TrivSqZeroExt A N) := .of fun k l => ⟨r i k l, u i k l⟩

theorem cup_trivSqZeroExt_map {N N' : Type} [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N]
    [AddCommGroup N'] [Module A N'] [Module Aᵐᵒᵖ N'] [IsCentralScalar A N'] (L : N →ₗ[A] N')
    (r x y : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) (u v w : Fin g ⊕ Fin g → Matrix n n N) :
    cup (trivSqZeroExtMatrixFamily N' r fun i => (u i).map L) (trivSqZeroExtMatrixFamily N' x fun i => (v i).map L) (trivSqZeroExtMatrixFamily N' y fun i => (w i).map L) =
      TrivSqZeroExt.map L (cup (trivSqZeroExtMatrixFamily N r u) (trivSqZeroExtMatrixFamily N x v) (trivSqZeroExtMatrixFamily N y w)) := by
  have e : ∀ (s : Fin g ⊕ Fin g → Matrix n n A) (z : Fin g ⊕ Fin g → Matrix n n N),
      (trivSqZeroExtMatrixFamily N' s fun i => (z i).map L) = fun i => (trivSqZeroExtMatrixFamily N s z i).map (TrivSqZeroExt.map L).toRingHom := by
    intro s z; funext i; ext k l <;> simp [trivSqZeroExtMatrixFamily] <;> rfl
  rw [e, e, e, cup_map₂]
  · rfl
  · intro i; apply isUnit_of_isUnit_map_fst; convert hr i using 1; ext k l; rfl


theorem isUnit_du_of_forall_isUnit (r D : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) (i : Fin g ⊕ Fin g) :
    IsUnit (du r D i) :=
  isUnit_of_isUnit_map_fst (N := A) _ (by rw [show (du r D i).map TrivSqZeroExt.fst = r i from by ext; rfl]; exact hr i)

theorem isLinearMap_snd_cup_du (r x y : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) :
    IsLinearMap A fun t : Fin 3 → Fin g ⊕ Fin g → Matrix n n A => (cup (du r (t 0)) (du x (t 1)) (du y (t 2))).snd := by
  constructor
  · intro t t'
    let P : Fin 3 → Fin g ⊕ Fin g → Matrix n n (A × A) := fun j i => .of fun k l => (t j i k l, t' j i k l)
    have e : ∀ (L : A × A →ₗ[A] A) (T : Fin 3 → Fin g ⊕ Fin g → Matrix n n A), (∀ j i, (P j i).map L = T j i) →
        cup (du r (T 0)) (du x (T 1)) (du y (T 2)) =
          TrivSqZeroExt.map L (cup (trivSqZeroExtMatrixFamily _ r (P 0)) (trivSqZeroExtMatrixFamily _ x (P 1)) (trivSqZeroExtMatrixFamily _ y (P 2))) := by
      intro L T hT
      have h0 : T 0 = fun i => (P 0 i).map L := funext fun i => (hT 0 i).symm
      have h1 : T 1 = fun i => (P 1 i).map L := funext fun i => (hT 1 i).symm
      have h2 : T 2 = fun i => (P 2 i).map L := funext fun i => (hT 2 i).symm
      rw [h0, h1, h2]; exact cup_trivSqZeroExt_map L r x y hr _ _ _
    rw [e (LinearMap.fst A A A + LinearMap.snd A A A) (t + t') (fun j i => by ext; rfl),
      e (LinearMap.fst A A A) t (fun j i => by ext; rfl), e (LinearMap.snd A A A) t' (fun j i => by ext; rfl)]
    simp
  · intro c t
    have h0 : ∀ j, (c • t) j = fun i => (t j i).map (c • LinearMap.id : A →ₗ[A] A) := fun j => funext fun i => by ext; rfl
    rw [h0, h0, h0]
    calc (cup (du r fun i => (t 0 i).map (c • LinearMap.id : A →ₗ[A] A)) (du x fun i => (t 1 i).map (c • LinearMap.id : A →ₗ[A] A))
          (du y fun i => (t 2 i).map (c • LinearMap.id : A →ₗ[A] A))).snd =
        (TrivSqZeroExt.map (c • LinearMap.id : A →ₗ[A] A) (cup (du r (t 0)) (du x (t 1)) (du y (t 2)))).snd :=
          congrArg TrivSqZeroExt.snd (cup_trivSqZeroExt_map _ r x y hr (t 0) (t 1) (t 2))
      _ = _ := by simp

theorem du_eq_map_inlHom_add_eps_smul (r D : Fin g ⊕ Fin g → Matrix n n A) : du r D = fun i =>
    (r i).map (TrivSqZeroExt.inlHom A A) + (DualNumber.eps : DualNumber A) • (D i).map (TrivSqZeroExt.inlHom A A) := by
  funext i; ext k l <;> simp [du, smul_eq_mul] <;> rfl

theorem snd_cup_du_leibniz (r x y : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) (x' y' : Fin g ⊕ Fin g → Matrix n n A) :
    (cup (du r 0) (du x x') (du y y')).snd = cup r x' y + cup r x y' := by
  obtain ⟨W, e⟩ := exists_bilinear_eq_cup (fun i => (r i).map (TrivSqZeroExt.inlHom A A)) fun i => (hr i).map (TrivSqZeroExt.inlHom A A).mapMatrix
  have e0 : du r 0 = fun i => (r i).map (TrivSqZeroExt.inlHom A A) := by rw [du_eq_map_inlHom_add_eps_smul]; funext i; simp
  have ex : ∀ u u' : Fin g ⊕ Fin g → Matrix n n A, du u u' = (fun i => (u i).map (TrivSqZeroExt.inlHom A A)) +
      (DualNumber.eps : DualNumber A) • fun i => (u' i).map (TrivSqZeroExt.inlHom A A) := by
    intro u u'; rw [du_eq_map_inlHom_add_eps_smul]; rfl
  have nat : ∀ u v : Fin g ⊕ Fin g → Matrix n n A, W (fun i => (u i).map (TrivSqZeroExt.inlHom A A))
      (fun i => (v i).map (TrivSqZeroExt.inlHom A A)) = TrivSqZeroExt.inl (cup r u v) := by
    intro u v; rw [← e]; exact cup_map₂ _ r u v hr
  rw [e0, ex x, ex y, e]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, nat]
  simp [smul_eq_mul, add_comm]

theorem cup_inner_derivation_snd_eq_zero (r x y : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) (Z : Matrix n n A) :
    (cup (du r fun i => Z * r i - r i * Z) (du x fun i => Z * x i - x i * Z) (du y fun i => Z * y i - y i * Z)).snd = 0 := by
  have hee : (DualNumber.eps : DualNumber A) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  have m1 : (1 + (DualNumber.eps : DualNumber A) • Z.map (TrivSqZeroExt.inlHom A A)) *
      (1 - (DualNumber.eps : DualNumber A) • Z.map (TrivSqZeroExt.inlHom A A)) = 1 := by
    simp only [mul_sub, add_mul, one_mul, mul_one, smul_mul_smul_comm, hee, zero_smul]; abel
  have m2 : (1 - (DualNumber.eps : DualNumber A) • Z.map (TrivSqZeroExt.inlHom A A)) *
      (1 + (DualNumber.eps : DualNumber A) • Z.map (TrivSqZeroExt.inlHom A A)) = 1 := by
    simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, hee, zero_smul]; abel
  let P : GL n (DualNumber A) := ⟨_, _, m1, m2⟩
  have hm : ∀ M : Matrix n n A, (Z * M - M * Z).map (TrivSqZeroExt.inlHom A A) = Z.map (TrivSqZeroExt.inlHom A A) *
      M.map (TrivSqZeroExt.inlHom A A) - M.map (TrivSqZeroExt.inlHom A A) * Z.map (TrivSqZeroExt.inlHom A A) := fun M => by
    have := map_sub (TrivSqZeroExt.inlHom A A).mapMatrix (Z * M) (M * Z)
    rwa [map_mul, map_mul] at this
  have hc : ∀ s : Fin g ⊕ Fin g → Matrix n n A, (du s fun i => Z * s i - s i * Z) =
      ad P ∘ fun i => (s i).map (TrivSqZeroExt.inlHom A A) := by
    intro s; rw [du_eq_map_inlHom_add_eps_smul]; funext i
    simp only [Function.comp_apply, ad, P, Units.inv_mk, hm]
    simp only [add_mul, mul_sub, sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
      smul_smul, hee, zero_smul, add_zero, sub_zero, zero_add]
    abel
  rw [hc, hc, hc, cup_ad_comp (fun i => (r i).map (TrivSqZeroExt.inlHom A A)) _ _ (fun i => (hr i).map (TrivSqZeroExt.inlHom A A).mapMatrix), cup_map₂ _ r x y hr]
  rfl
end
end ProPGrothendieck.SurfaceGroupOuterActions.B
