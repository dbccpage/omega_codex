import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.ConjugationInvariance

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix ProPGrothendieck.SurfaceGroupOuterActions.B
variable {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] {g : ℕ}
theorem ck_eq_trace_prod_mul_inverse (r x y : Fin g ⊕ Fin g → Matrix n n A) :
    K.ck r x y = ((List.ofFn (triangularCommutatorFactor r x y)).prod 0 2 * Ring.inverse ((List.ofFn (triangularCommutatorFactor r x y)).prod 0 0)).trace := rfl
theorem ckGd_prod_ckG_of_isUnit (r : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) : IsCupProductMatrixForm fun x y => (List.ofFn (triangularCommutatorFactor r x y)).prod := by
  simpa only [List.ofFn_eq_map] using triangular_bilinear_list_prod (fun i x y => triangularCommutatorFactor r x y i) (triangular_bilinear_commutatorFactor r hr) (List.finRange g)
theorem isUnit_prod_ckG_zero_zero (r x y : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) : IsUnit ((List.ofFn (triangularCommutatorFactor r x y)).prod 0 0) := by
  have u : ∀ i, IsUnit (upperTriangularThree (r i) (x i) (y i) 0) := fun i => (upperTriangularThree_isUnit_and_inverse (hr i) _ _ _).1
  have h : IsUnit (List.ofFn (triangularCommutatorFactor r x y)).prod := List.prod_isUnit <| List.forall_mem_ofFn_iff.2 fun i =>
    (((u _).mul (u _)).mul (u _).ringInverse).mul (u _).ringInverse
  obtain ⟨c, X, Y, W, e⟩ := ckGd_prod_ckG_of_isUnit r hr
  have e := e x y
  dsimp only at e
  rw [e] at h ⊢
  obtain ⟨N, h⟩ := h.exists_right_inv
  exact .of_mul_eq_one (N 2 2) (by simpa [upperTriangularThree, mul_apply, Fin.sum_univ_three] using congrFun (congrFun h 2) 2)
theorem cupForm_one_eq_trace (x y : Fin g ⊕ Fin g → Matrix n n A) : K.ck 1 x y = (mu x y).trace := by
  obtain ⟨c, X, Y, W, e⟩ := ckGd_prod_ckG_of_isUnit (1 : Fin g ⊕ Fin g → Matrix n n A) fun _ => isUnit_one
  have h : triangularCommutatorFactor (1 : Fin g ⊕ Fin g → Matrix n n A) 0 0 = fun _ => 1 := funext fun i => by simp [triangularCommutatorFactor, upperTriangularThree_one]
  have : c = 1 := by simpa [h, upperTriangularThree] using (congrFun (congrFun (e 0 0) 0) 0).symm
  rw [ck_eq_trace_prod_mul_inverse, ← cup_one_eq_trace_mu, cup_eq_trace_prod_corner, show (List.ofFn (triangularCommutatorFactor 1 x y)).prod 0 0 = 1 from (congrFun (congrFun (e x y) 0) 0).trans this, Ring.inverse_one, mul_one]
theorem exists_bilinear_eq_ck (r : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) :
    ∃ W : (Fin g ⊕ Fin g → Matrix n n A) →ₗ[A] (Fin g ⊕ Fin g → Matrix n n A) →ₗ[A] A, ∀ x y, K.ck r x y = W x y := by
  obtain ⟨c, X, Y, W, e⟩ := ckGd_prod_ckG_of_isUnit r hr
  refine ⟨W.compr₂ (traceLinearMap n A A ∘ₗ LinearMap.mulRight A (Ring.inverse c)), fun x y => ?_⟩
  have e2 := e x y; dsimp only at e2
  rw [ck_eq_trace_prod_mul_inverse, e2]; rfl
theorem ck_hom_eq_trace_map {B : Type} [CommRing B] (φ : Matrix n n A →+* Matrix n n B) (r x y : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) :
    K.ck (fun i => φ (r i)) (fun i => φ (x i)) (fun i => φ (y i)) =
      (φ ((List.ofFn (triangularCommutatorFactor r x y)).prod 0 2 * Ring.inverse ((List.ofFn (triangularCommutatorFactor r x y)).prod 0 0))).trace := by
  rw [ck_eq_trace_prod_mul_inverse, prod_commutatorFactor_map φ.mapMatrix φ (fun r x y => by
    ext i j : 1; fin_cases i <;> fin_cases j <;> first | rfl | exact map_zero φ) r x y hr, map_mul, map_ringInverse_of_isUnit φ (isUnit_prod_ckG_zero_zero r x y hr)]
  rfl
theorem ck_map_ringHom {B : Type} [CommRing B] (f : A →+* B) (r x y : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) :
    K.ck (fun i => (r i).map f) (fun i => (x i).map f) (fun i => (y i).map f) = f (K.ck r x y) :=
  (ck_hom_eq_trace_map f.mapMatrix r x y hr).trans (AddMonoidHom.map_trace f _).symm
theorem ck_conj_invariant (r x y : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) (P : GL n A) :
    K.ck (ad P ∘ r) (ad P ∘ x) (ad P ∘ y) = K.ck r x y :=
  (ck_hom_eq_trace_map (conjRingHomOfInverse _ _ P.inv_mul P.mul_inv) r x y hr).trans (trace_units_conj P _)
theorem ck_trivSqZeroExt_map {N N' : Type} [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N]
    [AddCommGroup N'] [Module A N'] [Module Aᵐᵒᵖ N'] [IsCentralScalar A N'] (L : N →ₗ[A] N')
    (r x y : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) (u v w : Fin g ⊕ Fin g → Matrix n n N) :
    K.ck (trivSqZeroExtMatrixFamily N' r fun i => (u i).map L) (trivSqZeroExtMatrixFamily N' x fun i => (v i).map L) (trivSqZeroExtMatrixFamily N' y fun i => (w i).map L) =
      TrivSqZeroExt.map L (K.ck (trivSqZeroExtMatrixFamily N r u) (trivSqZeroExtMatrixFamily N x v) (trivSqZeroExtMatrixFamily N y w)) := by
  have e : ∀ (s : Fin g ⊕ Fin g → Matrix n n A) (z : Fin g ⊕ Fin g → Matrix n n N),
      (trivSqZeroExtMatrixFamily N' s fun i => (z i).map L) = fun i => (trivSqZeroExtMatrixFamily N s z i).map (TrivSqZeroExt.map L).toRingHom := by
    intro s z; funext i; ext k l <;> simp [trivSqZeroExtMatrixFamily] <;> rfl
  rw [e, e, e, ck_map_ringHom]
  · rfl
  · intro i; apply isUnit_of_isUnit_map_fst; convert hr i using 1; ext k l; rfl
theorem isLinearMap_snd_ck_dual (r x y : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) :
    IsLinearMap A fun t : Fin 3 → Fin g ⊕ Fin g → Matrix n n A => (K.ck (du r (t 0)) (du x (t 1)) (du y (t 2))).snd := by
  constructor
  · intro t t'
    let P : Fin 3 → Fin g ⊕ Fin g → Matrix n n (A × A) := fun j i => .of fun k l => (t j i k l, t' j i k l)
    have e : ∀ (L : A × A →ₗ[A] A) (T : Fin 3 → Fin g ⊕ Fin g → Matrix n n A), (∀ j i, (P j i).map L = T j i) →
        K.ck (du r (T 0)) (du x (T 1)) (du y (T 2)) =
          TrivSqZeroExt.map L (K.ck (trivSqZeroExtMatrixFamily _ r (P 0)) (trivSqZeroExtMatrixFamily _ x (P 1)) (trivSqZeroExtMatrixFamily _ y (P 2))) := by
      intro L T hT
      have h0 : T 0 = fun i => (P 0 i).map L := funext fun i => (hT 0 i).symm
      have h1 : T 1 = fun i => (P 1 i).map L := funext fun i => (hT 1 i).symm
      have h2 : T 2 = fun i => (P 2 i).map L := funext fun i => (hT 2 i).symm
      rw [h0, h1, h2]; exact ck_trivSqZeroExt_map L r x y hr _ _ _
    rw [e (LinearMap.fst A A A + LinearMap.snd A A A) (t + t') (fun j i => by ext; rfl),
      e (LinearMap.fst A A A) t (fun j i => by ext; rfl), e (LinearMap.snd A A A) t' (fun j i => by ext; rfl)]
    simp
  · intro c t
    have h0 : ∀ j, (c • t) j = fun i => (t j i).map (c • LinearMap.id : A →ₗ[A] A) := fun j => funext fun i => by ext; rfl
    rw [h0, h0, h0]
    calc (K.ck (du r fun i => (t 0 i).map (c • LinearMap.id : A →ₗ[A] A)) (du x fun i => (t 1 i).map (c • LinearMap.id : A →ₗ[A] A))
          (du y fun i => (t 2 i).map (c • LinearMap.id : A →ₗ[A] A))).snd =
        (TrivSqZeroExt.map (c • LinearMap.id : A →ₗ[A] A) (K.ck (du r (t 0)) (du x (t 1)) (du y (t 2)))).snd :=
          congrArg TrivSqZeroExt.snd (ck_trivSqZeroExt_map _ r x y hr (t 0) (t 1) (t 2))
      _ = _ := by simp
theorem snd_ck_dual_leibniz (r x y : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) (x' y' : Fin g ⊕ Fin g → Matrix n n A) :
    (K.ck (du r 0) (du x x') (du y y')).snd = K.ck r x' y + K.ck r x y' := by
  obtain ⟨W, e⟩ := exists_bilinear_eq_ck (fun i => (r i).map (TrivSqZeroExt.inlHom A A)) fun i => (hr i).map (TrivSqZeroExt.inlHom A A).mapMatrix
  have e0 : du r 0 = fun i => (r i).map (TrivSqZeroExt.inlHom A A) := by rw [du_eq_map_inlHom_add_eps_smul]; funext i; simp
  have ex : ∀ u u' : Fin g ⊕ Fin g → Matrix n n A, du u u' = (fun i => (u i).map (TrivSqZeroExt.inlHom A A)) +
      (DualNumber.eps : DualNumber A) • fun i => (u' i).map (TrivSqZeroExt.inlHom A A) := by
    intro u u'; rw [du_eq_map_inlHom_add_eps_smul]; rfl
  have nat : ∀ u v : Fin g ⊕ Fin g → Matrix n n A, W (fun i => (u i).map (TrivSqZeroExt.inlHom A A))
      (fun i => (v i).map (TrivSqZeroExt.inlHom A A)) = TrivSqZeroExt.inl (K.ck r u v) := by
    intro u v; rw [← e]; exact ck_map_ringHom _ r u v hr
  rw [e0, ex x, ex y, e]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, nat]
  simp [smul_eq_mul, add_comm]
theorem cupForm_commutator_snd_eq_zero (r x y : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) (Z : Matrix n n A) :
    (K.ck (du r fun i => Z * r i - r i * Z) (du x fun i => Z * x i - x i * Z) (du y fun i => Z * y i - y i * Z)).snd = 0 := by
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
  rw [hc, hc, hc, ck_conj_invariant (fun i => (r i).map (TrivSqZeroExt.inlHom A A)) _ _ (fun i => (hr i).map (TrivSqZeroExt.inlHom A A).mapMatrix), ck_map_ringHom _ r x y hr]
  rfl
theorem onePunctureFamilies_CK_holds : CornerMatrixIdentities := by
  intro A n _ _ _ g
  refine ⟨cupForm_one_eq_trace, fun r x y hr => ?_⟩
  obtain ⟨W, e⟩ := exists_bilinear_eq_ck r hr
  refine ⟨?_, ?_, fun B _ f => ck_map_ringHom f r x y hr, ck_conj_invariant r x y hr, fun i D => isUnit_du_of_forall_isUnit r D hr i, isLinearMap_snd_ck_dual r x y hr, snd_ck_dual_leibniz r x y hr, cupForm_commutator_snd_eq_zero r x y hr⟩
  · rw [show K.ck r x = W x from funext (e x)]; exact (W x).isLinear
  · rw [show (K.ck r · y) = W.flip y from funext fun x => e x y]; exact (W.flip y).isLinear
end ProPGrothendieck.SurfaceGroupOuterActions.K
