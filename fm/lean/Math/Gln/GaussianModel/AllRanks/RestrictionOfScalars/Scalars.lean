import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Defs

noncomputable section
namespace Grand
open Module Matrix

structure Restriction (n : ℕ) [HasField n] (R S : Type) [CommRing R] [CommRing S] where
  lift : R →+* S
  emb : Fld n →+* S
  repr : S ≃+ (Fin (fdeg n) → R)
  repr_symm (u) : repr.symm u = ∑ a, lift (u a) * emb (fieldBasis n a)

namespace Restriction
variable {n : ℕ} [HasField n] {R S R' S' : Type} [CommRing R] [CommRing S] [CommRing R'] [CommRing S'] (e : Restriction n R S)

theorem sum_repr (x) : ∑ a, e.lift (e.repr x a) * e.emb (fieldBasis n a) = x := by rw [← repr_symm, AddEquiv.symm_apply_apply]
theorem repr_lift_mul (r x) : e.repr (e.lift r * x) = r • e.repr x := e.repr.eq_symm_apply.1 <| by
  simp [repr_symm, mul_assoc, ← Finset.mul_sum, sum_repr]
theorem repr_basis (a) : e.repr (e.emb (fieldBasis n a)) = Pi.single a 1 := e.repr.eq_symm_apply.1 <| by simp [repr_symm, Pi.single_apply]

@[elab_as_elim] theorem induction {P : S → Prop} (pure : ∀ r c, P (e.lift r * e.emb c)) (add : ∀ x y, P x → P y → P (x + y)) (x) : P x :=
  e.sum_repr x ▸ Finset.sum_induction _ P add (by simpa using pure 0 0) fun _ _ => pure ..

def vec : (Fin (frank n) → S) ≃+ (Fin n → R) where
  toFun x i := e.repr (x ((restrictionIndexEquiv n).symm i).1) ((restrictionIndexEquiv n).symm i).2
  invFun u i := e.repr.symm fun a => u (restrictionIndexEquiv n (i, a))
  left_inv x := by simp
  right_inv u := by simp
  map_add' x y := by ext; simp

theorem vec_apply (x i) : e.vec x i = e.repr (x ((restrictionIndexEquiv n).symm i).1) ((restrictionIndexEquiv n).symm i).2 := rfl
theorem vec_restrictionIndexEquiv (x p) : e.vec x (restrictionIndexEquiv n p) = e.repr (x p.1) p.2 := by simp [vec_apply]
theorem vec_symm_apply (u i) : e.vec.symm u i = e.repr.symm fun a => u (restrictionIndexEquiv n (i, a)) := rfl
theorem vec_smul (r x) : e.vec (e.lift r • x) = r • e.vec x := by ext; simp [vec_apply, repr_lift_mul]
theorem vec_symm_smul (r u) : e.vec.symm (r • u) = e.lift r • e.vec.symm u := e.vec.injective (by simp [vec_smul])
theorem vec_single (p) : e.vec (Pi.single p.1 (e.emb (fieldBasis n p.2))) = Pi.single (restrictionIndexEquiv n p) 1 := by
  ext i
  obtain ⟨q, rfl⟩ := (restrictionIndexEquiv n).surjective i
  by_cases h : q.1 = p.1 <;> simp [vec_restrictionIndexEquiv, Pi.single_apply, h, repr_basis, Prod.ext_iff]

theorem ext_vec {M N : Matrix (Fin n) (Fin n) R} (h : ∀ x, M *ᵥ e.vec x = N *ᵥ e.vec x) : M = N :=
  ext_iff_mulVec.2 (e.vec.surjective.forall.2 h)

theorem exists_mat : ∃ f : Matrix (Fin (frank n)) (Fin (frank n)) S →+* Matrix (Fin n) (Fin n) R, ∀ A x, f A *ᵥ e.vec x = e.vec (A *ᵥ x) := by
  have (A : Matrix (Fin (frank n)) (Fin (frank n)) S) : ∃ M : Matrix (Fin n) (Fin n) R, ∀ x, M *ᵥ e.vec x = e.vec (A *ᵥ x) :=
    ⟨LinearMap.toMatrix' ⟨⟨fun u => e.vec (A *ᵥ e.vec.symm u), by simp [mulVec_add]⟩, by simp [vec_symm_smul, mulVec_smul, vec_smul]⟩, by simp⟩
  choose f h using this
  exact ⟨.mk' ⟨⟨f, e.ext_vec (by simp [h])⟩, fun A B => e.ext_vec fun x => by simp only [← mulVec_mulVec, h]⟩
    fun A B => e.ext_vec (by simp [h, add_mulVec]), h⟩

def mat : Matrix (Fin (frank n)) (Fin (frank n)) S →+* Matrix (Fin n) (Fin n) R := e.exists_mat.choose
theorem mat_vec (A x) : e.mat A *ᵥ e.vec x = e.vec (A *ᵥ x) := e.exists_mat.choose_spec A x
theorem mat_restrictionIndexEquiv (A p q) : e.mat A (restrictionIndexEquiv n p) (restrictionIndexEquiv n q) = e.repr (A p.1 q.1 * e.emb (fieldBasis n q.2)) p.2 := by
  have := congrFun (e.mat_vec A (Pi.single q.1 (e.emb (fieldBasis n q.2)))) (restrictionIndexEquiv n p)
  rw [vec_single, vec_restrictionIndexEquiv] at this
  simpa [mul_comm] using this
theorem mat_lift (r) : e.mat (scalar _ (e.lift r)) = scalar _ r := e.ext_vec fun x => by rw [mat_vec]; simp [vec_smul]

def restrictScalarsLeftInverse (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin (frank n)) (Fin (frank n)) S :=
  of fun i j => e.repr.symm fun a => M (restrictionIndexEquiv n (i, a)) (restrictionIndexEquiv n (j, 0))
theorem restrictScalarsLeftInverse_mat (A) : e.restrictScalarsLeftInverse (e.mat A) = A := by ext; simp [restrictScalarsLeftInverse, mat_restrictionIndexEquiv]
theorem mat_injective : Function.Injective e.mat := Function.LeftInverse.injective e.restrictScalarsLeftInverse_mat

def gl : GL (Fin (frank n)) S →* GL (Fin n) R := Units.map e.mat.toMonoidHom
theorem val_gl (g) : (e.gl g).1 = e.mat g.1 := rfl
theorem gl_injective : Function.Injective e.gl := Units.map_injective e.mat_injective

theorem exists_reg : ∃ f : S →+* Matrix (Fin (fdeg n)) (Fin (fdeg n)) R, ∀ x y, f x *ᵥ e.repr y = e.repr (x * y) := by
  have (x : S) : ∃ M : Matrix (Fin (fdeg n)) (Fin (fdeg n)) R, ∀ y, M *ᵥ e.repr y = e.repr (x * y) :=
    ⟨of fun a b => e.repr (x * e.emb (fieldBasis n b)) a, fun y => by
      conv_rhs => rw [← e.sum_repr y]
      ext a; simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm x, repr_lift_mul, mul_comm (e.repr y _)]⟩
  choose f h using this
  have X {M N : Matrix (Fin (fdeg n)) (Fin (fdeg n)) R} (h : ∀ x, M *ᵥ e.repr x = N *ᵥ e.repr x) : M = N := ext_iff_mulVec.2 (e.repr.surjective.forall.2 h)
  exact ⟨.mk' ⟨⟨f, X (by simp [h])⟩, fun A B => X fun x => by simp only [← mulVec_mulVec, h, mul_assoc]⟩
    fun A B => X (by simp [h, add_mulVec, add_mul]), h⟩

def reg : S →+* Matrix (Fin (fdeg n)) (Fin (fdeg n)) R := e.exists_reg.choose
theorem reg_repr (x y) : e.reg x *ᵥ e.repr y = e.repr (x * y) := e.exists_reg.choose_spec x y
theorem reg_apply (x a b) : e.reg x a b = e.repr (x * e.emb (fieldBasis n b)) a := by simp [← reg_repr, repr_basis]
theorem det_mat (A) : (e.mat A).det = (e.reg A.det).det := by
  rw [Matrix.det_det, ← det_submatrix_equiv_self (restrictionIndexEquiv n)]
  congr 1; ext p q; simp [mat_restrictionIndexEquiv, reg_apply]

def form : S →+ R := (Pi.evalAddMonoidHom _ 0).comp e.repr.toAddMonoidHom
theorem form_apply (x) : e.form x = e.repr x 0 := rfl
theorem form_lift_mul (r x) : e.form (e.lift r * x) = r * e.form x := by simp [form_apply, repr_lift_mul]

structure Hom (e' : Restriction n R' S') (f : R →+* R') (g : S →+* S') : Prop where
  lift (r) : g (e.lift r) = e'.lift (f r)
  emb (c) : g (e.emb c) = e'.emb c

section
variable {e} {e' : Restriction n R' S'} {f : R →+* R'} {g : S →+* S'} (h : Hom e e' f g)
include h
theorem Hom.repr (x) : e'.repr (g x) = fun a => f (e.repr x a) := e'.repr.eq_symm_apply.1 <| by
  conv_lhs => rw [← e.sum_repr x]
  simp [repr_symm, h.lift, h.emb]
theorem Hom.vec (x : Fin (frank n) → S) : e'.vec (fun i => g (x i)) = fun i => f (e.vec x i) := by ext; simp [vec_apply, h.repr]
theorem Hom.form (x) : e'.form (g x) = f (e.form x) := by simp [form_apply, h.repr]
theorem Hom.mat (A : Matrix _ _ S) : e'.mat (A.map g) = (e.mat A).map f := by
  ext i j
  obtain ⟨p, rfl⟩ := (restrictionIndexEquiv n).surjective i
  obtain ⟨q, rfl⟩ := (restrictionIndexEquiv n).surjective j
  simp only [map_apply, mat_restrictionIndexEquiv, ← h.emb, ← map_mul, h.repr]
theorem Hom.gl (A) : e'.gl (GeneralLinearGroup.map g A) = GeneralLinearGroup.map f (e.gl A) := Units.ext (h.mat A.1)
end

variable [Algebra ℚ R]

theorem lift_rat (q : ℚ) : e.lift (algebraMap ℚ R q) = e.emb q :=
  RingHom.congr_fun (Subsingleton.elim (e.lift.comp (algebraMap ℚ R)) (e.emb.comp (Rat.castHom _))) q
theorem repr_emb (c) : e.repr (e.emb c) = fun a => algebraMap ℚ R ((fieldBasis n).repr c a) := e.repr.eq_symm_apply.1 <| by
  simp only [repr_symm, lift_rat, ← map_mul, ← map_sum, ← Rat.smul_def, Basis.sum_repr]
theorem vec_emb (t : Fin (frank n) → Fld n) : e.vec (fun i => e.emb (t i)) = fun i => algebraMap ℚ R (restrictionCoordinates n t i) := by
  ext; simp [vec_apply, repr_emb, restrictionCoordinates_apply]
theorem form_emb (c) : e.form (e.emb c) = algebraMap ℚ R (fieldLinearForm n c) := by rw [form_apply, repr_emb, fieldLinearForm_eq]

theorem mat_emb (c) : e.mat (scalar _ (e.emb c)) = multIn n R c := by
  ext i j
  obtain ⟨p, rfl⟩ := (restrictionIndexEquiv n).surjective i
  obtain ⟨q, rfl⟩ := (restrictionIndexEquiv n).surjective j
  rw [mat_restrictionIndexEquiv, multIn_apply, mult_restrictionIndexEquiv, scalar_apply, diagonal_apply]
  split_ifs
  · rw [← map_mul, repr_emb]
  · simp

theorem form_mul_basis (x a) : e.form (x * e.emb (fieldBasis n a)) = fieldBasisSign n a * e.repr x a := by
  induction x using e.induction with
  | pure r c => rw [mul_assoc, ← map_mul, form_lift_mul, form_emb, fieldLinearForm_mul_basis, repr_lift_mul, repr_emb]; simp [mul_left_comm]
  | add x y p q => simp [add_mul, mul_add, p, q]

theorem form_mul (x y) : e.form (x * y) = ∑ a, e.repr x a * (fieldBasisSign n a * e.repr y a) := by
  conv_lhs => rw [mul_comm, ← e.sum_repr x]
  simp only [Finset.mul_sum, map_sum, mul_left_comm y, form_lift_mul, form_mul_basis]

theorem form_dot (x y) : e.form (x ⬝ᵥ y) = e.vec x ⬝ᵥ (twistIn n R).1 *ᵥ e.vec y := by
  rw [twistIn_mulVec, dotProduct, dotProduct, sum_restrictionIndexEquiv n]
  simp [form_mul, vec_restrictionIndexEquiv]

theorem mat_transpose (A : Matrix _ _ S) : e.mat Aᵀ = (twistIn n R).1 * (e.mat A)ᵀ * (twistIn n R).1 := by
  ext i j
  obtain ⟨p, rfl⟩ := (restrictionIndexEquiv n).surjective i
  obtain ⟨q, rfl⟩ := (restrictionIndexEquiv n).surjective j
  rw [val_twistIn, mul_diagonal, diagonal_mul, transpose_apply, mat_restrictionIndexEquiv, mat_restrictionIndexEquiv, restrictionCoordinateSign_restrictionIndexEquiv, restrictionCoordinateSign_restrictionIndexEquiv, transpose_apply,
    mul_assoc, mul_comm _ (fieldBasisSign n q.2 : R), ← form_mul_basis, mul_right_comm, form_mul_basis, ← mul_assoc, fieldBasisSign_mul_self, one_mul]

theorem mat_comm (A c) : e.mat A * multIn n R c = multIn n R c * e.mat A := by
  rw [← e.mat_emb, ← map_mul, ← map_mul, (scalar_commute _ (Commute.all _) A).eq]

theorem mat_restrictScalarsLeftInverse {M} (h : ∀ c, M * multIn n R c = multIn n R c * M) : e.mat (e.restrictScalarsLeftInverse M) = M := by
  refine ext_of_mulVec_single fun j => ?_
  obtain ⟨⟨j, b⟩, rfl⟩ := (restrictionIndexEquiv n).surjective j
  have : Pi.single (restrictionIndexEquiv n (j, b)) 1 = multIn n R (fieldBasis n b) *ᵥ Pi.single (restrictionIndexEquiv n (j, 0)) 1 := by
    rw [← e.vec_single, ← e.vec_single, ← e.mat_emb, mat_vec, scalar_apply, diagonal_mulVec_single]; simp
  rw [this, mulVec_mulVec, mulVec_mulVec, h, mat_comm, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  ext i
  obtain ⟨p, rfl⟩ := (restrictionIndexEquiv n).surjective i
  simp [mat_restrictionIndexEquiv, restrictScalarsLeftInverse]

theorem gl_mem (g) : e.gl g ∈ linearIn n R := mem_linearIn.2 (e.mat_comm g.1)

def equiv : GL (Fin (frank n)) S ≃* linearIn n R where
  toFun g := ⟨e.gl g, e.gl_mem g⟩
  invFun g := ⟨e.restrictScalarsLeftInverse g.1.1, e.restrictScalarsLeftInverse g.1⁻¹.1,
    e.mat_injective (by rw [map_mul, e.mat_restrictScalarsLeftInverse (mem_linearIn.1 g.2), e.mat_restrictScalarsLeftInverse (mem_linearIn.1 (inv_mem g.2)), Units.mul_inv, map_one]),
    e.mat_injective (by rw [map_mul, e.mat_restrictScalarsLeftInverse (mem_linearIn.1 g.2), e.mat_restrictScalarsLeftInverse (mem_linearIn.1 (inv_mem g.2)), Units.inv_mul, map_one])⟩
  left_inv g := Units.ext (e.restrictScalarsLeftInverse_mat g.1)
  right_inv g := Subtype.ext (Units.ext (e.mat_restrictScalarsLeftInverse (mem_linearIn.1 g.2)))
  map_mul' g h := Subtype.ext (map_mul ..)

theorem exists_gl {g} (h : g ∈ linearIn n R) : ∃ A, e.gl A = g := ⟨_, congrArg Subtype.val (e.equiv.apply_symm_apply ⟨g, h⟩)⟩

section
omit [Algebra ℚ R]
variable [TopologicalSpace R] [TopologicalSpace S]

theorem continuous_vec (c : Continuous e.repr) : Continuous e.vec := continuous_pi fun i =>
  (continuous_apply ((restrictionIndexEquiv n).symm i).2).comp (c.comp (continuous_apply ((restrictionIndexEquiv n).symm i).1))
theorem continuous_vec_symm (c : Continuous e.repr.symm) : Continuous e.vec.symm :=
  continuous_pi fun _ => c.comp (continuous_pi fun _ => continuous_apply _)
theorem continuous_mat [ContinuousMul S] (c : Continuous e.repr) : Continuous e.mat := continuous_matrix fun i j => by
  obtain ⟨p, rfl⟩ := (restrictionIndexEquiv n).surjective i
  obtain ⟨q, rfl⟩ := (restrictionIndexEquiv n).surjective j
  simp only [mat_restrictionIndexEquiv]
  exact (continuous_apply _).comp (c.comp ((continuous_id.matrix_elem _ _).mul continuous_const))
theorem continuous_restrictScalarsLeftInverse (c : Continuous e.repr.symm) : Continuous e.restrictScalarsLeftInverse :=
  continuous_matrix fun _ _ => c.comp (continuous_pi fun _ => continuous_id.matrix_elem _ _)
end

end Restriction

variable (n : ℕ) [HasField n]

def Restriction.rat : Restriction n ℚ (Fld n) := ⟨algebraMap _ _, .id _, (fieldBasis n).equivFun.toAddEquiv, fun u => by
  simpa [Rat.smul_def] using (fieldBasis n).equivFun_symm_apply u⟩

theorem Restriction.rat_vec (x) : (Restriction.rat n).vec x = restrictionCoordinates n x := (Restriction.rat n).vec_emb x
variable {n} in
theorem Restriction.hom_rat {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] (e : Restriction n R S) : Hom (rat n) e (algebraMap ℚ R) e.emb :=
  ⟨fun q => (e.lift_rat q).symm, fun _ => rfl⟩

def resMatQ : Matrix (Fin (frank n)) (Fin (frank n)) (Fld n) →+* Matrix (Fin n) (Fin n) ℚ := (Restriction.rat n).mat
def restrictScalarsRat₂ : GL (Fin (frank n)) (Fld n) →* GL (Fin n) ℚ := (Restriction.rat n).gl
theorem val_restrictScalarsRat (γ) : (restrictScalarsRat₂ n γ).1 = resMatQ n γ.1 := rfl
theorem resMatQ_restrictionCoordinates (A x) : resMatQ n A *ᵥ restrictionCoordinates n x = restrictionCoordinates n (A *ᵥ x) := by simpa only [Restriction.rat_vec] using! (Restriction.rat n).mat_vec A x
theorem resMatQ_restrictionIndexEquiv (A p q) : resMatQ n A (restrictionIndexEquiv n p) (restrictionIndexEquiv n q) = (fieldBasis n).repr (A p.1 q.1 * fieldBasis n q.2) p.2 := (Restriction.rat n).mat_restrictionIndexEquiv ..
theorem resMatQ_scalar (c) : resMatQ n (scalar _ c) = mult n c := by simpa using! (Restriction.rat n).mat_emb c
theorem resMatQ_transpose (A : Matrix _ _ (Fld n)) : resMatQ n Aᵀ = (twistIn n ℚ).1 * (resMatQ n A)ᵀ * (twistIn n ℚ).1 := Restriction.mat_transpose ..
theorem resMatQ_comm (A c) : resMatQ n A * mult n c = mult n c * resMatQ n A := by simpa using! (Restriction.rat n).mat_comm A c
theorem restrictScalarsRat_scalar (c) : restrictScalarsRat₂ n (GeneralLinearGroup.scalar _ c) = unitsMulGL n c := Units.ext ((resMatQ_scalar n c).trans (val_unitsMulGL ..).symm)
theorem restrictScalarsRat_mem (γ) : restrictScalarsRat₂ n γ ∈ linearIn n ℚ := Restriction.gl_mem ..
theorem restrictScalarsRat_injective : Function.Injective (restrictScalarsRat₂ n) := Restriction.gl_injective _
variable {n} in
theorem exists_restrictScalarsRat_eq {g} (h : g ∈ linearIn n ℚ) : ∃ γ, restrictScalarsRat₂ n γ = g := Restriction.exists_gl _ h

end Grand
