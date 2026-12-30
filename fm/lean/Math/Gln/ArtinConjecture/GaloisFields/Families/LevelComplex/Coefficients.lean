import Gln.ArtinConjecture.GaloisFields.Families.LevelComplex.Defs
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix CategoryTheory ArtinSoluble ArtinSoluble.Z ArtinGalois.Z ArtinGalois.Fam
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.LevelComplexHeckeMatrices
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {W0 : BasicWeightData D} {n j cc : ℕ}

def baseChangedMatrixAction (h : TwAt D c W0 n (aFree D c n j) cc) (u : LevelSubgroup D n cc) : LatticeCoefficientModule D c W0 n (aFree D c n j) →ₗ[LevelQuotientRing D c n j] LatticeCoefficientModule D c W0 n (aFree D c n j) :=
  LinearMap.baseChange (LevelQuotientRing D c n j) (((WeylModulePadicRepresentation (WFb W0) (pPart D u.1)).restrictScalars c.O).restrict (h.1 u))

theorem pPart_mul (a b : ArtinGalois.Fam.FiniteAdelicGL₁₁ D) : pPart D (a * b) = pPart D a * pPart D b := by
  funext w; simp [pPart, map_mul]

theorem pPart_one : pPart D (1 : ArtinGalois.Fam.FiniteAdelicGL₁₁ D) = 1 := by
  funext w; simp [pPart]

theorem coefficientModuleRep_eq (h : TwAt D c W0 n (aFree D c n j) cc) (u : LevelSubgroup D n cc) :
    coefficientModuleRep D c W0 n (aFree D c n j) cc u = ((inverseNebentypus D c n (aFree D c n j) u.1 : (LevelQuotientRing D c n j)ˣ) : LevelQuotientRing D c n j) • baseChangedMatrixAction h u := by
  unfold coefficientModuleRep twRep
  rw [dif_pos ⟨h.2.1, h.2.2⟩]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  unfold twAct
  rw [dif_pos (h.1 u)]
  rfl

theorem bOp_mul (h : TwAt D c W0 n (aFree D c n j) cc) (u v : LevelSubgroup D n cc) : baseChangedMatrixAction h (u * v) = baseChangedMatrixAction h u ∘ₗ baseChangedMatrixAction h v := by
  unfold baseChangedMatrixAction
  rw [← LinearMap.baseChange_comp]
  congr 1
  ext x
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.restrict_apply, LinearMap.restrictScalars_apply,
    Subgroup.coe_mul, pPart_mul, map_mul, Module.End.mul_apply]
  rfl

theorem bOp_one (h : TwAt D c W0 n (aFree D c n j) cc) : baseChangedMatrixAction h 1 = LinearMap.id := by
  unfold baseChangedMatrixAction
  rw [← LinearMap.baseChange_id]
  congr 1
  ext x
  simp only [LinearMap.restrict_apply, LinearMap.restrictScalars_apply,
    OneMemClass.coe_one, pPart_one, map_one, Module.End.one_apply, LinearMap.id_coe, id_eq]

theorem twAct_eq (h : TwAt D c W0 n (aFree D c n j) cc) (u : LevelSubgroup D n cc) :
    twAct (DescendedBasicLattice c W0) (LevelQuotientRing D c n j) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n (aFree D c n j) u.1) u =
      ((inverseNebentypus D c n (aFree D c n j) u.1 : (LevelQuotientRing D c n j)ˣ) : LevelQuotientRing D c n j) • baseChangedMatrixAction h u := by
  unfold twAct
  rw [dif_pos (h.1 u)]
  rfl

def bT {B : Base J.p} (Λ : ArtinGalois.ZZ.WeightsAndLatticeBasis B c W0) : Module.Basis (Fin Λ.nd) (LevelQuotientRing D c n j) (LatticeCoefficientModule D c W0 n (aFree D c n j)) :=
  Algebra.TensorProduct.basis (LevelQuotientRing D c n j) Λ.b

theorem scalar_eq {B : Base J.p} (Λ : ArtinGalois.ZZ.WeightsAndLatticeBasis B c W0) (i : Fin Λ.nd) (r s : LevelQuotientRing D c n j)
    (hr : r • (bT (n := n) (j := j) Λ i) = s • (bT (n := n) (j := j) Λ i)) : r = s := by
  have := congrArg (fun y => (bT (n := n) (j := j) Λ).repr y i) hr
  simpa using this

theorem inverseNebentypus_one_of (h : TwAt D c W0 n (aFree D c n j) cc) {B : Base J.p} (Λ : ArtinGalois.ZZ.WeightsAndLatticeBasis B c W0) (i : Fin Λ.nd) :
    inverseNebentypus D c n (aFree D c n j) ((1 : LevelSubgroup D n cc) : ArtinGalois.Fam.FiniteAdelicGL₁₁ D) = 1 := by
  have key := congrArg (fun F : Module.End (LevelQuotientRing D c n j) (LatticeCoefficientModule D c W0 n (aFree D c n j)) => F (bT (n := n) (j := j) Λ i)) h.2.1
  simp only [twAct_eq h, bOp_one, LinearMap.smul_apply, LinearMap.id_coe, id_eq, Module.End.one_apply] at key
  apply Units.ext
  rw [Units.val_one]
  apply scalar_eq Λ i
  rw [key, one_smul]

theorem inverseNebentypus_mul_of (h : TwAt D c W0 n (aFree D c n j) cc) {B : Base J.p} (Λ : ArtinGalois.ZZ.WeightsAndLatticeBasis B c W0) (i : Fin Λ.nd)
    (u v : LevelSubgroup D n cc) :
    inverseNebentypus D c n (aFree D c n j) ((u * v : LevelSubgroup D n cc) : ArtinGalois.Fam.FiniteAdelicGL₁₁ D) =
      inverseNebentypus D c n (aFree D c n j) u.1 * inverseNebentypus D c n (aFree D c n j) v.1 := by
  set y := baseChangedMatrixAction h (u * v)⁻¹ (bT (n := n) (j := j) Λ i)
  have key := congrArg (fun F : Module.End (LevelQuotientRing D c n j) (LatticeCoefficientModule D c W0 n (aFree D c n j)) => F y) (h.2.2 u v)
  have hy1 : baseChangedMatrixAction h (u * v) y = bT (n := n) (j := j) Λ i := by
    simp only [y, ← LinearMap.comp_apply, ← bOp_mul, mul_inv_cancel, bOp_one, LinearMap.id_coe, id_eq]
  have hy2 : baseChangedMatrixAction h u (baseChangedMatrixAction h v y) = bT (n := n) (j := j) Λ i := by
    rw [← LinearMap.comp_apply, ← bOp_mul, hy1]
  simp only [twAct_eq h, Module.End.mul_apply, LinearMap.smul_apply, map_smul, hy1, hy2, smul_smul] at key
  apply Units.ext
  rw [Units.val_mul]
  apply scalar_eq Λ i
  rw [key, mul_comm]

theorem coe_inj_C : Function.Injective (fun a : PadicAlgCl J.p => (a : ℂ_[J.p])) :=
  UniformSpace.Completion.coe_injective _

theorem restrict_basis (h : TwAt D c W0 n (aFree D c n j) cc) {B : Base J.p} (Λ : ArtinGalois.ZZ.WeightsAndLatticeBasis B c W0) (u : LevelSubgroup D n cc)
    (V₀ : Matrix (Fin Λ.nd) (Fin Λ.nd) (ArtinGalois.ZZ.CoefficientSubring c)) (hV : V₀.map (ArtinGalois.ZZ.CoefficientSubring c).subtype = Λ.V u.1) (i : Fin Λ.nd) :
    ((WeylModulePadicRepresentation (WFb W0) (pPart D u.1)).restrictScalars c.O).restrict (h.1 u) (Λ.b i) =
      ∑ k, (ocE c).symm (V₀ k i) • Λ.b k := by
  apply Subtype.ext
  show WeylModulePadicRepresentation (WFb W0) (pPart D u.1) (Λ.b i : AmbientWeightTensorSpace (WFb W0)) = ((∑ k, (ocE c).symm (V₀ k i) • Λ.b k : DescendedBasicLattice c W0) : AmbientWeightTensorSpace (WFb W0))
  rw [Submodule.coe_sum, Λ.act u.1 i]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Submodule.coe_smul_of_tower]
  congr 1
  apply coe_inj_C
  have hspec : ∃ a : PadicAlgCl J.p, (a : ℂ_[J.p]) = Λ.V u.1 k i :=
    ⟨((ocE c).symm (V₀ k i) : PadicAlgCl J.p), by
      rw [← hV, Matrix.map_apply]
      conv_rhs => rw [← (ocE c).apply_symm_apply (V₀ k i)]
      rfl⟩
  show ((Classical.epsilon fun a : PadicAlgCl J.p => (a : ℂ_[J.p]) = Λ.V u.1 k i : PadicAlgCl J.p) : ℂ_[J.p]) = _
  rw [Classical.epsilon_spec hspec, ← hV, Matrix.map_apply]
  conv_lhs => rw [← (ocE c).apply_symm_apply (V₀ k i)]
  rfl

theorem bOp_basis (h : TwAt D c W0 n (aFree D c n j) cc) {B : Base J.p} (Λ : ArtinGalois.ZZ.WeightsAndLatticeBasis B c W0) (u : LevelSubgroup D n cc)
    (V₀ : Matrix (Fin Λ.nd) (Fin Λ.nd) (ArtinGalois.ZZ.CoefficientSubring c)) (hV : V₀.map (ArtinGalois.ZZ.CoefficientSubring c).subtype = Λ.V u.1) (i : Fin Λ.nd) :
    baseChangedMatrixAction h u (bT (n := n) (j := j) Λ i) =
      ∑ k, algebraMap c.O (LevelQuotientRing D c n j) ((ocE c).symm (V₀ k i)) • bT (n := n) (j := j) Λ k := by
  simp only [bT, Algebra.TensorProduct.basis_apply, baseChangedMatrixAction, LinearMap.baseChange_tmul, restrict_basis h Λ u V₀ hV i,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul, algebraMap_smul]

theorem coefficientBasisTrivialization_holds : CoefficientBasisTrivialization := by
  intro J B D c W0 Λ n j cc hFits h
  let Φ := (bT (n := n) (j := j) Λ).equivFun
  let ρ : Representation (LevelQuotientRing D c n j) (LevelSubgroup D n cc) (Fin Λ.nd → LevelQuotientRing D c n j) :=
    { toFun := fun u => Φ.toLinearMap ∘ₗ coefficientModuleRep D c W0 n (aFree D c n j) cc u ∘ₗ Φ.symm.toLinearMap
      map_one' := LinearMap.ext fun x => by simp
      map_mul' := fun u v => LinearMap.ext fun x => by simp [map_mul, Module.End.mul_apply] }
  have hΦ : ∀ u x, Φ (coefficientModuleRep D c W0 n (aFree D c n j) cc u x) = ρ u (Φ x) := fun u x => by simp [ρ]
  have htriv : ∀ u : LevelSubgroup D n cc, inverseNebentypus D c n (aFree D c n j) u.1 = 1 → pPart D u.1 = 1 →
      coefficientModuleRep D c W0 n (aFree D c n j) cc u = 1 := by
    intro u hn hp
    rw [coefficientModuleRep_eq h, hn, Units.val_one, one_smul]
    have : ((WeylModulePadicRepresentation (WFb W0) (pPart D u.1)).restrictScalars c.O).restrict (h.1 u) = LinearMap.id := by
      ext x; simp [hp]
    unfold baseChangedMatrixAction
    rw [this, LinearMap.baseChange_id]
    rfl
  by_cases hnd : Λ.nd = 0
  · have : IsEmpty (Fin Λ.nd) := by rw [hnd]; infer_instance
    exact ⟨1, ρ, Φ, fun _ _ => rfl, htriv, hΦ, fun u V₀ _ x => funext fun k => (IsEmpty.false k).elim⟩
  · let i0 : Fin Λ.nd := ⟨0, by omega⟩
    let κ : LevelSubgroup D n cc →* (LevelQuotientRing D c n j)ˣ :=
      { toFun := fun u => inverseNebentypus D c n (aFree D c n j) u.1
        map_one' := inverseNebentypus_one_of h Λ i0
        map_mul' := inverseNebentypus_mul_of h Λ i0 }
    refine ⟨κ, ρ, Φ, fun _ hu => hu, htriv, hΦ, ?_⟩
    intro u V₀ hV x
    show Φ (coefficientModuleRep D c W0 n (aFree D c n j) cc u (Φ.symm x)) = _
    rw [coefficientModuleRep_eq h, LinearMap.smul_apply, map_smul]
    congr 1
    rw [Module.Basis.equivFun_symm_apply]
    simp only [map_sum, map_smul, bOp_basis h Λ u V₀ hV, Module.Basis.equivFun_self]
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 1
    simp only [Φ, Module.Basis.equivFun_self, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rfl

end ArtinGaloisProofs.LevelComplexHeckeMatrices
