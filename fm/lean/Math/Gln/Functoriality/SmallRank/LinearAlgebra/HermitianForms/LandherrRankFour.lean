import Gln.Functoriality.SmallRank.LinearAlgebra.HermitianForms.LandherrRankFourStatement
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.StrongApproximation
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace MiddleDegreeVanishing.LandherrRankFour
theorem hyperbolicForm_mul_self (A : Type) [CommRing A] : UnitaryLift.EvenFormMatrix 2 A * UnitaryLift.EvenFormMatrix 2 A = 1 := by
  simp [UnitaryLift.EvenFormMatrix, fromBlocks_multiply]
theorem hyperbolicForm_conjTranspose (A : Type) [CommRing A] [StarRing A] : (UnitaryLift.EvenFormMatrix 2 A)ᴴ = UnitaryLift.EvenFormMatrix 2 A := by
  simp [UnitaryLift.EvenFormMatrix, fromBlocks_conjTranspose]
theorem hyperbolicForm_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : (UnitaryLift.EvenFormMatrix 2 A).map f = UnitaryLift.EvenFormMatrix 2 B := by
  simp [UnitaryLift.EvenFormMatrix, fromBlocks_map]
theorem hyperbolicForm_mul_hyperbolicForm_mul {A : Type} [CommRing A] (X : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) A) :
    UnitaryLift.EvenFormMatrix 2 A * (UnitaryLift.EvenFormMatrix 2 A * X) = X := by
  rw [← Matrix.mul_assoc, hyperbolicForm_mul_self, Matrix.one_mul]
variable (F : Type) [Field F] [NumberField F] [IsCMField F]
def MatrixAlgebraWithInvolution : Type := Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F
instance : Ring (MatrixAlgebraWithInvolution F) := inferInstanceAs (Ring (Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F))
instance : Algebra F (MatrixAlgebraWithInvolution F) := inferInstanceAs (Algebra F (Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F))
instance : FiniteDimensional F (MatrixAlgebraWithInvolution F) := inferInstanceAs (FiniteDimensional F (Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F))
def unitaryInvolution (b : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F := UnitaryLift.EvenFormMatrix 2 F * bᴴ * UnitaryLift.EvenFormMatrix 2 F
variable {F} in
theorem unitaryInvolution_involutive₂ (b : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) : unitaryInvolution F (unitaryInvolution F b) = b := by
  simp only [unitaryInvolution, conjTranspose_mul, hyperbolicForm_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc,
    hyperbolicForm_mul_hyperbolicForm_mul, hyperbolicForm_mul_self, Matrix.mul_one]
variable {F} in
theorem unitaryInvolution_mul₂ (a b : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) : unitaryInvolution F (a * b) = unitaryInvolution F b * unitaryInvolution F a := by
  simp only [unitaryInvolution, conjTranspose_mul, Matrix.mul_assoc, hyperbolicForm_mul_hyperbolicForm_mul]
variable {F} in
theorem unitaryInvolution_smul (a : F) (b : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) : unitaryInvolution F (a • b) = star a • unitaryInvolution F b := by
  simp only [unitaryInvolution, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
instance : StarRing (MatrixAlgebraWithInvolution F) where
  star b := unitaryInvolution F b
  star_involutive b := unitaryInvolution_involutive₂ (F := F) b
  star_mul a b := unitaryInvolution_mul₂ (F := F) a b
  star_add a b := by
    change unitaryInvolution F (a + b : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) = unitaryInvolution F a + unitaryInvolution F b
    exact (congrArg (· * UnitaryLift.EvenFormMatrix 2 F) ((congrArg (UnitaryLift.EvenFormMatrix 2 F * ·) (conjTranspose_add (M := (a : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F)) b)).trans
      (Matrix.mul_add _ _ _))).trans (Matrix.add_mul _ _ _)
instance : StarModule F (MatrixAlgebraWithInvolution F) where
  star_smul a b := by
    exact unitaryInvolution_smul (F := F) a b
theorem star_def (b : MatrixAlgebraWithInvolution F) : (star b : MatrixAlgebraWithInvolution F) = unitaryInvolution F b := rfl
def DiagonalisingMatrix : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ := fromBlocks 1 ((2 : ℂ)⁻¹ • 1) 1 (-((2 : ℂ)⁻¹ • 1))
def DiagonalisingMatrixInv : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ := fromBlocks ((2 : ℂ)⁻¹ • 1) ((2 : ℂ)⁻¹ • 1) 1 (-1)
theorem signatureMatrix_eq_fromBlocks₂ : SignatureMatrixTwoTwo = fromBlocks 1 0 0 (-1) := by
  ext (i | i) (j | j) <;> simp [SignatureMatrixTwoTwo, signatureSigns₂, diagonal_apply, one_apply] <;> split_ifs <;> simp
theorem diagonalisingMatrix_mul_inv : DiagonalisingMatrix * DiagonalisingMatrixInv = 1 := by
  rw [DiagonalisingMatrix, DiagonalisingMatrixInv, fromBlocks_multiply, ← fromBlocks_one]; congr 1 <;> ext i j <;> simp [one_apply] <;> split_ifs <;> norm_num
theorem diagonalisingMatrixInv_mul : DiagonalisingMatrixInv * DiagonalisingMatrix = 1 := by
  rw [DiagonalisingMatrix, DiagonalisingMatrixInv, fromBlocks_multiply, ← fromBlocks_one]; congr 1 <;> ext i j <;> simp [one_apply] <;> split_ifs <;> norm_num
theorem diagonalisingMatrix_mul_hyperbolicForm : DiagonalisingMatrix * UnitaryLift.EvenFormMatrix 2 ℂ = SignatureMatrixTwoTwo * DiagonalisingMatrixInvᴴ := by
  rw [DiagonalisingMatrix, DiagonalisingMatrixInv, UnitaryLift.EvenFormMatrix, signatureMatrix_eq_fromBlocks₂, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  congr 1 <;> ext i j <;> simp [one_apply]
theorem hyperbolicForm_mul_diagonalisingMatrixInv : UnitaryLift.EvenFormMatrix 2 ℂ * DiagonalisingMatrixInv = DiagonalisingMatrixᴴ * SignatureMatrixTwoTwo := by
  rw [DiagonalisingMatrix, DiagonalisingMatrixInv, UnitaryLift.EvenFormMatrix, signatureMatrix_eq_fromBlocks₂, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  congr 1 <;> ext i j <;> simp [one_apply]
variable {F}
theorem emb_star (φ : F →+* ℂ) (x : F) : φ (star x) = star (φ x) :=
  IsCMField.complexEmbedding_complexConj F φ x
theorem mapMatrix_unitaryInvolution (φ : F →+* ℂ) (b : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) :
    φ.mapMatrix (unitaryInvolution F b) = UnitaryLift.EvenFormMatrix 2 ℂ * (φ.mapMatrix b)ᴴ * UnitaryLift.EvenFormMatrix 2 ℂ := by
  simp only [unitaryInvolution, map_mul, RingHom.mapMatrix_apply, hyperbolicForm_map, conjTranspose_map _ (emb_star φ)]
theorem psi_mul (φ : F →+* ℂ) (a b : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) :
    DiagonalisingMatrix * φ.mapMatrix (a * b) * DiagonalisingMatrixInv = (DiagonalisingMatrix * φ.mapMatrix a * DiagonalisingMatrixInv) * (DiagonalisingMatrix * φ.mapMatrix b * DiagonalisingMatrixInv) := by
  rw [map_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc DiagonalisingMatrixInv DiagonalisingMatrix, diagonalisingMatrixInv_mul, Matrix.one_mul]
theorem psi_add (φ : F →+* ℂ) (a b : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) :
    DiagonalisingMatrix * φ.mapMatrix (a + b) * DiagonalisingMatrixInv = DiagonalisingMatrix * φ.mapMatrix a * DiagonalisingMatrixInv + DiagonalisingMatrix * φ.mapMatrix b * DiagonalisingMatrixInv := by
  rw [map_add, Matrix.mul_add, Matrix.add_mul]
theorem psi_scal (φ : F →+* ℂ) (a : F) : reindexAlgEquiv ℂ ℂ ArithmeticGroupCohomology.ix4
    (DiagonalisingMatrix * φ.mapMatrix (algebraMap F (Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) a) * DiagonalisingMatrixInv) = scalar (Fin 4) (φ a) := by
  rw [algebraMap_eq_diagonal, RingHom.mapMatrix_apply, diagonal_map (map_zero φ)]
  simp only [Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, diagonalisingMatrix_mul_inv, map_smul, map_one,
    scalar_apply, smul_one_eq_diagonal]
def conjugatedComplexEmbedding (φ : F →+* ℂ) : MatrixAlgebraWithInvolution F →+* Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ where
  toFun b := DiagonalisingMatrix * φ.mapMatrix (b : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) * DiagonalisingMatrixInv
  map_one' := by
    change DiagonalisingMatrix * φ.mapMatrix (1 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) * DiagonalisingMatrixInv = 1
    rw [map_one, Matrix.mul_one, diagonalisingMatrix_mul_inv]
  map_mul' a b := by
    exact psi_mul φ a b
  map_zero' := by
    change DiagonalisingMatrix * φ.mapMatrix (0 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) * DiagonalisingMatrixInv = 0
    rw [map_zero, Matrix.mul_zero, Matrix.zero_mul]
  map_add' a b := by
    exact psi_add φ a b
def signsTwoTwo (a : Fin 4) : ℤˣ := if (a : ℕ) < 2 then 1 else -1
theorem sigDiag : diagonal (fun a : Fin 4 => (((signsTwoTwo a : ℤˣ) : ℤ) : ℂ)) = reindexAlgEquiv ℂ ℂ ArithmeticGroupCohomology.ix4 SignatureMatrixTwoTwo := by
  rw [coe_reindexAlgEquiv, reindex_apply, SignatureMatrixTwoTwo, submatrix_diagonal_equiv]
  congr 1; funext a; fin_cases a <;> simp [signsTwoTwo, signatureSigns₂, ArithmeticGroupCohomology.ix4]
theorem conjTranspose_reindexAlgEquiv (M : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) :
    (reindexAlgEquiv ℂ ℂ ArithmeticGroupCohomology.ix4 M)ᴴ = reindexAlgEquiv ℂ ℂ ArithmeticGroupCohomology.ix4 Mᴴ := by
  simp only [coe_reindexAlgEquiv, conjTranspose_reindex]
theorem psi_adj (φ : F →+* ℂ) (b : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) :
    reindexAlgEquiv ℂ ℂ ArithmeticGroupCohomology.ix4 (DiagonalisingMatrix * φ.mapMatrix (unitaryInvolution F b) * DiagonalisingMatrixInv) = diagonal (fun a : Fin 4 => (((signsTwoTwo a : ℤˣ) : ℤ) : ℂ)) *
      (reindexAlgEquiv ℂ ℂ ArithmeticGroupCohomology.ix4 (DiagonalisingMatrix * φ.mapMatrix b * DiagonalisingMatrixInv))ᴴ * diagonal (fun a : Fin 4 => (((signsTwoTwo a : ℤˣ) : ℤ) : ℂ)) := by
  rw [sigDiag, mapMatrix_unitaryInvolution, conjTranspose_reindexAlgEquiv, ← map_mul, ← map_mul]
  congr 1
  rw [conjTranspose_mul, conjTranspose_mul]
  calc _ = DiagonalisingMatrix * UnitaryLift.EvenFormMatrix 2 ℂ * (φ.mapMatrix b)ᴴ * (UnitaryLift.EvenFormMatrix 2 ℂ * DiagonalisingMatrixInv) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [diagonalisingMatrix_mul_hyperbolicForm, hyperbolicForm_mul_diagonalisingMatrixInv]; simp only [Matrix.mul_assoc]
variable (F) in
open Classical in
def archimedeanDataRankFour : UnitaryBaseChange.Arc (E := F) (MatrixAlgebraWithInvolution F) 4 where
  I := InfinitePlace F
  φ i := i.embedding
  bij := ⟨fun a b h => by simpa only [InfinitePlace.mk_embedding] using h, fun w => ⟨w, w.mk_embedding⟩⟩
  ψ i := (reindexAlgEquiv ℂ ℂ ArithmeticGroupCohomology.ix4).toRingHom.comp (conjugatedComplexEmbedding i.embedding)
  scal i a := psi_scal i.embedding a
  sg _ := signsTwoTwo
  adj i b := psi_adj i.embedding b
  central := inferInstanceAs (Algebra.IsCentral F (Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F))
  simple := inferInstanceAs (IsSimpleRing (Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F))
  dim := by
    change Module.finrank F (Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) = 4 ^ 2
    rw [Module.finrank_matrix, Module.finrank_self]; rfl
end LandherrRankFour
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.LandherrRankFour
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem exists_archimedean_congruence (β : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) (i : (archimedeanDataRankFour F).I) (z : GL (UnitaryLift.EvenUnitaryIndex 2) ℂ)
    (hz : β.map i.embedding = z.valᴴ * SignatureMatrixTwoTwo * z.val) : ∃ y : GL (Fin 4) ℂ,
      (archimedeanDataRankFour F).S i * (archimedeanDataRankFour F).ψ i (UnitaryLift.EvenFormMatrix 2 F * β : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) = y.valᴴ * (archimedeanDataRankFour F).S i * y.val := by
  let Qu : GL (UnitaryLift.EvenUnitaryIndex 2) ℂ := ⟨DiagonalisingMatrixInv, DiagonalisingMatrix, diagonalisingMatrixInv_mul, diagonalisingMatrix_mul_inv⟩
  refine ⟨Units.map (reindexAlgEquiv ℂ ℂ ArithmeticGroupCohomology.ix4).toMonoidHom (z * Qu), ?_⟩
  change diagonal (fun a : Fin 4 => (((signsTwoTwo a : ℤˣ) : ℤ) : ℂ)) *
      reindexAlgEquiv ℂ ℂ ArithmeticGroupCohomology.ix4 (DiagonalisingMatrix * i.embedding.mapMatrix (UnitaryLift.EvenFormMatrix 2 F * β) * DiagonalisingMatrixInv) =
    (reindexAlgEquiv ℂ ℂ ArithmeticGroupCohomology.ix4 (z.val * DiagonalisingMatrixInv))ᴴ * diagonal (fun a : Fin 4 => (((signsTwoTwo a : ℤˣ) : ℤ) : ℂ)) *
      reindexAlgEquiv ℂ ℂ ArithmeticGroupCohomology.ix4 (z.val * DiagonalisingMatrixInv)
  rw [sigDiag, conjTranspose_reindexAlgEquiv, ← map_mul, ← map_mul, ← map_mul]
  congr 1
  rw [map_mul, RingHom.mapMatrix_apply, hyperbolicForm_map, RingHom.mapMatrix_apply, hz, conjTranspose_mul]
  calc _ = SignatureMatrixTwoTwo * (DiagonalisingMatrix * UnitaryLift.EvenFormMatrix 2 ℂ) * (z.valᴴ * SignatureMatrixTwoTwo * z.val) * DiagonalisingMatrixInv := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [diagonalisingMatrix_mul_hyperbolicForm, ← Matrix.mul_assoc SignatureMatrixTwoTwo SignatureMatrixTwoTwo, signatureMatrix_mul_self₂, Matrix.one_mul]; simp only [Matrix.mul_assoc]
variable (F) in
abbrev adelicMatrixEquivTensor : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ≃ₐ[F] UnitaryBaseChange.FiniteAdelicAlgebra F (MatrixAlgebraWithInvolution F) := matrixEquivTensor (UnitaryLift.EvenUnitaryIndex 2) F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
theorem tmul_case (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) :
    (matrixEquivTensor (UnitaryLift.EvenUnitaryIndex 2) F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).symm (star a ⊗ₜ[F] unitaryInvolution F b) =
      UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * ((matrixEquivTensor (UnitaryLift.EvenUnitaryIndex 2) F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).symm (a ⊗ₜ[F] b))ᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
  rw [matrixEquivTensor_apply_symm, matrixEquivTensor_apply_symm, conjTranspose_smul, Matrix.mul_smul,
    Matrix.smul_mul, unitaryInvolution, Matrix.map_mul, Matrix.map_mul, hyperbolicForm_map, conjTranspose_map _ (ArithmeticGroupCohomology.alg_star F)]
theorem adelicMatrixEquivTensor_symm_star (t : UnitaryBaseChange.FiniteAdelicAlgebra F (MatrixAlgebraWithInvolution F)) :
    (adelicMatrixEquivTensor F).symm (star t) = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * ((adelicMatrixEquivTensor F).symm t)ᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact tmul_case a b
  | add x y hx hy => rw [star_add, map_add, map_add, hx, hy, conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
theorem hyperbolicForm_inl_inr (A : Type) [CommRing A] : UnitaryLift.EvenFormMatrix 2 A (Sum.inl 0) (Sum.inr 0) = 1 := by simp [UnitaryLift.EvenFormMatrix]
theorem exists_adelic_norm_of_similitude (β : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) (hβ : βᴴ = β) (hu : IsUnit β) (x : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (ν : AutomorphicRepresentationsGL.FiniteAdeles₄ F) (hx : x.valᴴ * β.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * x.val = ν • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (h : (MatrixAlgebraWithInvolution F)ˣ) (hh : ((h : MatrixAlgebraWithInvolution F) : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) = UnitaryLift.EvenFormMatrix 2 F * β) :
    ∃ X : UnitaryBaseChange.FiniteAdelicUnits₃ F (MatrixAlgebraWithInvolution F), UnitaryBaseChange.rat h = star X * X := by
  set βA := β.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) with hβA
  have hβA' : βAᴴ = βA := by rw [hβA, ← conjTranspose_map _ (ArithmeticGroupCohomology.alg_star F), hβ]
  have hν : star ν = ν := by
    have e := congrArg conjTranspose hx
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hβA', ← Matrix.mul_assoc, hx,
      conjTranspose_smul, hyperbolicForm_conjTranspose] at e
    have e' := congrFun (congrFun e (Sum.inl 0)) (Sum.inr 0)
    simp only [Matrix.smul_apply, hyperbolicForm_inl_inr, smul_eq_mul, mul_one] at e'
    exact e'.symm
  have hU : IsUnit (ν • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
    rw [← hx]
    exact ((x.isUnit.star).mul (hu.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).mapMatrix)).mul x.isUnit
  obtain ⟨u, hu'⟩ := hU
  have hν1 : IsUnit ν := by
    have e : ν • (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u⁻¹.val) = 1 := by rw [← Matrix.smul_mul, ← hu', u.mul_inv]
    have e' := congrFun (congrFun e (Sum.inl 0)) (Sum.inl 0)
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul] at e'
    exact isUnit_iff_exists_inv.2 ⟨_, e'⟩
  set c : AutomorphicRepresentationsGL.FiniteAdeles₄ F := ↑(hν1.unit⁻¹)
  have h1 : ν * c = 1 := hν1.mul_val_inv
  have h2 : c * ν = 1 := hν1.val_inv_mul
  have h3 : ν * star c = 1 := by rw [← hν, ← star_mul, h2, star_one]
  let Du : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := ⟨fromBlocks 1 0 0 (diagonal fun _ => c), fromBlocks 1 0 0 (diagonal fun _ => ν),
    by simp [fromBlocks_multiply, h2], by simp [fromBlocks_multiply, h1]⟩
  have hD : Du.valᴴ * (ν • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * Du.val = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    simp [Du, UnitaryLift.EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_smul]
    refine ⟨?_, ?_⟩ <;> ext i j <;> simp [diagonal_apply, one_apply, h1, h3]
  set W := x * Du
  have hW : W.valᴴ * βA * W.val = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    rw [Units.val_mul, conjTranspose_mul, ← hD, ← hx]; simp only [Matrix.mul_assoc]
  have hY : βA = (W⁻¹).valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (W⁻¹).val := by
    calc βA = (W.val * (W⁻¹).val)ᴴ * βA * (W.val * (W⁻¹).val) := by
          rw [W.mul_inv, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      _ = (W⁻¹).valᴴ * (W.valᴴ * βA * W.val) * (W⁻¹).val := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW]
  refine ⟨Units.map (adelicMatrixEquivTensor F).toRingEquiv.toMonoidHom W⁻¹, Units.ext ((adelicMatrixEquivTensor F).symm.injective ?_)⟩
  change (matrixEquivTensor (UnitaryLift.EvenUnitaryIndex 2) F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).symm ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ⊗ₜ[F] ((h : MatrixAlgebraWithInvolution F) : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F)) =
    (adelicMatrixEquivTensor F).symm (star (adelicMatrixEquivTensor F (W⁻¹).val) * adelicMatrixEquivTensor F (W⁻¹).val)
  rw [map_mul, adelicMatrixEquivTensor_symm_star, AlgEquiv.symm_apply_apply, hh, matrixEquivTensor_apply_symm, one_smul, Matrix.map_mul,
    hyperbolicForm_map, ← hβA, hY]
  simp only [Matrix.mul_assoc]
def hermitianUnit (β : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) (hu : IsUnit β) : (MatrixAlgebraWithInvolution F)ˣ where
  val := (UnitaryLift.EvenFormMatrix 2 F * β : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F)
  inv := (hu.unit⁻¹.val * UnitaryLift.EvenFormMatrix 2 F : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F)
  val_inv := show UnitaryLift.EvenFormMatrix 2 F * β * (hu.unit⁻¹.val * UnitaryLift.EvenFormMatrix 2 F) = 1 by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, hu.mul_val_inv, Matrix.one_mul, hyperbolicForm_mul_self]
  inv_val := show hu.unit⁻¹.val * UnitaryLift.EvenFormMatrix 2 F * (UnitaryLift.EvenFormMatrix 2 F * β) = 1 by
    rw [Matrix.mul_assoc, hyperbolicForm_mul_hyperbolicForm_mul, hu.val_inv_mul]
end MiddleDegreeVanishing.LandherrRankFour
open MiddleDegreeVanishing.LandherrRankFour in
theorem MiddleDegreeVanishing.landherr_rank_four_unramified (F : Type) [Field F] [NumberField F] [IsCMField F] (hU : UnitaryLift.Unr F)
    (β : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) (hβ : βᴴ = β)
    (harc : ∀ φ : F →+* ℂ, ∃ P N : Submodule ℂ (UnitaryLift.EvenUnitaryIndex 2 → ℂ), Module.finrank ℂ P = 2 ∧ Module.finrank ℂ N = 2 ∧
      (∀ v ∈ P, v ≠ 0 → 0 < (star v ⬝ᵥ (β.map φ *ᵥ v)).re) ∧ (∀ v ∈ N, v ≠ 0 → (star v ⬝ᵥ (β.map φ *ᵥ v)).re < 0))
    (hloc : ∃ (x : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (ν : AutomorphicRepresentationsGL.FiniteAdeles₄ F),
      x.valᴴ * β.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * x.val = ν • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :
    ∃ γ : GL (UnitaryLift.EvenUnitaryIndex 2) F, γ.valᴴ * β * γ.val = UnitaryLift.EvenFormMatrix 2 F := by
  have hz : ∀ φ : F →+* ℂ, ∃ z : GL (UnitaryLift.EvenUnitaryIndex 2) ℂ, β.map φ = z.valᴴ * SignatureMatrixTwoTwo * z.val := fun φ => by
    obtain ⟨P, N, hp, hn, hP, hN⟩ := harc φ
    exact exists_congruent_of_signature_sylvester (by rw [IsHermitian, ← conjTranspose_map _ (emb_star φ), hβ]) P N hp hn hP hN
  have hu : IsUnit β := by
    obtain ⟨z, hz0⟩ := hz (Classical.arbitrary (InfinitePlace F)).embedding
    have h1 : IsUnit (β.map (Classical.arbitrary (InfinitePlace F)).embedding) := by
      rw [hz0]; exact ((z.isUnit.star).mul (isUnit_iff_exists_inv.2 ⟨SignatureMatrixTwoTwo, signatureMatrix_mul_self₂⟩)).mul z.isUnit
    rw [isUnit_iff_isUnit_det] at h1 ⊢
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h1
    exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, map_zero] at h1; exact not_isUnit_zero h1
  obtain ⟨x, ν, hx⟩ := hloc
  set h := hermitianUnit β hu
  have hs : star h = h := Units.ext (by
    change unitaryInvolution F (UnitaryLift.EvenFormMatrix 2 F * β) = UnitaryLift.EvenFormMatrix 2 F * β
    rw [unitaryInvolution, conjTranspose_mul, hβ, hyperbolicForm_conjTranspose]; simp only [Matrix.mul_assoc, hyperbolicForm_mul_self, Matrix.mul_one])
  obtain ⟨b, hb⟩ := UnitaryBaseChange.landM F (MatrixAlgebraWithInvolution F) 4 (archimedeanDataRankFour F) (by norm_num) hU ⟨reindexAlgEquiv F F ArithmeticGroupCohomology.ix4⟩ h hs
    (exists_adelic_norm_of_similitude β hβ hu x ν hx h rfl) fun i => by
      obtain ⟨z, hz0⟩ := hz i.embedding
      exact exists_archimedean_congruence β i z hz0
  let g : GL (UnitaryLift.EvenUnitaryIndex 2) F := b
  have e1 : UnitaryLift.EvenFormMatrix 2 F * β = unitaryInvolution F g.val * g.val := congrArg Units.val hb
  have e2 : β = g.valᴴ * UnitaryLift.EvenFormMatrix 2 F * g.val := by
    have e3 := congrArg (UnitaryLift.EvenFormMatrix 2 F * ·) e1
    simp only [unitaryInvolution, Matrix.mul_assoc, hyperbolicForm_mul_hyperbolicForm_mul] at e3
    rw [e3, Matrix.mul_assoc]
  refine ⟨g⁻¹, ?_⟩
  rw [e2]
  calc _ = (g.val * (g⁻¹).val)ᴴ * UnitaryLift.EvenFormMatrix 2 F * (g.val * (g⁻¹).val) := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [g.mul_inv, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
theorem MiddleDegreeVanishing.landherr_rank_four : MiddleDegreeVanishing.LandherrRankFour := fun F _ _ _ β hU hβ harc hloc => MiddleDegreeVanishing.landherr_rank_four_unramified F hU β hβ harc hloc
end
end
