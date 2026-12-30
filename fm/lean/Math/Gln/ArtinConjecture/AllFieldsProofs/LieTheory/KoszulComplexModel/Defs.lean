import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.KoszulComparisonStatement
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.MultiBlockDefs
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.DerivativeDefs
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.CoordinateChangeDefs
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.ZariskiDensityStatement
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFieldsProofs.P3_11
namespace KosG
open AutomorphicCohomology.UnipotentRadicalStructureProof

abbrev rE (E : CharactersWithLocalConditions.Fld) [NumberField E] : ℕ := Fintype.card (E →+* ℂ)

def eT (E : CharactersWithLocalConditions.Fld) [NumberField E] : Fin (rE E) ≃ (E →+* ℂ) := (Fintype.equivFin _).symm

def Ebm {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (l : ArtinGalois.RCt.WeightWithModels E N) (τ : E →+* ℂ) (k k' : Fin N) :
    Matrix l.δ l.δ ℂ :=
  Matrix.of fun p q => deriv (fun s : ℂ => lR l (Pi.mulSingle τ (KosD.gE k k' s)) p q) 0

def EbM {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (l : ArtinGalois.RCt.WeightWithModels E N) :
    Fin (rE E) → Fin N → Fin N → Module.End ℂ (l.δ → ℂ) :=
  fun t k k' => Matrix.toLin' (Ebm l (eT E t) k k')

def complexCoordinateIndex (E : CharactersWithLocalConditions.Fld) [NumberField E] (a b : ℕ) : ((Fin a × Fin b) × (E →+* ℂ)) ≃ Fin (rE E * (a * b)) :=
  ((Equiv.prodComm _ _).trans ((eT E).symm.prodCongr finProdFinEquiv)).trans finProdFinEquiv

def IndexPermutationMatrix₂ (E : CharactersWithLocalConditions.Fld) [NumberField E] (a b : ℕ) : Matrix (Fin (rE E * (a * b))) ((Fin a × Fin b) × (E →+* ℂ)) ℂ :=
  (1 : Matrix ((Fin a × Fin b) × (E →+* ℂ)) ((Fin a × Fin b) × (E →+* ℂ)) ℂ).submatrix (complexCoordinateIndex E a b).symm id

def Pe' (E : CharactersWithLocalConditions.Fld) [NumberField E] (a b : ℕ) : Matrix ((Fin a × Fin b) × (E →+* ℂ)) (Fin (rE E * (a * b))) ℂ :=
  (1 : Matrix ((Fin a × Fin b) × (E →+* ℂ)) ((Fin a × Fin b) × (E →+* ℂ)) ℂ).submatrix id (complexCoordinateIndex E a b).symm

theorem inv_mul_indexPermutationMatrix (E : CharactersWithLocalConditions.Fld) [NumberField E] (a b : ℕ) : Pe' E a b * IndexPermutationMatrix₂ E a b = 1 := by
  rw [Pe', IndexPermutationMatrix₂, Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_id_id]

theorem Pe_mul_rightInverse (E : CharactersWithLocalConditions.Fld) [NumberField E] (a b : ℕ) : IndexPermutationMatrix₂ E a b * Pe' E a b = 1 := by
  rw [Pe', IndexPermutationMatrix₂, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul, Matrix.submatrix_one_equiv]

def RcM {E : CharactersWithLocalConditions.Fld} [NumberField E] {a b : ℕ} (l : ArtinGalois.RCt.WeightWithModels E (a + b)) :
    ((E →+* ℂ) → GL (Fin a) ℂ) × ((E →+* ℂ) → GL (Fin b) ℂ) →*
      Matrix (Finset (Fin (rE E * (a * b))) × l.δ) (Finset (Fin (rE E * (a * b))) × l.δ) ℂ :=
  LeviExteriorRep (lR l) (IndexPermutationMatrix₂ E a b) (Pe' E a b) (inv_mul_indexPermutationMatrix E a b) (Pe_mul_rightInverse E a b)

def blockOperatorAtRoot {r a b : ℕ} {δ : Type} (F : Fin r → Fin (a + b) → Fin (a + b) → Matrix δ δ ℂ) (k : Fin (r * (a * b))) :
    Matrix δ δ ℂ :=
  F (finProdFinEquiv.symm k).1 (Fin.castAdd b (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1)
    (Fin.natAdd a (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)

def KoszulModelOperators {E : CharactersWithLocalConditions.Fld} [NumberField E] {a b : ℕ} (l : ArtinGalois.RCt.WeightWithModels E (a + b)) :
    Fin (rE E * (a * b)) → Matrix l.δ l.δ ℂ :=
  blockOperatorAtRoot fun t => Ebm l (eT E t)

def toF {κ δ : Type} (ψ : Finset κ × δ → ℂ) : Finset κ → δ → ℂ := fun S p => ψ (S, p)

def muA {E : CharactersWithLocalConditions.Fld} [NumberField E] {a b : ℕ} (l₁ : ArtinGalois.RCt.WeightWithModels E a) (l₂ : ArtinGalois.RCt.WeightWithModels E b) (t : Fin (rE E)) :
    Fin (a + b) → ℤ :=
  Fin.append (l₁.a (eT E t)) (l₂.a (eT E t))

def lR2 {E : CharactersWithLocalConditions.Fld} [NumberField E] {a b : ℕ} (l₁ : ArtinGalois.RCt.WeightWithModels E a) (l₂ : ArtinGalois.RCt.WeightWithModels E b) :
    ((E →+* ℂ) → GL (Fin a) ℂ) × ((E →+* ℂ) → GL (Fin b) ℂ) →* Matrix (l₁.δ × l₂.δ) (l₁.δ × l₂.δ) ℂ where
  toFun z := Matrix.kroneckerMap (· * ·) (lR l₁ z.1) (lR l₂ z.2)
  map_one' := by simp
  map_mul' z z' := by simp [Matrix.mul_kronecker_mul]

def IsAlgebraicLeviRep {c : Type} [Fintype c] {a b : ℕ} {m : Type} [Fintype m] [DecidableEq m]
    (ρ : (c → GL (Fin a) ℂ) × (c → GL (Fin b) ℂ) →* Matrix m m ℂ) : Prop :=
  ∃ (e : ℕ) (P : m → m → MvPolynomial ((c × Fin a × Fin a) ⊕ (c × Fin b × Fin b)) ℂ), ∀ z p q,
    ρ z p q * (∏ τ, (z.1 τ).val.det * (z.2 τ).val.det) ^ e =
      MvPolynomial.eval (Sum.elim (fun v => (z.1 v.1).val v.2.1 v.2.2) (fun v => (z.2 v.1).val v.2.1 v.2.2)) (P p q)

def tP {E : CharactersWithLocalConditions.Fld} [NumberField E] {a b : ℕ} (g : ArithmeticGroupCohomology.GLq E a × ArithmeticGroupCohomology.GLq E b) :
    ((E →+* ℂ) → GL (Fin a) ℂ) × ((E →+* ℂ) → GL (Fin b) ℂ) :=
  (fun τ => Matrix.GeneralLinearGroup.map τ g.1, fun τ => Matrix.GeneralLinearGroup.map τ g.2)

def IsBorelPoint {c : Type} {a b : ℕ} (z : (c → GL (Fin a) ℂ) × (c → GL (Fin b) ℂ)) : Prop :=
  ∀ τ, (z.1 τ).val.BlockTriangular id ∧ (z.2 τ).val.BlockTriangular id

def chB {c : Type} [Fintype c] {a b : ℕ} (μ₁ : c → Fin a → ℤ) (μ₂ : c → Fin b → ℤ)
    (z : (c → GL (Fin a) ℂ) × (c → GL (Fin b) ℂ)) : ℂ :=
  ∏ τ, (∏ k, (z.1 τ).val k k ^ μ₁ τ k) * ∏ k, (z.2 τ).val k k ^ μ₂ τ k

end KosG

open KosG KosC KosM KosQ KosA AutomorphicCohomology.UnipotentRadicalStructureProof

def LrGl : Prop := DerivativeHighestWeightModule →
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (N : ℕ) (l : ArtinGalois.RCt.WeightWithModels E N),
    (∀ t, GlRel (EbM l t)) ∧ BlocksCommute (EbM l)

def JointHighestWeightIrreducible : Prop := DerivativeHighestWeightModule →
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (N : ℕ) (l : ArtinGalois.RCt.WeightWithModels E N),
    IsJointIrreducibleHighestWeight (EbM l) fun t => l.a (eT E t)

def UnipotentTranslationDerivs : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (a b : ℕ) (l : ArtinGalois.RCt.WeightWithModels E (a + b)) (κ : Type) [Fintype κ] [LinearOrder κ]
    (Pn : Matrix ((Fin a × Fin b) × (E →+* ℂ)) κ ℂ) (U : (κ → ℝ) → Matrix l.δ l.δ ℂ),
    (∀ y, U y = lR l fun τ => nG (Matrix.of fun i j => (Pn *ᵥ fun k => (y k : ℂ)) ((i, j), τ))) →
    ∀ j, CoordinateDerivativeAtZero U j = ∑ c, Pn c j • Ebm l c.2 (Fin.castAdd b c.1.1) (Fin.natAdd a c.1.2)

def KoszulBlockDifferentialEq : Prop :=
  ∀ (r a b : ℕ) (δ : Type) [Fintype δ] [DecidableEq δ] (F : Fin r → Fin (a + b) → Fin (a + b) → Matrix δ δ ℂ)
    (ψ : Finset (Fin (r * (a * b))) × δ → ℂ),
    toF (koszulOperatorMatrix (blockOperatorAtRoot F) *ᵥ ψ) = multiBlockKoszulDifferential (fun t k k' => Matrix.toLin' (F t k k')) (toF ψ)

def LeviDerivativeFormula : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (a b : ℕ) (l : ArtinGalois.RCt.WeightWithModels E (a + b)) (t : Fin (rE E))
    (ψ : Finset (Fin (rE E * (a * b))) × l.δ → ℂ),
    (∀ x x' : Fin a, toF ((Matrix.of fun P Q => deriv (fun s : ℂ =>
        RcM l (Pi.mulSingle (eT E t) (KosD.gE x x' s), 1) P Q) 0) *ᵥ ψ) = GxM (EbM l) t x x' (toF ψ)) ∧
    ∀ y y' : Fin b, toF ((Matrix.of fun P Q => deriv (fun s : ℂ =>
        RcM l (1, Pi.mulSingle (eT E t) (KosD.gE y y' s)) P Q) 0) *ᵥ ψ) = GyM (EbM l) t y y' (toF ψ)

def LeviBorelEigenvectorWeight : Prop := LeviDerivativeFormula →
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (a b : ℕ) (l : ArtinGalois.RCt.WeightWithModels E (a + b)) (l₁ : ArtinGalois.RCt.WeightWithModels E a) (l₂ : ArtinGalois.RCt.WeightWithModels E b)
    (ψ : Finset (Fin (rE E * (a * b))) × l.δ → ℂ),
    (∀ z, IsBorelPoint z → RcM l z *ᵥ ψ = chB l₁.a l₂.a z • ψ) →
    (∀ t x, GxM (EbM l) t x x (toF ψ) = (muA l₁ l₂ t (Fin.castAdd b x) : ℂ) • toF ψ) ∧
    (∀ t y, GyM (EbM l) t y y (toF ψ) = (muA l₁ l₂ t (Fin.natAdd a y) : ℂ) • toF ψ) ∧
    (∀ t x x', x < x' → GxM (EbM l) t x x' (toF ψ) = 0) ∧ (∀ t y y', y < y' → GyM (EbM l) t y y' (toF ψ) = 0)

def RcComm : Prop := DerivativeConj →
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (a b : ℕ) (l : ArtinGalois.RCt.WeightWithModels E (a + b)) z,
    RcM l z * koszulOperatorMatrix (KoszulModelOperators l) = koszulOperatorMatrix (KoszulModelOperators l) * RcM l z

def RcPol : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (a b : ℕ) (l : ArtinGalois.RCt.WeightWithModels E (a + b)), IsAlgebraicLeviRep (RcM l)

def TensorRepAlgebraic : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (a b : ℕ) (l₁ : ArtinGalois.RCt.WeightWithModels E a) (l₂ : ArtinGalois.RCt.WeightWithModels E b), IsAlgebraicLeviRep (lR2 l₁ l₂)

def CompleteReducibility : Prop :=
  ∀ (c : Type) [Fintype c] [DecidableEq c] (a b : ℕ) (m : Type) [Fintype m] [DecidableEq m]
    (ρ : (c → GL (Fin a) ℂ) × (c → GL (Fin b) ℂ) →* Matrix m m ℂ), IsAlgebraicLeviRep ρ →
    ∀ X B : Submodule ℂ (m → ℂ), B ≤ X → (∀ z, ∀ v ∈ X, ρ z *ᵥ v ∈ X) → (∀ z, ∀ v ∈ B, ρ z *ᵥ v ∈ B) →
    ∃ C : Submodule ℂ (m → ℂ), C ≤ X ∧ (∀ z, ∀ v ∈ C, ρ z *ᵥ v ∈ C) ∧ B ⊓ C = ⊥ ∧ B ⊔ C = X

def RationalPointsDensity : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (a b : ℕ) (m m' : Type) [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
    (ρ₁ : ((E →+* ℂ) → GL (Fin a) ℂ) × ((E →+* ℂ) → GL (Fin b) ℂ) →* Matrix m m ℂ)
    (ρ₂ : ((E →+* ℂ) → GL (Fin a) ℂ) × ((E →+* ℂ) → GL (Fin b) ℂ) →* Matrix m' m' ℂ), IsAlgebraicLeviRep ρ₁ → IsAlgebraicLeviRep ρ₂ →
    ∀ (f : Matrix m' m ℂ) (X : Submodule ℂ (m → ℂ)),
      (∀ g : ArithmeticGroupCohomology.GLq E a × ArithmeticGroupCohomology.GLq E b, ∀ v ∈ X, f *ᵥ (ρ₁ (tP g) *ᵥ v) = ρ₂ (tP g) *ᵥ (f *ᵥ v)) →
      ∀ z, ∀ v ∈ X, f *ᵥ (ρ₁ z *ᵥ v) = ρ₂ z *ᵥ (f *ᵥ v)

def RationalToComplexTransfer : Prop := NumberFieldZariskiDensity → RationalPointsDensity

def HighestWeightCocycleExists : Prop := RationalPointsDensity → CompleteReducibility → RcPol → TensorRepAlgebraic → RcComm → DerivativeConj →
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (a b : ℕ) (l : ArtinGalois.RCt.WeightWithModels E (a + b)) (i : ℕ)
    (δ'' : Type) [Fintype δ''] [DecidableEq δ''] (W'' : ArithmeticGroupCohomology.GLq E a × ArithmeticGroupCohomology.GLq E b →* Matrix δ'' δ'' ℂ)
    (z : (Finset (Fin (rE E * (a * b))) × l.δ → ℂ) →ₗ[ℂ] (δ'' → ℂ)),
    (∀ w, ∃ v, Deg i v ∧ koszulOperatorMatrix (KoszulModelOperators l) *ᵥ v = 0 ∧ z v = w) →
    (∀ v, Deg i v → koszulOperatorMatrix (KoszulModelOperators l) *ᵥ v = 0 → (z v = 0 ↔ ∃ u, koszulOperatorMatrix (KoszulModelOperators l) *ᵥ u = v)) →
    (∀ g v, Deg i v → koszulOperatorMatrix (KoszulModelOperators l) *ᵥ v = 0 → z (RcM l (tP g) *ᵥ v) = W'' g *ᵥ z v) →
    ∀ (l₁ : ArtinGalois.RCt.WeightWithModels E a) (l₂ : ArtinGalois.RCt.WeightWithModels E b) (P : Matrix (l₁.δ × l₂.δ) δ'' ℂ) (P' : Matrix δ'' (l₁.δ × l₂.δ) ℂ),
      P * P' = 1 →
      (∀ g, P * W'' g = Matrix.kroneckerMap (· * ·)
        (Matrix.of (l₁.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.1))
        (Matrix.of (l₂.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.2)) * P) →
      ∃ ψ, Deg i ψ ∧ koszulOperatorMatrix (KoszulModelOperators l) *ᵥ ψ = 0 ∧ (∀ u, koszulOperatorMatrix (KoszulModelOperators l) *ᵥ u ≠ ψ) ∧
        ∀ z, IsBorelPoint z → RcM l z *ᵥ ψ = chB l₁.a l₂.a z • ψ

def GlM : Prop := KoszulCoordinateChange → UnipotentTranslationDerivs →
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (a b : ℕ) (l : ArtinGalois.RCt.WeightWithModels E (a + b))
    (κ : Type) [Fintype κ] [LinearOrder κ] (U : (κ → ℝ) → Matrix l.δ l.δ ℂ)
    (W' : ArithmeticGroupCohomology.GLq E a × ArithmeticGroupCohomology.GLq E b →* Matrix (Finset κ × l.δ) (Finset κ × l.δ) ℂ), LeviExplicitStructureOfWeight l U W' →
    ∀ (i : ℕ) (δ'' : Type) [Fintype δ''] [DecidableEq δ''] (W'' : ArithmeticGroupCohomology.GLq E a × ArithmeticGroupCohomology.GLq E b →* Matrix δ'' δ'' ℂ)
      (z : (Finset κ × l.δ → ℂ) →ₗ[ℂ] (δ'' → ℂ)), Model U W' i W'' z →
    ∃ zc : (Finset (Fin (rE E * (a * b))) × l.δ → ℂ) →ₗ[ℂ] (δ'' → ℂ),
      (∀ w, ∃ v, Deg i v ∧ koszulOperatorMatrix (KoszulModelOperators l) *ᵥ v = 0 ∧ zc v = w) ∧
      (∀ v, Deg i v → koszulOperatorMatrix (KoszulModelOperators l) *ᵥ v = 0 → (zc v = 0 ↔ ∃ u, koszulOperatorMatrix (KoszulModelOperators l) *ᵥ u = v)) ∧
      ∀ g v, Deg i v → koszulOperatorMatrix (KoszulModelOperators l) *ᵥ v = 0 → zc (RcM l (tP g) *ᵥ v) = W'' g *ᵥ zc v

def GlJ : Prop :=
  KostantHalfMultiBlock → DerivativeHighestWeightModule → DerivativeConj → KoszulCoordinateChange → LrGl → JointHighestWeightIrreducible → UnipotentTranslationDerivs → KoszulBlockDifferentialEq → LeviDerivativeFormula → LeviBorelEigenvectorWeight → RcComm → HighestWeightCocycleExists → RationalPointsDensity → CompleteReducibility →
    RcPol → TensorRepAlgebraic → GlM → KosGlue

end ArtinAllFieldsProofs.P3_11
