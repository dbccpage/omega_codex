import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.CellsAndHeights
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
set_option autoImplicit false
open NumberField Matrix
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL IsLev atC absF finiteLatticeHeight)
open IntegralDuality (IsGeneralLinearLevel)
open UnitaryCusps.UnitarySymmetricSpace₂ (congruenceByInverse archimedeanHeight archimedeanDetNormSq detF rationalToFiniteAdelic PosDefHermitianCell normalizedHeightGL)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGalois.RCt
section act
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
open UnitaryCusps.UnitarySymmetricSpace₂ (actionNormalisingFactor congruenceByInverse_one congruenceByInverse_mul normSq_det_mul_det_congruenceByInverse)
theorem atC_mul' {ι : Type} [Fintype ι] [DecidableEq ι] (w : AutomorphicRepresentationsGL.CP E) (a b : GL ι E) :
    atC w (a * b) = atC w a * atC w b := map_mul (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE w)) a b
theorem atC_one' {ι : Type} [Fintype ι] [DecidableEq ι] (w : AutomorphicRepresentationsGL.CP E) : atC w (1 : GL ι E) = 1 :=
  map_one (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE w))
theorem nrmA_pos {ι : Type} [Fintype ι] [DecidableEq ι] (γ : GL ι E) : 0 < archimedeanDetNormSq γ :=
  Finset.prod_pos fun _ _ => pow_pos (ArithmeticGroupCohomology.CMEmbeddingDeterminant.norm_det_pos _) 2
theorem nrmA_mul {ι : Type} [Fintype ι] [DecidableEq ι] (a b : GL ι E) : archimedeanDetNormSq (a * b) = archimedeanDetNormSq a * archimedeanDetNormSq b := by
  simp only [archimedeanDetNormSq, atC_mul', Units.val_mul, det_mul, norm_mul, mul_pow, Finset.prod_mul_distrib]
theorem facG_pos {N : ℕ} (γ : GLq E N) : 0 < actionNormalisingFactor γ := Real.rpow_pos_of_pos (nrmA_pos γ) _
theorem facG_one {N : ℕ} : actionNormalisingFactor (1 : GLq E N) = 1 := by simp [actionNormalisingFactor, archimedeanDetNormSq, atC_one']
theorem facG_mul {N : ℕ} (a b : GLq E N) : actionNormalisingFactor (a * b) = actionNormalisingFactor a * actionNormalisingFactor b := by
  rw [actionNormalisingFactor, nrmA_mul, Real.mul_rpow (nrmA_pos a).le (nrmA_pos b).le]; rfl
theorem facG_pow {N : ℕ} (γ : GLq E N) : actionNormalisingFactor γ ^ (N * Fintype.card (AutomorphicRepresentationsGL.CP E)) = archimedeanDetNormSq γ := by
  rcases Nat.eq_zero_or_pos (N * Fintype.card (AutomorphicRepresentationsGL.CP E)) with h | h
  · rw [h, pow_zero]
    rcases Nat.mul_eq_zero.1 h with rfl | h'
    · simp [archimedeanDetNormSq]
    · have := Fintype.card_eq_zero_iff.1 h'
      simp [archimedeanDetNormSq]
  · rw [actionNormalisingFactor, ← Nat.cast_mul, Real.rpow_inv_natCast_pow (nrmA_pos γ).le h.ne']
instance actG (N : ℕ) : MulAction (GLq E N) (PosDefHermitianCell E N) where
  smul γ Q := ⟨fun w => (actionNormalisingFactor γ : ℂ) • congruenceByInverse (atC w γ) (Q.1 w), fun w =>
    (ArithmeticGroupCohomology.CMEmbeddingDeterminant.posDef_conj (Q.2.1 w) _).smul (Complex.zero_lt_real.2 (facG_pos γ)), by
      simp only [det_smul, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      rw [← pow_mul, ← Complex.ofReal_pow, facG_pow, archimedeanDetNormSq, Complex.ofReal_prod, ← Finset.prod_mul_distrib,
        Finset.prod_congr rfl fun w _ => normSq_det_mul_det_congruenceByInverse (atC w γ) (Q.1 w)]
      exact Q.2.2⟩
  one_smul Q := Subtype.ext (funext fun w => by
    show (actionNormalisingFactor (1 : GLq E N) : ℂ) • congruenceByInverse (atC w 1) _ = _
    rw [facG_one, atC_one', congruenceByInverse_one]; simp)
  mul_smul a b Q := Subtype.ext (funext fun w => by
    show (actionNormalisingFactor (a * b) : ℂ) • congruenceByInverse (atC w (a * b)) _ = (actionNormalisingFactor a : ℂ) • congruenceByInverse (atC w a) ((actionNormalisingFactor b : ℂ) • congruenceByInverse (atC w b) _)
    rw [facG_mul, atC_mul', congruenceByInverse_mul]
    simp only [congruenceByInverse, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.ofReal_mul])
end act
def HtAll : Prop := ∀ (E ι : Type) [Field E] [NumberField E] [IsTotallyComplex E] [Fintype ι] [DecidableEq ι],
  (∀ (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (v : ι → E), (∀ w, (Q w).PosDef) → v ≠ 0 → 0 < archimedeanHeight Q v) ∧
  (∀ (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E), v ≠ 0 → 0 < finiteLatticeHeight g v) ∧
  (∀ (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E) (c : E), c ≠ 0 →
    archimedeanHeight Q (c • v) * finiteLatticeHeight g (c • v) = archimedeanHeight Q v * finiteLatticeHeight g v) ∧
  (∀ (g k : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E), k ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w ι) → finiteLatticeHeight (g * k) v = finiteLatticeHeight g v ∧ detF k = 1) ∧
  (∀ h : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E), ∃ c : ℝ, 0 < c ∧ ∀ (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E), finiteLatticeHeight (g * h) v ≤ c * finiteLatticeHeight g v) ∧
  (∀ v : ι → E, Continuous fun Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ => archimedeanHeight Q v) ∧
  (∀ g h : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E), 0 < detF g ∧ detF (g * h) = detF g * detF h) ∧
  (∀ γ : GL ι E, detF (rationalToFiniteAdelic γ) * archimedeanDetNormSq γ = 1) ∧
  ∀ (γ : GL ι E) (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E),
    archimedeanHeight (fun w => congruenceByInverse (atC w γ) (Q w)) (γ.val *ᵥ v) = archimedeanHeight Q v ∧ finiteLatticeHeight (rationalToFiniteAdelic γ * g) (γ.val *ᵥ v) = finiteLatticeHeight g v
def NorthcottLocalFiniteness₂ : Prop := ∀ (E ι : Type) [Field E] [NumberField E] [IsTotallyComplex E] [Fintype ι] [DecidableEq ι]
  (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (C : Set (AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ)) (B : ℝ), IsCompact C → (∀ Q ∈ C, ∀ w, (Q w).PosDef) →
  {ℓ : Projectivization E (ι → E) | ∃ Q ∈ C, archimedeanHeight Q ℓ.rep * finiteLatticeHeight g ℓ.rep < B}.Finite
def PropAll : Prop := ∀ (E ι : Type) [Field E] [NumberField E] [IsTotallyComplex E] [Fintype ι] [DecidableEq ι]
  (C C' : Set (AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ)) (g g' : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), IsCompact C → IsCompact C' →
  (∀ Q ∈ C, ∀ w, (Q w).PosDef) → (∀ Q ∈ C', ∀ w, (Q w).PosDef) →
  {γ : GL ι E | (∃ Q ∈ C, (fun w => congruenceByInverse (atC w γ) (Q w)) ∈ C') ∧
    g'⁻¹ * (rationalToFiniteAdelic γ * g) ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w ι)}.Finite
def CountableCosetsGL : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ) (K : Subgroup (GLa E N)), IsGeneralLinearLevel K →
  Countable (GLa E N ⧸ K)
def CellStatementGL : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ), 0 < N →
  Nonempty (PosDefHermitianCell E N ≃ₜ (Fin (Fintype.card (AutomorphicRepresentationsGL.CP E) * N ^ 2 - 1) → ℝ))
def OrientationGL : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ),
  ContinuousConstSMul (GLq E N) (PosDefHermitianCell E N) ∧
  ∀ m : ℕ, 0 < m → ∀ γ : GLq E N, ∃ h ∈ Subgroup.closure (Set.range fun h : PosDefHermitianCell E N ≃ₜ PosDefHermitianCell E N => h ^ m),
    ∀ x, h x = γ • x
def SmallG : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ) (Q : PosDefHermitianCell E N) (g : GLa E N),
  0 < N → Submodule.span E {v : Fin N → E | normalizedHeightGL Q g v < 1} ≠ ⊤
def ConvG : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ),
  ∃ (r : ℕ) (φ : PosDefHermitianCell E (n + 1) → Fin r → ℝ), Topology.IsEmbedding φ ∧ ∀ c : ℝ, 0 < c →
    (∀ x : Fin (n + 1) → E, x (Fin.last n) = 0 → Convex ℝ (φ '' {Q | archimedeanHeight Q.1 x < c})) ∧
    ∀ s : Finset (Fin (n + 1) → E), (∀ x ∈ s, x (Fin.last n) = 0) → ∃ Q : PosDefHermitianCell E (n + 1), ∀ x ∈ s, archimedeanHeight Q.1 x < c
def CoreG : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ) (K : Subgroup (GLa E N)),
  0 < N → IsGeneralLinearLevel K →
  ∀ ε : ℝ, 0 < ε → ∃ C : Set (PosDefHermitianCell E N), IsCompact C ∧ ∃ s : Finset (GLa E N), ∀ (g : GLa E N) (x : PosDefHermitianCell E N),
    (∀ v, v ≠ 0 → ε ≤ normalizedHeightGL x g v) → ∃ γ : GLq E N, γ • x ∈ C ∧ ∃ y ∈ s, y⁻¹ * (rationalToAdelicGL₅ E N γ * g) ∈ K
def LfinOf : Prop := HtAll → NorthcottLocalFiniteness₂
def SmallOf : Prop := HtAll → SmallG
def CoreOf : Prop := HtAll → CoreG
def GeoOf : Prop := HtAll → NorthcottLocalFiniteness₂ → PropAll → CountableCosetsGL → CellStatementGL → OrientationGL → SmallG → ConvG → CoreG → GeneralLinearGeometryStatement
end ArtinGalois.RCt
