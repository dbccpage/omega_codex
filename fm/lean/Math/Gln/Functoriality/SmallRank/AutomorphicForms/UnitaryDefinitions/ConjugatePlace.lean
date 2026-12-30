import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AnisotropicGroup
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMExtension.HermitianIdeles
import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.IrreducibleMatrix
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.Lattices.Minkowski.LatticeWithoutShortVectors
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.SplitPairRamification
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.InfinityType
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.PadicCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open UnitaryBaseChange
noncomputable section
namespace UnitaryTraceFormula
def ConjugatePlaceComponent : Prop := ForallCMAlgebraFrames fun E _ _ N 𝔅 _ _ _ _ _ A q => ∀ M Y (w : Pl E) ρ, cP w ≠ w → IsSplitLocalComponent q M Y w ρ →
  ∃ ρ', IsSplitLocalComponent q M Y (cP w) ρ' ∧ (AutomorphicRepresentationsGL.SC ρ → AutomorphicRepresentationsGL.SC ρ') ∧ (ρ'.Sph ↔ ρ.Sph) ∧ (ρ.Sph → AutomorphicTensorProduct.sat ρ' = (AutomorphicTensorProduct.sat ρ).map (·⁻¹)) ∧
    ∀ Pi : AutomorphicRepresentationsGL.Cusp E (Fin N), Pi.Unitary → IsConjugateSelfDual₂ Pi → AutomorphicRepresentationsGL.IsIsomorphicRep ρ (Pi.loc w) → AutomorphicRepresentationsGL.IsIsomorphicRep ρ' (Pi.loc (cP w))
def ConjugatePlaceReduction : Prop := LocalInputs₃ → LocalTraceProperties → BaseChangeAndInduction.Glob → ConjugatePlaceComponent
end UnitaryTraceFormula
end
end
section
open NumberField Polynomial
open scoped Classical
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory UnitaryBaseChange
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
def GaloisDefiniteAllForms : Prop := AllL fun k _ _ p _ ι => ∀ n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) Y, IsLargeCMField k (n + 1) → (∀ w ∈ ovP k p, cP (E := k) w ≠ w) →
  IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y → ∃ r : Rep (n + 1) (Ol p), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧ UnitarySimilitudeShimura.IsConjugateSelfDual k r ∧
    (∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) ρ, w ∉ ovP k p → cP w ≠ w → IsSplitLocalComponent D.q D.M Y w ρ → ρ.Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat ρ))) ∧
    ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), cP w = w → Unram k v.P r
def GaloisDefiniteAllReduction : Prop := SpectralInputs → ConjugatePlaceComponent → Up → SupercuspidalCongruences → WeakGaloisRepresentationsOfCuspForms → GaloisDefiniteAllForms
end UnitaryTraceFormula
end
end
section
open NumberField Polynomial
open scoped Classical
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp)
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
def GaloisPrincipalSeriesSplit : Prop := AllL fun k _ _ p _ ι => AutomorphicTensorProduct.IsUnramifiedCMField k → ∀ (N : ℕ) (π : Cusp k (Fin N)) (r : Rep N (Ol p)), 0 < N → π.IsRegularAlgebraicConjSelfDual →
  IsRep (Gal k) r → IsSemisimpleOn₂ (Gal k) (gen r) →
  (∀ (w : AutomorphicTensorProduct.Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p → (π.loc w).Sph → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (π.loc w)))) →
  ∀ (P : Ideal Zb) (hP : P.IsMaximal), (p : Zb) ∉ P → AutomorphicTensorProduct.Split (k := k) (ptP k inferInstance P hP).v →
  ∀ ξ : Fin N → BaseChangeAndInduction.Chr (ptP k inferInstance P hP), (∀ i, Continuous (ξ i)) →
    supp (cl (x := ptP k inferInstance P hP) (π.loc (ptP k inferInstance P hP).v)) =
      Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ i)) → (∀ i j, ξ i ≠ ξ j * BaseChangeAndInduction.nu _ 1) →
    (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal k, r g ^ e = 1) ∧ ∀ g : (ptP k inferInstance P hP).W,
      ι (gen r g).val.trace = ∑ i, chQ (ptP k inferInstance P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g
end UnitaryTraceFormula
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HermitianFormFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem ex_eps (hU : UnitaryLift.Unr E) : ∃ ε : AutomorphicRepresentationsGL.FiniteAdeles₄ E, star ε * ε = -1 := by
  obtain ⟨k, hk⟩ := UnitaryTraceComparison.CMClassFieldTheory.ad_norm (UnitaryLift.cA E) hU (-1) (by simp) (fun u hu => by
    have : Valued.v (((-1 : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ E) u) = 1 := by
      show Valued.v (-1 : Fv E u) = 1
      rw [Valuation.map_neg, map_one]
    rw [show ((-1 : (AutomorphyLiftingStatement.Ad E)ˣ) : AutomorphyLiftingStatement.Ad E) u = ((-1 : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ E) u from rfl, this]
    simp)
  exact ⟨k.val, hk.symm.trans (by simp)⟩

theorem complexEmbedding_star₂ (i : AutomorphicRepresentationsGL.CP E) (x : E) : AutomorphicRepresentationsGL.coE i (star x) = star (AutomorphicRepresentationsGL.coE i x) :=
  IsCMField.complexEmbedding_complexConj E _ x

theorem ex_c (i₀ : AutomorphicRepresentationsGL.CP E) : ∃ c : E, star c = c ∧ c ≠ 0 ∧ ∃ ρ : AutomorphicRepresentationsGL.CP E → ℝ, (∀ i, AutomorphicRepresentationsGL.coE i c = ρ i) ∧ ρ i₀ < 0 ∧
    ∀ i, i ≠ i₀ → 0 < ρ i := by
  let t' : InfinitePlace E → E := fun v => if v = i₀.1 then -1 else 1
  let t : (v : InfinitePlace E) → WithAbs v.1 := fun v => WithAbs.toAbs v.1 (t' v)
  obtain ⟨x, hx⟩ := (InfinitePlace.denseRange_algebraMap_pi E).exists_dist_lt t (ε := 1 / 2) (by norm_num)
  rw [dist_pi_lt_iff (by norm_num)] at hx
  have hv : ∀ i : AutomorphicRepresentationsGL.CP E, ‖((if i = i₀ then -1 else 1 : ℂ)) - AutomorphicRepresentationsGL.coE i x‖ < 1 / 2 := fun i => by
    have h1 := hx i.1
    rw [dist_eq_norm] at h1
    have h2 : i.1 (t' i.1 - x) < 1 / 2 := h1
    rw [← InfinitePlace.norm_embedding_eq, map_sub] at h2
    refine lt_of_eq_of_lt ?_ h2
    congr 2
    simp only [t', AutomorphicRepresentationsGL.coE, Subtype.ext_iff]
    split_ifs <;> simp
  have hr : ∀ i : AutomorphicRepresentationsGL.CP E, AutomorphicRepresentationsGL.coE i (x + star x) = ((2 * (AutomorphicRepresentationsGL.coE i x).re : ℝ) : ℂ) := fun i => by
    rw [map_add, complexEmbedding_star₂]
    simpa using Complex.add_conj (AutomorphicRepresentationsGL.coE i x)
  have hre : ∀ i : AutomorphicRepresentationsGL.CP E, |(if i = i₀ then -1 else 1 : ℝ) - (AutomorphicRepresentationsGL.coE i x).re| < 1 / 2 := fun i => by
    refine lt_of_le_of_lt ?_ (hv i)
    refine le_of_eq_of_le ?_ (Complex.abs_re_le_norm _)
    split_ifs <;> simp
  have n0 : (AutomorphicRepresentationsGL.coE i₀ x).re < 0 := by
    have := abs_lt.1 (hre i₀)
    simp only [if_true] at this
    linarith [this.1, this.2]
  refine ⟨x + star x, by simp [add_comm], fun e => ?_, fun i => 2 * (AutomorphicRepresentationsGL.coE i x).re, hr, by linarith, fun i hi => ?_⟩
  · have := hr i₀
    rw [e, map_zero] at this
    have h3 : (2 * (AutomorphicRepresentationsGL.coE i₀ x).re : ℝ) = 0 := by exact_mod_cast this.symm
    linarith
  · have := abs_lt.1 (hre i)
    rw [if_neg hi] at this
    linarith [this.1, this.2]
end UnitaryTraceFormula.HermitianFormFrame
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HermitianFormFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

abbrev DiagonalHermitianEntries (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Type :=
  {d : Fin (n + 1) → E // (∀ j, star (d j) = d j) ∧ ∀ j, d j ≠ 0}
def TwistedInvolutionMatrixAlgebra (d : DiagonalHermitianEntries E n) : Type := Matrix (Fin (n + 1)) (Fin (n + 1)) E
variable (d : DiagonalHermitianEntries E n)
instance : Ring (TwistedInvolutionMatrixAlgebra d) := inferInstanceAs (Ring (Matrix (Fin (n + 1)) (Fin (n + 1)) E))
instance : Algebra E (TwistedInvolutionMatrixAlgebra d) := inferInstanceAs (Algebra E (Matrix (Fin (n + 1)) (Fin (n + 1)) E))
instance : FiniteDimensional E (TwistedInvolutionMatrixAlgebra d) := inferInstanceAs (FiniteDimensional E (Matrix (Fin (n + 1)) (Fin (n + 1)) E))
def DiagonalFormMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) E := Matrix.diagonal d.1
def DiagonalFormInverse : Matrix (Fin (n + 1)) (Fin (n + 1)) E := Matrix.diagonal fun j => (d.1 j)⁻¹
theorem Dg_mul_Di_eq_one : DiagonalFormMatrix d * DiagonalFormInverse d = 1 := by
  simp [DiagonalFormMatrix, DiagonalFormInverse, Matrix.diagonal_mul_diagonal, mul_inv_cancel₀ (d.2.2 _)]
theorem Di_mul_Dg_eq_one : DiagonalFormInverse d * DiagonalFormMatrix d = 1 := by
  simp [DiagonalFormMatrix, DiagonalFormInverse, Matrix.diagonal_mul_diagonal, inv_mul_cancel₀ (d.2.2 _)]
theorem conjTranspose_Dg : (DiagonalFormMatrix d)ᴴ = DiagonalFormMatrix d := by
  simp [DiagonalFormMatrix, Matrix.diagonal_conjTranspose, funext_iff, d.2.1, Pi.star_apply]
theorem conjTranspose_Di : (DiagonalFormInverse d)ᴴ = DiagonalFormInverse d := by
  simp [DiagonalFormInverse, Matrix.diagonal_conjTranspose, funext_iff, d.2.1, Pi.star_apply]
abbrev TwistedInvolutionMatrixAlgebra.m {d : DiagonalHermitianEntries E n} (x : TwistedInvolutionMatrixAlgebra d) : Matrix (Fin (n + 1)) (Fin (n + 1)) E := x
instance : StarRing (TwistedInvolutionMatrixAlgebra d) where
  star x := DiagonalFormInverse d * x.mᴴ * DiagonalFormMatrix d
  star_involutive x := by
    show DiagonalFormInverse d * (DiagonalFormInverse d * x.mᴴ * DiagonalFormMatrix d)ᴴ * DiagonalFormMatrix d = x.m
    simp only [Matrix.conjTranspose_mul, conjTranspose_Dg, conjTranspose_Di, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Di_mul_Dg_eq_one,
      Matrix.mul_one]
    rw [← Matrix.mul_assoc, Di_mul_Dg_eq_one, Matrix.one_mul]
  star_mul x y := by
    show DiagonalFormInverse d * (x.m * y.m)ᴴ * DiagonalFormMatrix d = DiagonalFormInverse d * y.mᴴ * DiagonalFormMatrix d * (DiagonalFormInverse d * x.mᴴ * DiagonalFormMatrix d)
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (DiagonalFormMatrix d) (DiagonalFormInverse d), Dg_mul_Di_eq_one, Matrix.one_mul]
  star_add x y := by
    show DiagonalFormInverse d * (x.m + y.m)ᴴ * DiagonalFormMatrix d = DiagonalFormInverse d * x.mᴴ * DiagonalFormMatrix d + DiagonalFormInverse d * y.mᴴ * DiagonalFormMatrix d
    rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
theorem star_m (x : TwistedInvolutionMatrixAlgebra d) : (star x).m = DiagonalFormInverse d * x.mᴴ * DiagonalFormMatrix d := rfl
theorem star_ap (x : TwistedInvolutionMatrixAlgebra d) (p q) : (star x).m p q = (d.1 p)⁻¹ * star (x.m q p) * d.1 q := by
  rw [star_m]; simp [DiagonalFormMatrix, DiagonalFormInverse, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
instance : StarModule E (TwistedInvolutionMatrixAlgebra d) := ⟨fun r x => by
  show DiagonalFormInverse d * (r • x.m)ᴴ * DiagonalFormMatrix d = star r • (DiagonalFormInverse d * x.mᴴ * DiagonalFormMatrix d)
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]⟩

variable {d} (r : AutomorphicRepresentationsGL.CP E → Fin (n + 1) → ℝ) (hr : ∀ i j, 0 < r i j)
def ArchimedeanDiagonalMatrix (i : AutomorphicRepresentationsGL.CP E) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal fun j => (r i j : ℂ)
def InverseArchimedeanDiagonal (i : AutomorphicRepresentationsGL.CP E) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal fun j => ((r i j : ℂ))⁻¹
include hr in
theorem archimedeanDiagonalMatrix_mul_inverse (i) : ArchimedeanDiagonalMatrix r i * InverseArchimedeanDiagonal r i = 1 := by
  have : ∀ j, (r i j : ℂ) ≠ 0 := fun j => by exact_mod_cast (hr i j).ne'
  simp [ArchimedeanDiagonalMatrix, InverseArchimedeanDiagonal, Matrix.diagonal_mul_diagonal, mul_inv_cancel₀ (this _)]
include hr in
theorem Gn_mul_Gm_eq_one (i) : InverseArchimedeanDiagonal r i * ArchimedeanDiagonalMatrix r i = 1 := by
  have : ∀ j, (r i j : ℂ) ≠ 0 := fun j => by exact_mod_cast (hr i j).ne'
  simp [ArchimedeanDiagonalMatrix, InverseArchimedeanDiagonal, Matrix.diagonal_mul_diagonal, inv_mul_cancel₀ (this _)]
def psi (i : AutomorphicRepresentationsGL.CP E) : TwistedInvolutionMatrixAlgebra d →+* Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ where
  toFun b := ArchimedeanDiagonalMatrix r i * b.m.map (AutomorphicRepresentationsGL.coE i) * InverseArchimedeanDiagonal r i
  map_one' := by
    show ArchimedeanDiagonalMatrix r i * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) E).map (AutomorphicRepresentationsGL.coE i) * InverseArchimedeanDiagonal r i = 1
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, archimedeanDiagonalMatrix_mul_inverse r hr]
  map_mul' x y := by
    show ArchimedeanDiagonalMatrix r i * (x.m * y.m).map (AutomorphicRepresentationsGL.coE i) * InverseArchimedeanDiagonal r i =
      ArchimedeanDiagonalMatrix r i * x.m.map (AutomorphicRepresentationsGL.coE i) * InverseArchimedeanDiagonal r i * (ArchimedeanDiagonalMatrix r i * y.m.map (AutomorphicRepresentationsGL.coE i) * InverseArchimedeanDiagonal r i)
    rw [Matrix.map_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (InverseArchimedeanDiagonal r i) (ArchimedeanDiagonalMatrix r i), Gn_mul_Gm_eq_one r hr, Matrix.one_mul]
  map_zero' := by
    show ArchimedeanDiagonalMatrix r i * (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) E).map (AutomorphicRepresentationsGL.coE i) * InverseArchimedeanDiagonal r i = 0
    simp
  map_add' x y := by
    show ArchimedeanDiagonalMatrix r i * (x.m + y.m).map (AutomorphicRepresentationsGL.coE i) * InverseArchimedeanDiagonal r i = _ + _
    rw [Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul]
theorem psi_ap (i) (b : TwistedInvolutionMatrixAlgebra d) (p q) : psi r hr i b p q = (r i p : ℂ) * AutomorphicRepresentationsGL.coE i (b.m p q) * ((r i q : ℂ))⁻¹ := by
  show (ArchimedeanDiagonalMatrix r i * b.m.map (AutomorphicRepresentationsGL.coE i) * InverseArchimedeanDiagonal r i) p q = _
  simp [ArchimedeanDiagonalMatrix, InverseArchimedeanDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
variable (s : AutomorphicRepresentationsGL.CP E → Fin (n + 1) → ℤˣ) (hs : ∀ i j, AutomorphicRepresentationsGL.coE i (d.1 j) = ((s i j : ℤ) : ℂ) * (r i j : ℂ) ^ 2)
theorem sgn_c (x : ℤˣ) : (((x : ℤ) : ℂ)) * ((x : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> simp
def arc : Arc (E := E) (TwistedInvolutionMatrixAlgebra d) (n + 1) where
  I := AutomorphicRepresentationsGL.CP E
  φ := AutomorphicRepresentationsGL.coE
  bij := (A0 E n).bij
  ψ := psi r hr
  scal i a := by
    ext p q
    rw [psi_ap]
    have : (r i p : ℂ) ≠ 0 := by exact_mod_cast (hr i p).ne'
    by_cases h : p = q
    · subst h
      have e : (algebraMap E (TwistedInvolutionMatrixAlgebra d) a).m p p = a := by
        show (algebraMap E (Matrix (Fin (n + 1)) (Fin (n + 1)) E) a) p p = a
        simp [Matrix.algebraMap_matrix_apply]
      rw [e]; simp [Matrix.scalar_apply]; field_simp
    · have e : (algebraMap E (TwistedInvolutionMatrixAlgebra d) a).m p q = 0 := by
        show (algebraMap E (Matrix (Fin (n + 1)) (Fin (n + 1)) E) a) p q = 0
        simp [Matrix.algebraMap_matrix_apply, h]
      rw [e]; simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h]
  sg := s
  adj i b := by
    ext p q
    have a0 := fun j => (show (r i j : ℂ) ≠ 0 by exact_mod_cast (hr i j).ne')
    have sp := sgn_c (s i p)
    have sq' := sgn_c (s i q)
    have s0 : ((s i p : ℤ) : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one sp
    rw [psi_ap, star_ap]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply, psi_ap, map_mul, map_inv₀, hs, complexEmbedding_star₂]
    simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
    rw [sq, sp, one_mul]
  central := inferInstanceAs (Algebra.IsCentral E (Matrix (Fin (n + 1)) (Fin (n + 1)) E))
  simple := inferInstanceAs (IsSimpleRing (Matrix (Fin (n + 1)) (Fin (n + 1)) E))
  dim := by
    show Module.finrank E (Matrix (Fin (n + 1)) (Fin (n + 1)) E) = _
    simp [Module.finrank_matrix, sq]
end UnitaryTraceFormula.HermitianFormFrame
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HermitianFormFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {d : DiagonalHermitianEntries E n}

variable (d) in
def MTd (R : Type) [CommRing R] [Algebra E R] : R ⊗[E] TwistedInvolutionMatrixAlgebra d ≃ₐ[R] Matrix (Fin (n + 1)) (Fin (n + 1)) R := TensorMatrixEquiv E (n + 1) R
theorem twistedMatrixBaseChange_tmul (R : Type) [CommRing R] [Algebra E R] (a : R) (b : TwistedInvolutionMatrixAlgebra d) :
    MTd d R (a ⊗ₜ b) = a • b.m.map (algebraMap E R) := by
  show (matrixEquivTensor (Fin (n + 1)) E R).symm (a ⊗ₜ b.m) = _
  rw [matrixEquivTensor_apply_symm]
variable (d) in
def alB : TwistedInvolutionMatrixAlgebra d ≃ₐ[E] Matrix (Fin (n + 1)) (Fin (n + 1)) E := AlgEquiv.refl
theorem twistedMatrixBaseChange_eq (R : Type) [CommRing R] [Algebra E R] (t : R ⊗[E] TwistedInvolutionMatrixAlgebra d) : MTd d R t = MatrixLatticeDatum.BaseChangeMatrixAlgHom (alB d) R t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b => rw [twistedMatrixBaseChange_tmul, MatrixLatticeDatum.Ph_tmul_eq_smul_map]; rfl
theorem twistedMatrixBaseChange_star (t : FiniteAdelicAlgebra E (TwistedInvolutionMatrixAlgebra d)) : MTd d (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star t) =
    (DiagonalFormInverse d).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) * (MTd d (AutomorphicRepresentationsGL.FiniteAdeles₄ E) t)ᴴ * (DiagonalFormMatrix d).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
  | tmul a b =>
    rw [TensorProduct.star_tmul, twistedMatrixBaseChange_tmul, twistedMatrixBaseChange_tmul, star_m]
    ext p q
    simp [DiagonalFormMatrix, DiagonalFormInverse, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply, Matrix.diagonal_map,
      algebraMap_star_comm]
    ring
instance : IsModuleTopology (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (FiniteAdelicAlgebra E (TwistedInvolutionMatrixAlgebra d)) := ⟨rfl⟩
def cjT {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (g : G) : G ≃ₜ* G where
  toMulEquiv := MulAut.conj g
  continuous_toFun := by
    show Continuous fun x => g * x * g⁻¹
    fun_prop
  continuous_invFun := by
    show Continuous fun x => g⁻¹ * x * g
    fun_prop
variable (d) in
def eX (X : SimpleTraceFormula.GF E (n + 1)) : FiniteAdelicUnits₃ E (TwistedInvolutionMatrixAlgebra d) ≃ₜ* SimpleTraceFormula.GF E (n + 1) := (MatrixAlgebraFrames.hU (MTd d (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).trans (cjT X)
theorem eX_val (X : SimpleTraceFormula.GF E (n + 1)) (x : FiniteAdelicUnits₃ E (TwistedInvolutionMatrixAlgebra d)) : (eX d X x).val = X.val * MTd d (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val * (X⁻¹).val := rfl
variable (d) in
def DiagonalFormUnit : GL (Fin (n + 1)) E := ⟨DiagonalFormMatrix d, DiagonalFormInverse d, Dg_mul_Di_eq_one d, Di_mul_Dg_eq_one d⟩
theorem eX_star (X : SimpleTraceFormula.GF E (n + 1)) (hX : X.valᴴ * X.val = (DiagonalFormMatrix d).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) (x : FiniteAdelicUnits₃ E (TwistedInvolutionMatrixAlgebra d)) :
    eX d X (star x) = star (eX d X x) := by
  refine Units.ext ?_
  have h1 : (DiagonalFormMatrix d).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) * (DiagonalFormInverse d).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = 1 := by
    rw [← Matrix.map_mul, Dg_mul_Di_eq_one, Matrix.map_one _ (map_zero _) (map_one _)]
  set Y := (X⁻¹).val with hY
  have xy : X.val * Y = 1 := by rw [hY, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have yx : Y * X.val = 1 := by rw [hY, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hi : (DiagonalFormInverse d).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = Y * Yᴴ := by
    have e : ((DiagonalFormMatrix d).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) * (Y * Yᴴ) = 1 := by
      rw [← hX, Matrix.mul_assoc, ← Matrix.mul_assoc X.val, xy, Matrix.one_mul, ← Matrix.conjTranspose_mul, yx,
        Matrix.conjTranspose_one]
    have e' : (DiagonalFormInverse d).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) * (DiagonalFormMatrix d).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = 1 := by
      rw [← Matrix.map_mul, Di_mul_Dg_eq_one, Matrix.map_one _ (map_zero _) (map_one _)]
    calc _ = (DiagonalFormInverse d).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) * (((DiagonalFormMatrix d).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) * (Y * Yᴴ)) := by rw [e, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, e', Matrix.one_mul]
  show (eX d X (star x)).val = star (eX d X x).val
  rw [eX_val, eX_val, Matrix.star_eq_conjTranspose, show (star x).val = star x.val from rfl, twistedMatrixBaseChange_star, hi, ← hX, ← hY]
  set M := MTd d (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val
  simp only [Matrix.conjTranspose_mul]
  calc X.val * (Y * Yᴴ * Mᴴ * (X.valᴴ * X.val)) * Y = (X.val * Y) * (Yᴴ * (Mᴴ * X.valᴴ)) * (X.val * Y) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [xy, Matrix.one_mul, Matrix.mul_one]
section frame
variable (r : AutomorphicRepresentationsGL.CP E → Fin (n + 1) → ℝ) (hr : ∀ i j, 0 < r i j) (s : AutomorphicRepresentationsGL.CP E → Fin (n + 1) → ℤˣ)
  (hs : ∀ i j, AutomorphicRepresentationsGL.coE i (d.1 j) = ((s i j : ℤ) : ℂ) * (r i j : ℂ) ^ 2)
def giG (i : AutomorphicRepresentationsGL.CP E) : GL (Fin (n + 1)) ℂ := ⟨ArchimedeanDiagonalMatrix r i, InverseArchimedeanDiagonal r i, archimedeanDiagonalMatrix_mul_inverse r hr i, Gn_mul_Gm_eq_one r hr i⟩
def mf (X : SimpleTraceFormula.GF E (n + 1)) (hX : X.valᴴ * X.val = (DiagonalFormMatrix d).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) : HermitianMatrixFrame (arc r hr s hs) where
  α := alB d
  D := DiagonalFormUnit d
  x₀ := X
  e := eX d X
  gi := giG r hr
  herm := conjTranspose_Dg d
  adj b := by
    show DiagonalFormInverse d * (b.m)ᴴ * DiagonalFormMatrix d = DiagonalFormInverse d * (b.m)ᴴ * DiagonalFormMatrix d
    rfl
  nrm := hX
  e_val x := by rw [eX_val, twistedMatrixBaseChange_eq]
  e_star := eX_star X hX
  arc i b := rfl
  sgn := fun (i : AutomorphicRepresentationsGL.CP E) => by
    show (ArchimedeanDiagonalMatrix r i)ᴴ * (arc r hr s hs).S i * ArchimedeanDiagonalMatrix r i = (DiagonalFormMatrix d).map (AutomorphicRepresentationsGL.coE i)
    simp only [ArchimedeanDiagonalMatrix, DiagonalFormMatrix, Arc.S, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [Matrix.diagonal_map (map_zero _)]
    congr 1
    funext j
    show star (r i j : ℂ) * ((s i j : ℤ) : ℂ) * (r i j : ℂ) = AutomorphicRepresentationsGL.coE i (d.1 j)
    rw [hs]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
end frame
end UnitaryTraceFormula.HermitianFormFrame
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HermitianFormFrame
section gen
variable {R : Type} [CommRing R] [StarRing R] {m : ℕ}
def yM (a β : R) : Matrix (Fin 2) (Fin 2) R := !![a, β; -star β, a]
theorem conjTranspose_yM_mul_self {a : R} (ha : star a = a) (β : R) : (yM a β)ᴴ * yM a β = Matrix.diagonal fun _ => a * a + star β * β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [yM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, ha, Matrix.diagonal_apply] <;> ring
def RepeatedBlockMatrix (m : ℕ) (a β : R) : Matrix (Unit ⊕ Fin 2 × Fin m) (Unit ⊕ Fin 2 × Fin m) R :=
  Matrix.fromBlocks 1 0 0 (Matrix.blockDiagonal fun _ => yM a β)
theorem conjTranspose_XM_mul_self {a : R} (ha : star a = a) (β : R) : (RepeatedBlockMatrix m a β)ᴴ * RepeatedBlockMatrix m a β =
    Matrix.diagonal (Sum.elim (fun _ => 1) fun _ => a * a + star β * β) := by
  rw [RepeatedBlockMatrix, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_diagonal]
  simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.blockDiagonal_conjTranspose]
  rw [← Matrix.blockDiagonal_mul]
  simp only [conjTranspose_yM_mul_self ha, Matrix.blockDiagonal_diagonal, Matrix.diagonal_one]
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem ex_X {n m : ℕ} (hU : UnitaryLift.Unr E) (e : Fin (n + 1) ≃ Unit ⊕ Fin 2 × Fin m) (d : DiagonalHermitianEntries E n) (c : E) (hc : star c = c)
    (hd : ∀ j, d.1 j = Sum.elim (fun _ => 1) (fun _ => c) (e j)) :
    ∃ X : SimpleTraceFormula.GF E (n + 1), X.valᴴ * X.val = (DiagonalFormMatrix d).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
  obtain ⟨ε, hε⟩ := ex_eps hU
  let f := algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
  let a : E := (c + 1) / 2
  let t : E := (c - 1) / 2
  have ha : star (f a) = f a := by
    rw [← algebraMap_star_comm]
    simp [a, hc]
    rfl
  have ht : star (f t) = f t := by
    rw [← algebraMap_star_comm]
    simp [t, hc]
    rfl
  have hC : f a * f a + star (f t * ε) * (f t * ε) = f c := by
    rw [star_mul', ht, mul_mul_mul_comm, hε, ← map_mul, ← map_mul, mul_neg, mul_one, ← map_neg, ← map_add]
    congr 1
    simp only [a, t]
    ring
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := (RepeatedBlockMatrix m (f a) (f t * ε)).submatrix e e
  have hM : Mᴴ * M = (DiagonalFormMatrix d).map f := by
    simp only [M]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_XM_mul_self ha, hC, Matrix.submatrix_diagonal_equiv, DiagonalFormMatrix,
      Matrix.diagonal_map (map_zero _)]
    congr 1
    funext j
    simp only [Function.comp, hd]
    cases e j <;> simp
  have hDi : (DiagonalFormInverse d).map f * (DiagonalFormMatrix d).map f = 1 := by
    rw [← Matrix.map_mul, Di_mul_Dg_eq_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have l : ((DiagonalFormInverse d).map f * Mᴴ) * M = 1 := by rw [Matrix.mul_assoc, hM, hDi]
  exact ⟨⟨M, (DiagonalFormInverse d).map f * Mᴴ, mul_eq_one_comm.1 l, l⟩, hM⟩
end UnitaryTraceFormula.HermitianFormFrame
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
open HermitianFormFrame in
theorem fRM : AnisotropicFrameExistence := by
  intro _ E _ _ _ hU hcard b hb hb0
  obtain ⟨i₀, i₁, h01⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card (AutomorphicRepresentationsGL.CP E) by omega)
  obtain ⟨c, hc, c0, ρ, hρ, hn, hp⟩ := ex_c i₀
  obtain ⟨m, rfl⟩ := hb
  obtain ⟨e⟩ : Nonempty (Fin (m + m + 1) ≃ Unit ⊕ Fin 2 × Fin m) := ⟨Fintype.equivOfCardEq (by simp; omega)⟩
  let d : DiagonalHermitianEntries E (m + m) := ⟨fun j => Sum.elim (fun _ => 1) (fun _ => c) (e j), fun j => by
    beta_reduce; generalize e j = z; cases z <;> simp [hc], fun j => by
    beta_reduce; generalize e j = z; cases z <;> simp [c0]⟩
  have ρ0 : ∀ i, 0 < |ρ i| := fun i => abs_pos.2 (by
    by_cases h : i = i₀
    · rw [h]; exact hn.ne
    · exact (hp i h).ne')
  let r : AutomorphicRepresentationsGL.CP E → Fin (m + m + 1) → ℝ := fun i j => Sum.elim (fun _ => 1) (fun _ => √|ρ i|) (e j)
  have hr : ∀ i j, 0 < r i j := fun i j => by
    simp only [r]
    generalize e j = z; cases z
    · simp
    · simpa using ρ0 i
  let s : AutomorphicRepresentationsGL.CP E → Fin (m + m + 1) → ℤˣ := fun i j => if i = i₀ ∧ (e j).isRight then -1 else 1
  have hs : ∀ i j, AutomorphicRepresentationsGL.coE i (d.1 j) = ((s i j : ℤ) : ℂ) * (r i j : ℂ) ^ 2 := fun i j => by
    simp only [d, r, s]
    generalize e j = z
    cases z with
    | inl u => simp
    | inr u =>
      simp only [Sum.elim_inr, Sum.isRight_inr, and_true, hρ]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _)]
      by_cases h : i = i₀
      · subst h
        simp [abs_of_neg hn]
      · simp [h, abs_of_pos (hp i h)]
  obtain ⟨X, hX⟩ := ex_X hU e d c hc fun _ => rfl
  refine ⟨TwistedInvolutionMatrixAlgebra d, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, arc r hr s hs,
    mf r hr s hs X hX, fun i => (congrArg InfinitePlace.embedding (InfinitePlace.mk_embedding (Subtype.val (p := _) i))).symm,
    i₀, ?_, ⟨i₁, h01.symm⟩, fun i hi p => ?_⟩
  · show (Finset.univ.filter fun a => s i₀ a = 1).card = 1
    rw [Finset.card_eq_one]
    refine ⟨e.symm (Sum.inl ()), Finset.ext fun a => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, s]
    rw [Equiv.eq_symm_apply]
    generalize e a = z
    cases z with
    | inl u => simp
    | inr u => simp [Units.ext_iff]
  · show s i p = 1
    simp only [s]
    rw [if_neg fun h => hi h.1]
end UnitaryTraceFormula
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicComparison (Rp GLv)
open IrreducibleMatrixFiniteField
theorem cAR : SupercuspidalForcingCharacters := by
  intro hOS E _ _ w N p k₀ hN hpp hw
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨mK, -, -, -, -, hKm, -⟩ := hOS E w N
  have hp : ‖(p : Fv E w)‖ < 1 := by simpa using (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := w) (p : 𝓞 E)).2 hw
  have p0 : (p : Fv E w) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  set r := ‖(p : Fv E w)‖ with hr
  have r0 : 0 < r := norm_pos_iff.2 p0
  have qi0 : 0 < (SymplecticTransfer.qv w)⁻¹ := SymplecticTransfer.inv_residueCard_pos₂ w
  have qi1 : (SymplecticTransfer.qv w)⁻¹ < 1 := SymplecticTransfer.inv_residueCard_lt_one₂ w
  have rq : r ≤ (SymplecticTransfer.qv w)⁻¹ := (SymplecticTransfer.norm_lt_one_iff _).1 hp
  let k := k₀ + 2
  let P : Fv E w := (p : Fv E w) ^ k
  have P0 : P ≠ 0 := pow_ne_zero _ p0
  have nP : ‖P‖ = r ^ k := norm_pow _ _
  have nP0 : 0 < ‖P‖ := norm_pos_iff.2 P0
  have nP1 : ‖P‖ < 1 := by rw [nP]; exact pow_lt_one₀ r0.le hp (by omega)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ‖P‖ = (SymplecticTransfer.qv w)⁻¹ ^ m := by
    obtain ⟨j, hj⟩ := SymplecticTransfer.exists_norm_zpow P0
    have j0 : j ≤ 0 := by
      by_contra c
      have : 1 ≤ SymplecticTransfer.qv w ^ j := one_le_zpow₀ (SymplecticTransfer.one_lt_residueCard₇ w).le (by omega)
      linarith
    refine ⟨(-j).toNat, ?_⟩
    rw [hj, inv_pow, ← zpow_natCast, ← _root_.zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
  have Pk : ‖P‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ k₀ := by
    rw [nP]
    calc r ^ k ≤ ((SymplecticTransfer.qv w)⁻¹) ^ k := pow_le_pow_left₀ r0.le rq _
      _ ≤ (SymplecticTransfer.qv w)⁻¹ ^ k₀ := pow_le_pow_of_le_one qi0.le qi1.le (by omega)
  have hUm : ∀ g, g ∈ PrincipalCongruenceSubgroup₆ w N m ↔ g ∈ Kw w N ∧ Bd (g.val - 1) ‖P‖ := fun g => by
    rw [hm]; exact (hKm m).2.2.1 g
  have hU2 : ∀ g, g ∈ PrincipalCongruenceSubgroup₆ w N (m + m) ↔ g ∈ Kw w N ∧ Bd (g.val - 1) (‖P‖ * ‖P‖) := fun g => by
    rw [hm, ← pow_add]; exact (hKm (m + m)).2.2.1 g
  obtain ⟨Z, hZ, hZs⟩ := ex_Z w N hN
  have hZ' : Bd Z 1 := hZ
  obtain ⟨s, sadd, s0, s1⟩ := ex_s w p k (by omega) hp
  have s0' : ∀ x, ‖x‖ ≤ ‖P‖ → s x = 0 := fun x hx => s0 x (by rw [← hr, ← nP]; exact hx)
  obtain ⟨χ, hχ⟩ := ex_chi (PrincipalCongruenceSubgroup₆ w N m) hZ' P0 nP1.le (fun g hg => ((hUm g).1 hg).2) sadd s0'
  have key : ∀ (c b : Fin N), c < b → ∀ x : GLv (Fin N) w, ∃ u ∈ SymplecticTransfer.unipotentRadicalGL (fun a : Fin N => if a ≤ c then (1 : ℤ) else 0) (Fv E w),
      ∃ h2 : x * u * x⁻¹ ∈ PrincipalCongruenceSubgroup₆ w N m, χ ⟨_, h2⟩ = Multiplicative.ofAdd 1 := by
    intro c b hc x
    obtain ⟨n, μ, κ, hκ, hn, e⟩ := SymplecticTransfer.iwasawa_GL x⁻¹
    obtain ⟨hB, hBi⟩ := upper_mul_torus_and_inv n hn μ
    set B := n * SymplecticTransfer.tμ N w μ with hBd
    have hκi : κ⁻¹ ∈ Kw w N := inv_mem hκ
    have iK : SymplecticTransfer.IsIntegralMatrix₃ w κ.val := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hκ).1
    have iKi : SymplecticTransfer.IsIntegralMatrix₃ w (κ⁻¹).val := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hκi).1
    obtain ⟨i, j, hi, hj, ht⟩ := hZs κ.val (κ⁻¹).val iK iKi (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) c b hc
    have hij : i ≠ j := (hi.trans_lt hj).ne
    set t₀ := (κ.val * Z * (κ⁻¹).val) j i with ht₀
    have t0 : t₀ ≠ 0 := fun c => by rw [c, norm_zero] at ht; exact zero_ne_one ht
    let τ : Fv E w := P * t₀⁻¹
    have nτ : ‖τ‖ = ‖P‖ := by rw [norm_mul, norm_inv, ht, inv_one, mul_one]
    have sq : Matrix.single i j τ * Matrix.single i j τ = 0 := by
      rw [Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
    let G : GLv (Fin N) w := ⟨1 + Matrix.single i j τ, 1 - Matrix.single i j τ, by noncomm_ring [sq], by noncomm_ring [sq]⟩
    have hG : G.val = 1 + Matrix.single i j τ := rfl
    have hGi : (G⁻¹).val = 1 - Matrix.single i j τ := rfl
    have bE : Bd (Matrix.single i j τ) ‖P‖ := fun a b => by
      rw [Matrix.single_apply]
      split_ifs
      · exact nτ.le
      · simp
    have b1 : ∀ a b, ‖(1 : Matrix (Fin N) (Fin N) (Fv E w)) a b‖ ≤ 1 := fun a b => by
      rw [Matrix.one_apply]; split_ifs <;> simp
    have hGK : G ∈ Kw w N := Subgroup.subset_closure ⟨fun a b => by
        rw [hG, Matrix.add_apply]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (b1 a b) ((bE a b).trans nP1.le)), fun a b => by
        rw [hGi, Matrix.sub_apply, sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (b1 a b) (by rw [norm_neg]; exact (bE a b).trans nP1.le))⟩
    have hGm : G ∈ PrincipalCongruenceSubgroup₆ w N m := (hUm G).2 ⟨hGK, by rw [hG, add_sub_cancel_left]; exact bE⟩
    refine ⟨B * G * B⁻¹, rad_mem B G hB hBi hi hj τ hG, ?_⟩
    have hx : x = κ⁻¹ * B⁻¹ := by
      have := congrArg (·⁻¹) e
      simpa [_root_.mul_inv_rev] using this
    have conj : x * (B * G * B⁻¹) * x⁻¹ = κ⁻¹ * G * κ⁻¹⁻¹ := by rw [e, hx]; group
    have h2 : x * (B * G * B⁻¹) * x⁻¹ ∈ PrincipalCongruenceSubgroup₆ w N m := conj ▸ (hKm m).2.2.2 κ⁻¹ hκi G hGm
    refine ⟨h2, ?_⟩
    rw [hχ]
    have e5 : ∀ M : Matrix (Fin N) (Fin N) (Fv E w), (M * Matrix.single i j τ).trace = M j i * τ := fun M => by
      simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]
    have e6 : tau Z P (x * (B * G * B⁻¹) * x⁻¹).val = 1 := by
      have e3 : (κ⁻¹ * G * κ⁻¹⁻¹).val - 1 = (κ⁻¹).val * Matrix.single i j τ * κ.val := by
        rw [inv_inv, Units.val_mul, Units.val_mul, hG, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, add_sub_cancel_left]
      have e4 : (Z * ((κ⁻¹).val * Matrix.single i j τ * κ.val)).trace = ((κ.val * Z * (κ⁻¹).val) * Matrix.single i j τ).trace := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [conj, tau, e3, Matrix.mul_smul, Matrix.trace_smul, e4, e5, ← ht₀, smul_eq_mul]
      simp only [τ]
      field_simp
    change Multiplicative.ofAdd (s (tau Z P (x * (B * G * B⁻¹) * x⁻¹).val)) = _
    rw [e6, s1]
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  refine ⟨PrincipalCongruenceSubgroup₆ w N m, k, χ, by omega, ?_, (hKm m).1, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨h1, h2⟩ := (hUm g).1 hg
    exact ((hKm k₀).2.2.1 g).2 ⟨h1, fun i j => (h2 i j).trans Pk⟩
  · refine Subgroup.isOpen_mono ?_ (hKm (m + m)).1
    intro g hg
    obtain ⟨h1, h2⟩ := (hU2 g).1 hg
    have hgm : g ∈ PrincipalCongruenceSubgroup₆ w N m := (hUm g).2 ⟨h1, fun i j => (h2 i j).trans (mul_le_of_le_one_left nP0.le nP1.le)⟩
    refine ⟨⟨g, hgm⟩, ?_, rfl⟩
    change χ ⟨g, hgm⟩ = 1
    rw [hχ]
    change Multiplicative.ofAdd (s (tau Z P g.val)) = 1
    rw [s0' _ (tau_le hZ' P0 nP0.le h2)]
    rfl
  · intro u hu ho
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 ho
    have hb : Bd (u.val - 1) (r ^ 2) := fun i j => (((hUm u).1 hu).2 i j).trans (by
      rw [nP]; exact pow_le_pow_of_le_one r0.le hp.le (by omega))
    refine Units.ext (no_tors hpp hp hb hn ?_)
    have := congrArg Units.val h
    simpa using this
  · rintro ψ hψ ρ hg ⟨y, y0, hy⟩
    refine ⟨hN, hg, fun c ⟨b, hc⟩ w' => ?_⟩
    refine Submodule.span_le.2 ?_ ((SimpleTraceFormula.SimpleSupercuspidal.NormalisedCharacterType.span_top hg.2 y0).ge (Submodule.mem_top (x := w')))
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu, h2, h3⟩ := key c b hc x⁻¹
    have hne : ((ψ (χ ⟨_, h2⟩) : ℂˣ) : ℂ) ≠ 1 := by
      rw [h3]; intro c; exact psi_one ψ hψ (Units.ext c)
    refine (Submodule.smul_mem_iff _ (sub_ne_zero.2 hne)).1 (Submodule.subset_span ⟨u, hu, ρ.π x y, ?_⟩)
    rw [sub_smul, one_smul, ← map_smul, ← hy ⟨_, h2⟩, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    congr 3; group
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory
open UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
theorem CocompactUnitaryLattice.coc' {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N) (hN : 0 < N) {i₀ : A.I} (hs₀ : ∀ p, A.sg i₀ p = 1) :
    ∃ Q : Set (A.ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E 𝔅), IsCompact Q ∧ ∀ x : A.ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E 𝔅, ∃ (γ : UnitarySubgroupOfUnits 𝔅) (y : A.ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E 𝔅), y ∈ Q ∧
      (∀ i, (x.1 i).1 = A.gl i γ.1 * (y.1 i).1) ∧ x.2 = rationalUnitaryInclusion γ * y.2 := by
  let _ : Algebra ℚ 𝔅 := Algebra.compHom 𝔅 (algebraMap ℚ E)
  have : IsScalarTower ℚ E 𝔅 := IsScalarTower.of_algebraMap_eq' rfl
  have := A.simple
  have : Nontrivial 𝔅 := inferInstance
  have : Nonempty (Fin (Module.finrank ℚ E) × Fin (Module.finrank E 𝔅)) :=
    ⟨⟨0, Module.finrank_pos⟩, ⟨0, Module.finrank_pos⟩⟩
  exact CocompactUnitaryLattice.exists_isCompact_cocompact_unitary A hs₀ hN CocompactUnitaryLattice.bb (CocompactUnitaryLattice.Th_inj A hN) (CocompactUnitaryLattice.dim_eq A)
theorem cOC : AnisotropicCocompactness := by
  intro _ E _ _ _ N 𝔅 _ _ _ _ _ A q hN ⟨i₀, hs₀⟩
  exact CocompactUnitaryLattice.coc' A hN hs₀
end UnitaryTraceFormula
end
end
section
open scoped NumberField Classical ComplexConjugate
open NumberField IsDedekindDomain Filter Topology WithZero Polynomial
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (IdeleGroup₃ FiniteAdeles₄ CP RP principalIdele₂ coE localIdeleEmbedding₂ IntegralFiniteAdeleUnits Uf uC Hecke Cusp)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
open UnramifiedReciprocity CMHeckeCharacter
theorem mU2 : CharactersUnramifiedAtPlaces := by
  intro E _ _ _ hU T
  obtain ⟨v₀, hv, hT⟩ := ex_split' (T ∪ T.image (AutomorphyLiftingStatement.conjPlace E))
  obtain ⟨μ, m, u⟩ := exists_mu' hU hv
  refine ⟨μ, {v₀, AutomorphyLiftingStatement.conjPlace E v₀}, m, fun w hw x hx => u w (fun e => hw ?_) (fun e => hw ?_) x hx, ?_⟩
  · simp [e]
  · simp [e, AutomorphyLiftingStatement.cPl_cPl]
  · refine Finset.disjoint_left.2 fun w hw hwT => ?_
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hT (Finset.mem_union_left _ hwT)
    · obtain rfl := Finset.mem_singleton.1 hw
      exact hT (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hwT, AutomorphyLiftingStatement.cPl_cPl _⟩))
theorem eXC : ExistsHeckeCharacter := by
  intro E _ _ hU T a ha
  obtain ⟨v₀, hv, hT⟩ := ex_split' (T ∪ T.image (AutomorphyLiftingStatement.conjPlace E))
  obtain ⟨ε, h0, x, key, hy⟩ := sep hv
  let a₀ : (E →+* ℂ) → ℤ := fun τ => a τ 0
  let b : CP E → ℤ := fun i => a₀ i.1.embedding
  have ea : (fun τ (_ : Fin 1) => a₀ τ) = a := funext fun τ => funext fun i => by rw [Subsingleton.elim i 0]
  have ha₀ : ∀ τ, a₀ (AutomorphicRepresentationsGL.conjugation₂ τ) = -a₀ τ := fun τ => ha τ 0
  obtain ⟨κ, κU, κn, κr⟩ := ex_kap key (MonoidHom.comp (tH b) (MonoidHom.comp (fI E) (principalIdele₂ E))) (fun q => norm_tH _ _) (fun q h => by
    show tH b (fI E (principalIdele₂ E q)) = 1
    rw [show fI E (principalIdele₂ E q) = 1 by rw [divIdeleConj_apply, ideleConj_principal₂, h, div_self'], map_one])
  obtain ⟨κ', κ'H, κ'n, κ'y⟩ := ex_ne _ hy
  have κc := cont_of_open κ _ (isOpen_deepLevelSubgroup v₀ h0) κU
  have κ'c := cont_of_open κ' _ (isOpen_deepLevelSubgroup v₀ h0) fun u hu => κ'H u (Subgroup.mem_sup_right hu)
  have κ'r : ∀ q, κ' (fI E (principalIdele₂ E q)) = 1 := fun q => κ'H _ (Subgroup.mem_sup_left ⟨q, rfl⟩)
  have c1 : Continuous (tH b * κ) := (tH_cont b).mul κc
  have c2 : Continuous (tH b * κ * κ') := c1.mul κ'c
  have r1 : ∀ q, (tH b * κ) (fI E (principalIdele₂ E q)) = 1 := fun q => by
    show tH b _ * κ _ = 1
    rw [κr]
    exact mul_inv_cancel _
  have r2 : ∀ q, (tH b * κ * κ') (fI E (principalIdele₂ E q)) = 1 := fun q => by
    show (tH b * κ) _ * κ' _ = 1
    rw [r1, κ'r, one_mul]
  have n1 : ∀ x, ‖(((tH b * κ) x : ℂˣ) : ℂ)‖ = 1 := fun x => by
    show ‖((tH b x * κ x : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_mul, norm_mul, norm_tH, κn, one_mul]
  have n2 : ∀ x, ‖(((tH b * κ * κ') x : ℂˣ) : ℂ)‖ = 1 := fun x => by
    show ‖(((tH b * κ) x * κ' x : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_mul, norm_mul, n1, κ'n, one_mul]
  have i1 : ∀ (i : CP E) (z : ℂˣ), (tH b * κ) (fI E ((1, Pi.mulSingle i z), 1)) = (uC z / z) ^ a₀ i.1.embedding := fun i z => by
    show tH b _ * κ _ = _
    rw [κU _ (fI_mem_UU_of_snd_eq_one rfl h0), mul_one, tH_fin]
  have i2 : ∀ (i : CP E) (z : ℂˣ), (tH b * κ * κ') (fI E ((1, Pi.mulSingle i z), 1)) = (uC z / z) ^ a₀ i.1.embedding := fun i z => by
    show (tH b * κ) _ * κ' _ = _
    rw [κ'H _ (Subgroup.mem_sup_right (fI_mem_UU_of_snd_eq_one rfl h0)), mul_one, i1]
  have u1 : ∀ (w : AdelicSymplecticBasics.Pl E) (y : (Fv E w)ˣ), fI E (localIdeleEmbedding₂ w y) ∈ DeepLevelSubgroup v₀ h0 → (hk _ c1 r1).loc w y = 1 := fun w y m =>
    loc_eq_one_of_divIdeleConj_localIdele _ c1 r1 y (by
      show tH b _ * κ _ = 1
      rw [infinityTypeChar_divIdeleConj_localIdele, κU _ m, one_mul])
  have u2 : ∀ (w : AdelicSymplecticBasics.Pl E) (y : (Fv E w)ˣ), fI E (localIdeleEmbedding₂ w y) ∈ DeepLevelSubgroup v₀ h0 → (hk _ c2 r2).loc w y = 1 := fun w y m =>
    loc_eq_one_of_divIdeleConj_localIdele _ c2 r2 y (by
      show (tH b * κ) _ * κ' _ = 1
      rw [κ'H _ (Subgroup.mem_sup_right m), mul_one]
      show tH b _ * κ _ = 1
      rw [infinityTypeChar_divIdeleConj_localIdele, κU _ m, one_mul])
  have wT : ∀ w ∈ T, ∀ y : (Fv E w)ˣ, ‖y.val‖ = 1 → fI E (localIdeleEmbedding₂ w y) ∈ DeepLevelSubgroup v₀ h0 := fun w hw y hy' =>
    fI_jI_mem_UU_of_norm_eq_one h0 (fun e : v₀ = w => hT (by rw [e]; exact Finset.mem_union_left _ hw))
      (fun e : v₀ = AutomorphyLiftingStatement.conjPlace E w => hT (by rw [e]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))) y hy'
  have C1 := coh _ c1 r1 a₀ ha₀ n1 i1
  have C2 := coh _ c2 r2 a₀ ha₀ n2 i2
  rw [ea] at C1 C2
  refine ⟨(hk _ c1 r1).cusp, (hk _ c2 r2).cusp, fun e => κ'y ?_, C1, C2, fun w h => ?_, fun w h => ?_, fun w hw => ⟨?_, ?_⟩⟩
  · have e1 := DFunLike.congr_fun (congrArg Hecke.χ (Hecke.cusp_inj e)) (localIdeleEmbedding₂ v₀ x)
    have e2 : (tH b * κ) (fI E (localIdeleEmbedding₂ v₀ x)) = (tH b * κ) (fI E (localIdeleEmbedding₂ v₀ x)) * κ' (fI E (localIdeleEmbedding₂ v₀ x)) := e1
    exact (mul_eq_left.1 e2.symm)
  · exact LocalCoefficients.Lift.sph_of fun y _ => u1 w y (fI_jI_mem_UU_of_cPl_eq_self h0 hv h y)
  · exact LocalCoefficients.Lift.sph_of fun y _ => u2 w y (fI_jI_mem_UU_of_cPl_eq_self h0 hv h y)
  · exact LocalCoefficients.Lift.sph_of fun y hy' => u1 w y (wT w hw y hy')
  · exact LocalCoefficients.Lift.sph_of fun y hy' => u2 w y (wT w hw y hy')
theorem galoisAlgebraicCharacter_holds : GaloisAlgebraicCharacter := by
  intro k _ _ p _ ι χ m m' h
  let a : (k →+* ℂ) → ℤ := AutomorphicRepresentationsGL.embeddingCases (fun _ => 0) (fun i => -m i) (fun i => -m' i)
  have al : LocalCoefficients.Alg χ a := LocalCoefficients.Gal.alg_of_loc (fun w => isEmptyElim w) fun w z => by
    have e1 : a w.1.embedding = -m w := AutomorphicRepresentationsGL.embeddingCases_complex _ _ _ w
    have e2 : a (ComplexEmbedding.conjugate w.1.embedding) = -m' w := AutomorphicRepresentationsGL.embeddingCases_conj _ _ _ w
    rw [e1, e2, neg_neg, neg_neg]
    exact (h w z)
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar χ a al ι
  refine ⟨PolarisedDeformation.c1 ν, TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => hν.ch, fun w v hw hu => ?_⟩
  refine frob_w ι ν hν.rc v.max (fun c => hw ?_) v.ov hu
  show (p : 𝓞 k) ∈ w.asIdeal
  rw [v.ov, Ideal.mem_comap]
  simpa using c
end UnitaryTraceFormula
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (IdeleGroup₃ FiniteAdeles₄ ev principalIdele₂ localIdeleEmbedding₂ IntegralFiniteAdeleUnits Uf)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity
namespace ResiduallyMultiplicityFree
section loc
variable {K : Type} [NormedField K] [IsUltrametricDist K]
theorem norm_sub_le_max_norm₇ (a b : K) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _
theorem nat_norm_one {p n : ℕ} (hp : p.Prime) (h : ‖(p : K)‖ < 1) (hn : ¬ p ∣ n) : ‖(n : K)‖ = 1 := by
  have co : IsCoprime (n : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn).symm
  obtain ⟨a, b, e⟩ := co
  have e' : (a : K) * n + b * p = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → K) e
  have hle : ‖(n : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K n
  by_contra hne
  have hlt : ‖(n : K)‖ < 1 := lt_of_le_of_ne hle hne
  have : ‖(1 : K)‖ < 1 := by
    rw [← e']
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K a)) hlt
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K b)) h
  simp at this
variable (K) in
def ClosedUnitBallSubring₁₃ : Subring K where
  carrier := {a | ‖a‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    show ‖a * b‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' ha hb := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by
    show ‖-a‖ ≤ 1
    rw [norm_neg]; exact ha
theorem frob {p : ℕ} (hp : p.Prime) {d : K} (hd : ‖d‖ ≤ 1) :
    ∃ r : K, ‖r‖ ≤ 1 ∧ (1 + d) ^ p = 1 + d ^ p + p * d * r := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp (1 : ClosedUnitBallSubring₁₃ K) ⟨d, hd⟩
  refine ⟨r.1, r.2, ?_⟩
  have := congrArg (Subring.subtype (ClosedUnitBallSubring₁₃ K)) e
  simpa using this
theorem add_pow_near {π : K} (h : ‖π‖ ≤ 1) (n : ℕ) : ‖(1 + π) ^ n - 1 - n * π‖ ≤ ‖π‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (1 + π) ^ (n + 1) - 1 - ((n + 1 : ℕ) : K) * π = (1 + π) * ((1 + π) ^ n - 1 - n * π) + n * π ^ 2 := by
      push_cast; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      have : ‖1 + π‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) h)
      exact (mul_le_of_le_one_left (norm_nonneg _) this).trans ih
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one K n)
theorem loc_key {p n : ℕ} (hp : p.Prime) (hpn : ‖(p : K)‖ < 1) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {π : K}
    (hπ : ‖π‖ = ρ) (disc : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ρ) (hn : ¬ p ∣ n) {u s : K} (hu : ‖u - 1‖ < ρ ^ 2)
    (hs : ‖s‖ = 1) : (1 + π) ^ n ≠ u * s ^ p := by
  intro e
  have r2 : ρ ^ 2 < ρ := by nlinarith
  have nn : ‖(n : K)‖ = 1 := nat_norm_one hp hpn hn
  have A : ‖(1 + π) ^ n - 1‖ = ρ := by
    have t := add_pow_near (π := π) (by rw [hπ]; exact h1.le) n
    rw [hπ] at t
    have e1 : (1 + π) ^ n - 1 = n * π + ((1 + π) ^ n - 1 - n * π) := by ring
    have e2 : ‖(n : K) * π‖ = ρ := by rw [norm_mul, nn, hπ, one_mul]
    rw [e1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [e2]; exact (lt_of_le_of_lt t r2).ne'), e2]
    exact max_eq_left (t.trans r2.le)
  have un : ‖u‖ = 1 := by
    have e1 : u = 1 + (u - 1) := by ring
    rw [e1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by
      rw [norm_one]; exact (by linarith : ‖u - 1‖ < 1).ne'), norm_one]
    exact max_eq_left (by linarith)
  have B : (1 + π) ^ n - 1 = u * (s ^ p - 1) + (u - 1) := by rw [e]; ring
  have C : ‖s ^ p - 1‖ ≤ ρ := by
    have e1 : u * (s ^ p - 1) = ((1 + π) ^ n - 1) - (u - 1) := by rw [B]; ring
    have := congrArg norm e1
    rw [norm_mul, un, one_mul] at this
    rw [this]
    exact (norm_sub_le_max_norm₇ _ _).trans (max_le A.le (by linarith))
  have dn : ‖s - 1‖ ≤ 1 := (norm_sub_le_max_norm₇ _ _).trans (max_le hs.le (by simp))
  obtain ⟨r, rn, re⟩ := frob hp dn
  rw [show 1 + (s - 1) = s by ring] at re
  have pn : ‖(p : K)‖ ≤ ρ := disc _ hpn
  have pr : ‖(p : K) * (s - 1) * r‖ ≤ ρ * ‖s - 1‖ := by
    rw [norm_mul, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) rn).trans (mul_le_mul_of_nonneg_right pn (norm_nonneg _))
  have D : ‖s - 1‖ < 1 := by
    by_contra hc
    have d1 : ‖s - 1‖ = 1 := le_antisymm dn (not_lt.1 hc)
    have e1 : (s - 1) ^ p = (s ^ p - 1) - p * (s - 1) * r := by rw [re]; ring
    have := congrArg norm e1
    rw [norm_pow, d1, one_pow] at this
    have : (1 : ℝ) ≤ ρ := by
      rw [this]
      refine (norm_sub_le_max_norm₇ _ _).trans (max_le C ?_)
      rw [d1, mul_one] at pr
      exact pr
    linarith
  have D' := disc _ D
  have E : ‖s ^ p - 1‖ ≤ ρ ^ 2 := by
    have e1 : s ^ p - 1 = (s - 1) ^ p + p * (s - 1) * r := by rw [re]; ring
    rw [e1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_pow]
      calc ‖s - 1‖ ^ p ≤ ‖s - 1‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) dn hp.two_le
        _ ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) D' 2
    · exact pr.trans (by nlinarith)
  have F : ‖(1 + π) ^ n - 1‖ ≤ ρ ^ 2 := by
    rw [B]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hu.le)
    rw [norm_mul, un, one_mul]
    exact E
  rw [A] at F
  linarith
end loc
section cls
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def PrincipalTimesUnitIdeles₂ (E : Type) [Field E] [NumberField E] : Subgroup (FiniteAdeles₄ E)ˣ :=
  IntegralFiniteAdeleUnits E ⊔ (FiniteAdeleRing.unitEmbedding (𝓞 E) E).range
theorem idele_exp : ∃ h : ℕ, 0 < h ∧ ∀ y : (FiniteAdeles₄ E)ˣ, ∃ a : Eˣ, y ^ h * ((principalIdele₂ E a).2)⁻¹ ∈ IntegralFiniteAdeleUnits E := by
  obtain ⟨X, hX⟩ := ClassFieldsTheory.B.idele_fin' (E := E)
  have fin : Finite ((FiniteAdeles₄ E)ˣ ⧸ PrincipalTimesUnitIdeles₂ E) := by
    refine Finite.of_surjective (fun z : X => ((z.1 : (FiniteAdeles₄ E)ˣ) : (FiniteAdeles₄ E)ˣ ⧸ PrincipalTimesUnitIdeles₂ E)) fun q => ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨z, zX, a, ha⟩ := hX y
    refine ⟨⟨z, zX⟩, QuotientGroup.eq.2 ?_⟩
    have hu : y * (FiniteAdeleRing.unitEmbedding (𝓞 E) E a * z)⁻¹ ∈ IntegralFiniteAdeleUnits E := AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.2 fun v =>
      (UnitaryTraceFormula.UnramifiedReciprocity.norm_one_iff (UnitaryTraceFormula.UnramifiedReciprocity.ne0 _ v)).2 (ha v)
    have : z⁻¹ * y = FiniteAdeleRing.unitEmbedding (𝓞 E) E a * (y * (FiniteAdeleRing.unitEmbedding (𝓞 E) E a * z)⁻¹) := by
      rw [← mul_assoc, ← div_eq_mul_inv, mul_div_mul_left_eq_div, div_eq_inv_mul]
    rw [this]
    exact mul_mem (Subgroup.mem_sup_right ⟨a, rfl⟩) (Subgroup.mem_sup_left hu)
  refine ⟨(PrincipalTimesUnitIdeles₂ E).index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, fun y => ?_⟩
  obtain ⟨u, hu, _, ⟨a, rfl⟩, e⟩ := Subgroup.mem_sup.1 (Subgroup.pow_index_mem (PrincipalTimesUnitIdeles₂ E) y)
  refine ⟨a, ?_⟩
  rw [← e]
  have : (principalIdele₂ E a).2 = FiniteAdeleRing.unitEmbedding (𝓞 E) E a := rfl
  rw [this, mul_inv_cancel_right]
  exact hu
theorem ex_place (T : Finset (Pl E)) (Bd : ℕ) : ∃ (v : Pl E) (p : ℕ), AutomorphyLiftingStatement.conjPlace E v ≠ v ∧ v ∉ T ∧ p.Prime ∧ Bd < p ∧
    (p : 𝓞 E) ∈ v.asIdeal := by
  have hN : ((Bd.factorial : ℕ) : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have fin : {w : Pl E | w.asIdeal ∣ Ideal.span {((Bd.factorial : ℕ) : 𝓞 E)}}.Finite :=
    Ideal.finite_factors (by simpa using hN)
  obtain ⟨v, h1, h2⟩ := UnitaryTraceFormula.CMHeckeCharacter.ex_split' (E := E) (T ∪ fin.toFinset)
  have hT : v ∉ T := fun h => h2 (Finset.mem_union_left _ h)
  have hB : ((Bd.factorial : ℕ) : 𝓞 E) ∉ v.asIdeal := fun h => h2 (Finset.mem_union_right _ (by
    simpa [Ideal.dvd_span_singleton] using h))
  have : Finite (𝓞 E ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  obtain ⟨p, hp⟩ := CharP.exists (𝓞 E ⧸ v.asIdeal)
  have pp : p.Prime := CharP.char_is_prime (𝓞 E ⧸ v.asIdeal) p
  have pm : (p : 𝓞 E) ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem.1 (by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p)
  refine ⟨v, p, h1, hT, pp, ?_, pm⟩
  by_contra hc
  obtain ⟨c, hc'⟩ := (pp.dvd_factorial).2 (not_lt.1 hc)
  exact hB (by rw [hc', Nat.cast_mul]; exact Ideal.mul_mem_right _ _ pm)
theorem snd_fI_mem_UO {t : IdeleGroup₃ E} (h : t.2 ∈ IntegralFiniteAdeleUnits E) : (UnitaryTraceFormula.UnramifiedReciprocity.fI E t).2 ∈ IntegralFiniteAdeleUnits E := by
  refine AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.2 fun u => ?_
  have n1 : ‖ev (AutomorphyLiftingStatement.conjPlace E u) t.2.val‖ = 1 := AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.1 h _
  have n0 := UnitaryTraceFormula.UnramifiedReciprocity.ne0 t.2 (AutomorphyLiftingStatement.conjPlace E u)
  have n2 : ‖UnitaryLift.cL (show AutomorphyLiftingStatement.conjPlace E (AutomorphyLiftingStatement.conjPlace E u) = u from AutomorphyLiftingStatement.cPl_cPl _) (ev (AutomorphyLiftingStatement.conjPlace E u) t.2.val)‖ = 1 :=
    (UnitaryTraceFormula.UnramifiedReciprocity.norm_one_iff ((map_ne_zero _).2 n0)).2 (by
      rw [show Valued.v (UnitaryLift.cL (show AutomorphyLiftingStatement.conjPlace E (AutomorphyLiftingStatement.conjPlace E u) = u from AutomorphyLiftingStatement.cPl_cPl _) (ev (AutomorphyLiftingStatement.conjPlace E u) t.2.val)) =
        Valued.v (ev (AutomorphyLiftingStatement.conjPlace E u) t.2.val) from DefiniteUnitaryGroup.valuation_localConj _ (AutomorphyLiftingStatement.cPl_cPl _) _]
      exact (UnitaryTraceFormula.UnramifiedReciprocity.norm_one_iff n0).1 n1)
  rw [UnitaryTraceFormula.UnramifiedReciprocity.eval_divIdeleConj, norm_div, AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.1 h u,
    UnitaryTraceFormula.UnramifiedReciprocity.ev_cM (show AutomorphyLiftingStatement.conjPlace E (AutomorphyLiftingStatement.conjPlace E u) = u from AutomorphyLiftingStatement.cPl_cPl _), n2, div_one]
theorem nrm_lt {v : Pl E} {x : Fv E v} (h : Valued.v x < 1) : ‖x‖ < 1 := by
  by_cases x0 : x = 0
  · simp [x0]
  · have e := (WithZero.exp_log ((Valuation.ne_zero_iff (Valued.v)).2 x0)).symm
    rw [SymplecticTransfer.norm_of_val v e]
    refine zpow_lt_one_of_neg₀ (SymplecticTransfer.one_lt_residueCard₇ v) ?_
    rw [e, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    exact h
theorem nrm_p {v : Pl E} {p : ℕ} (h : (p : 𝓞 E) ∈ v.asIdeal) : ‖(p : Fv E v)‖ < 1 := by
  refine nrm_lt ?_
  have e : (p : Fv E v) = algebraMap E (Fv E v) (algebraMap (𝓞 E) E (p : 𝓞 E)) := by simp
  rw [e, WeilDeligneTheory.F.val_alg]
  exact (v.valuation_lt_one_iff_mem _).2 h
end cls
end ResiduallyMultiplicityFree
end Crystallinity
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (IdeleGroup₃ FiniteAdeles₄ ev principalIdele₂ localIdeleEmbedding₂ IntegralFiniteAdeleUnits Uf)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity
namespace ResiduallyMultiplicityFree
open UnitaryTraceFormula.UnramifiedReciprocity UnitaryTraceFormula.CMHeckeCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def R0 (E : Type) [Field E] [NumberField E] [IsCMField E] : Subgroup (IdeleGroup₃ E) := ((fI E).comp (principalIdele₂ E)).range
def Pw (E : Type) [Field E] [NumberField E] [IsCMField E] (p : ℕ) : Subgroup (IdeleGroup₃ E) :=
  ((powMonoidHom p).comp (fI E)).range
theorem grp {M : Type} [CommGroup M] (A u D C F : M) (h p : ℕ) (hD : D ^ h = C * F) :
    (A * u * D ^ p) ^ h = A ^ h * C ^ p * u ^ h * F ^ p := by
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm p h, pow_mul, hD, mul_pow]
  simp only [mul_assoc, mul_left_comm (u ^ h)]
theorem y_not {v₀ : Pl E} (hv : AutomorphyLiftingStatement.conjPlace E v₀ ≠ v₀) {p h : ℕ} (hp : p.Prime) (pv : (p : 𝓞 E) ∈ v₀.asIdeal) (hh : 0 < h)
    (hhp : h < p) (hcl : ∀ y : (FiniteAdeles₄ E)ˣ, ∃ a : Eˣ, y ^ h * ((principalIdele₂ E a).2)⁻¹ ∈ IntegralFiniteAdeleUnits E)
    (hW : {a : Eˣ | principalIdele₂ E a ∈ NormOneIntegralIdeles E}.ncard < p) {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ ((SymplecticTransfer.qv v₀)⁻¹) ^ 2)
    (x : (Fv E v₀)ˣ) (hx : x.val = 1 + (SymplecticTransfer.unif v₀).val) (hxn : ‖x.val‖ = 1) :
    fI E (localIdeleEmbedding₂ v₀ x) ∉ R0 E ⊔ DeepLevelSubgroup v₀ h0 ⊔ Pw E p := by
  intro hm
  obtain ⟨ru, hru, _, ⟨a, rfl⟩, e⟩ := Subgroup.mem_sup.1 hm
  obtain ⟨_, ⟨b, rfl⟩, u, hu, rfl⟩ := Subgroup.mem_sup.1 hru
  simp only [MonoidHom.comp_apply, powMonoidHom_apply] at e
  set y := fI E (localIdeleEmbedding₂ v₀ x) with hy
  obtain ⟨c, hc⟩ := hcl a.2
  let t : IdeleGroup₃ E := a ^ h * (principalIdele₂ E c)⁻¹
  have ht : t.2 ∈ IntegralFiniteAdeleUnits E := hc
  have hD : (fI E a) ^ h = fI E (principalIdele₂ E c) * fI E t := by
    rw [← map_pow, ← map_mul]
    exact congrArg _ (by simp [t])
  let z : Eˣ := b ^ h * c ^ p
  let g : Eˣ := z / st z
  have rg : principalIdele₂ E g = fI E (principalIdele₂ E z) := by rw [divIdeleConj_apply, ideleConj_principal₂, map_div]
  have ey : y ^ h = principalIdele₂ E g * u ^ h * (fI E t) ^ p := by
    rw [← e, rg, grp _ _ _ _ _ h p hD]
    simp only [z, map_mul, map_pow]
  have y2 : y.2 ∈ IntegralFiniteAdeleUnits E := fI_jI_snd_mem_UO x hxn
  have rU : (principalIdele₂ E g).2 ∈ IntegralFiniteAdeleUnits E := by
    have e1 : principalIdele₂ E g = y ^ h * (u ^ h)⁻¹ * ((fI E t) ^ p)⁻¹ := by
      rw [ey, mul_right_comm (principalIdele₂ E g * u ^ h), mul_inv_cancel_right, mul_inv_cancel_right]
    rw [e1]
    exact mul_mem (mul_mem (pow_mem y2 h) (inv_mem (pow_mem hu.1 h))) (inv_mem (pow_mem (snd_fI_mem_UO ht) p))
  have zp : ∀ k : ℤ, g ^ k ∈ {a : Eˣ | principalIdele₂ E a ∈ NormOneIntegralIdeles E} := fun k => by
    have s1 : st (z ^ k) = (st z) ^ k := map_zpow (Units.map (AutomorphicRepresentationsGL.cc0 E).toMonoidHom) z k
    have e1 : g ^ k = z ^ k / st (z ^ k) := by rw [s1, div_zpow]
    show principalIdele₂ E (g ^ k) ∈ NormOneIntegralIdeles E
    rw [e1]
    refine mem_CC _ ?_
    rw [← e1, map_zpow]
    exact zpow_mem rU k
  have sub : (Subgroup.zpowers g : Set Eˣ) ⊆ {a : Eˣ | principalIdele₂ E a ∈ NormOneIntegralIdeles E} := by
    rintro _ ⟨k, rfl⟩
    exact zp k
  have fo : IsOfFinOrder g := finite_zpowers.1 (CC_fin.subset sub)
  have w0 : 0 < orderOf g := fo.orderOf_pos
  have wle : orderOf g ≤ {a : Eˣ | principalIdele₂ E a ∈ NormOneIntegralIdeles E}.ncard := by
    rw [← Nat.card_zpowers]
    exact Set.ncard_le_ncard sub CC_fin
  have hn : ¬ p ∣ h * orderOf g := fun d => (hp.dvd_mul.1 d).elim
    (fun d => absurd (Nat.le_of_dvd hh d) (not_le.2 hhp)) (fun d => by
      have := Nat.le_of_dvd w0 d
      omega)
  let f : IdeleGroup₃ E →* Fv E v₀ := (ev v₀).toMonoidHom.comp ((Units.coeHom _).comp (MonoidHom.snd _ _))
  have fy : f y = 1 + (SymplecticTransfer.unif v₀).val := by
    show ev v₀ (fI E (localIdeleEmbedding₂ v₀ x)).2.val = _
    rw [eval_divIdeleConj, eval_localIdele_self₄, eval_conj_localIdele_of_ne hv.symm, div_one, hx]
  have e5 : y ^ (h * orderOf g) = u ^ (h * orderOf g) * ((fI E t) ^ orderOf g) ^ p := by
    have g1 : (principalIdele₂ E g) ^ orderOf g = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
    rw [pow_mul, ey, mul_pow, mul_pow, g1, one_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm p]
  have q0 : 0 < (SymplecticTransfer.qv v₀)⁻¹ := inv_pos.2 (SymplecticTransfer.residueCard_pos₃ v₀)
  have q1 : (SymplecticTransfer.qv v₀)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v₀)
  refine loc_key hp (nrm_p pv) q0 q1 (SymplecticTransfer.norm_unif v₀) (fun a ha => (SymplecticTransfer.norm_lt_one_iff _).1 ha) hn
    (u := f (u ^ (h * orderOf g))) (s := f ((fI E t) ^ orderOf g)) ?_ ?_ ?_
  · exact lt_of_lt_of_le (pow_mem hu _).2 hε
  · exact AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.1 (pow_mem (snd_fI_mem_UO ht) (orderOf g)) v₀
  · rw [← fy, ← map_pow, e5, map_mul, map_pow f ((fI E t) ^ orderOf g) p]
end ResiduallyMultiplicityFree
end Crystallinity
end
end
