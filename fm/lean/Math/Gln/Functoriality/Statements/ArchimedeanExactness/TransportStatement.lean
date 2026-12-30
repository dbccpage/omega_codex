import Gln.Functoriality.Statements.ArchimedeanParameters.LocalStatements
import Gln.Functoriality.Statements.ArchimedeanExactness.Statement
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormStatement
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspidalRepresentationStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.CyclicSubspaces
open NumberField Complex Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
open WeilDeligneDictionary (ForAllNumberFieldModels ForAllExtensionModels IsGaloisRepTransport)
def InfSym : Prop := ∀ (k : Fld) [NumberField k] (π : Cusp k (Fin 2)) (N : ℕ) (S : ℕ → AutomorphicTensorProduct.Isob k), π.Unitary →
  (∀ j ≤ N, AutomorphicTensorProduct.Unit (S j) ∧ ∀ᶠ v in cofinite, ∃ a b, AutomorphicTensorProduct.sat (π.loc v) = {a, b} ∧ satI (S j) v = TensorProductLocalParameters.hsym a b j) →
  (∀ w, (∀ a ∈ π.parR w, a.2 = 0) → TotallyRealAndCMFunctoriality.IsSymPowerRealPlace N (π.parR w) (realParameterOfSum (S N) w)) ∧
  ∀ w, (∀ a ∈ π.parC w, a.2.re = 0) → IsSymC N (π.parC w) (coI (S N) w)
def CenInf : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), 0 < n →
  (∀ w (x : (Quaternion ℝ)ˣ) (y : ℝˣ), InC x ∨ InJ x → y.val = x.val.re ^ 2 + x.val.imI ^ 2 - x.val.imJ ^ 2 - x.val.imK ^ 2 →
    ∀ φ ∈ π.1, SymplecticTransfer.rt (jR w (RamanujanSelberg.blockScalarDiagonal n y)) φ = realParameterDet (π.parR w) x • φ) ∧
  ∀ w (x : (Quaternion ℝ)ˣ) (y : ℂˣ), x.val = y.val → ∀ φ ∈ π.1, SymplecticTransfer.rt (jC w (RamanujanSelberg.blockScalarDiagonal n y)) φ = complexParameterDet (π.parC w) x • φ
def TrS : Prop := ForAllNumberFieldModels fun k _ K _ _ σ => ∀ n, (∀ π : Cusp K (Fin n), ∃ π' : Cusp k (Fin n), IsConj σ π' π) ∧
  (∀ π' : Cusp k (Fin n), ∃ π : Cusp K (Fin n), IsConj σ π' π) ∧ ∀ (π' : Cusp k (Fin n)) (π : Cusp K (Fin n)), IsConj σ π' π →
    (π'.Unitary ↔ π.Unitary) ∧ ∀ v, ((π'.loc (plE σ v)).Sph ↔ (π.loc v).Sph) ∧
      ((π.loc v).Sph → AutomorphicTensorProduct.sat (π'.loc (plE σ v)) = RamanujanSelberg.satR π v)
def FieldModelsExist : Prop := (∀ (K : Type) [Field K] [NumberField K], ∃ (k : Fld) (_ : NumberField k), Nonempty (k ≃+* K)) ∧
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], ∃ (f k : Fld) (_ : NumberField f)
    (_ : NumberField k) (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K), ∀ a : f, σ (AutomorphicRepresentationsGL.incl h a) = algebraMap F K (s a)
def TrW : Prop := ForAllExtensionModels fun f k _ _ F K _ _ _ _ _ h s σ => ∀ (A : AutomorphicTensorProduct.Isob f) (B : AutomorphicTensorProduct.Isob k),
  (IsWeakAutomorphicInduction h B A ↔ ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, eulerPolynomial₂ (satI A (plE s v)) = eulerPolynomial₂ (∑ᶠ w ∈ {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v},
    (satI B (plE σ w)).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F))))) ∧
  (WBC h A B ↔ ∀ᶠ w : RamanujanSelberg.Pl K in cofinite,
    satI B (plE σ w) = (satI A (plE s (w.under (𝓞 F)))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))
def TrG : Prop := ForAllNumberFieldModels fun k _ F _ _ σ => ∀ N (r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) j (ρ : Gal k →* WeilDeligneTheory.Mat N ℂ) (A : AutomorphicTensorProduct.Isob k), IsGaloisRepTransport σ j r ρ → SolubleTowers.HasFiniteLevel₅ ρ → AutomorphicTensorProduct.Unit A →
  (∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ (P : Ideal (𝓞 (AlgebraicClosure F))) (g : Gal(AlgebraicClosure F/F)), P.IsPrime → P.under (𝓞 F) = v.asIdeal →
    (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ P) → satI A (plE σ v) = (r g⁻¹).val.charpoly.roots) → SolubleTowers.MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ)
def UnitarySumOnModel : Prop := ForAllNumberFieldModels fun k _ K _ _ σ => ∀ S : ArchimedeanLanglandsParameter.UnitaryCuspidalSum K, ∃ A : AutomorphicTensorProduct.Isob k, AutomorphicTensorProduct.Unit A ∧
  (∀ᶠ v in cofinite, ∀ c, S.HasSumSatakeParameters v c ↔ c = satI A (plE σ v)) ∧
  ∀ (τ : K →+* ℂ) (V : Type) [AddCommMonoid V] [Module ℂ V] (R : Representation ℂ (ArchimedeanLanglandsParameter.W τ) V),
    S.Rec τ R ↔ (∀ h : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal, Cls R (trR (realParameterOfSum A ⟨_, h⟩))) ∧
      (¬ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal → Cls R (trC (AdmissibleField.In.atEm (AdmissibleField.In.isobaricFamily A) (τ.comp σ.toRingHom))))
def UnitarySumFromIsobaric : Prop := ForAllNumberFieldModels fun k _ K _ _ σ => ∀ A : AutomorphicTensorProduct.Isob k, AutomorphicTensorProduct.Unit A → ∃ S : ArchimedeanLanglandsParameter.UnitaryCuspidalSum K,
  ∀ᶠ v in cofinite, S.HasSumSatakeParameters v (satI A (plE σ v))
def CuspidalRepOnModel : Prop := ForAllNumberFieldModels fun k _ K _ _ σ => ∀ n (π : AutomorphicRepresentation.Rep K n), π.Cuspidal → π.Unitary → ∃ (π' : Cusp k (Fin n)) (hn : 0 < n),
  π'.Unitary ∧ (∀ᶠ v in cofinite, ∀ c, π.HasSatakeParameters v c ↔ c = AutomorphicTensorProduct.sat (π'.loc (plE σ v))) ∧
  ∀ τ a, π.RecAt τ a ↔ AutomorphicRepComparison.InfPar (τ.comp σ.toRingHom) a (AutomorphicRepComparison.famC π')
structure Br : Prop where
  e0 : AutomorphicRepComparison.E0
  e2 : AutomorphicRepComparison.E2
  up : AutomorphicRepComparison.UpR
  dn : AutomorphicRepComparison.DnR
  of : AutomorphicRepComparison.FiniteVectorModuleTransfer
def CuspFormParameterEqRepParameter : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : RamanujanSelberg.Form F), (SolubleTowers.IsAlmostEverywhereUnramifiedForm f → ∃ π : AutomorphicRepresentation.Rep F f.n, π.Cuspidal ∧ π.Unitary ∧
    ∀ᶠ v in cofinite, ∃ c, RamanujanSelberg.Sat v f.φ c ∧ π.HasSatakeParameters v c) ∧ (∀ (τ : F →+* ℂ) (a : ArchimedeanLanglandsParameter.Par τ f.n), ArchimedeanLanglandsParameter.Rec τ f.φ a → SolubleTowers.IsAlmostEverywhereUnramifiedForm f) ∧
  ∀ π : AutomorphicRepresentation.Rep F f.n, π.Cuspidal → π.Unitary → (∀ᶠ v in cofinite, ∃ c, RamanujanSelberg.Sat v f.φ c ∧ π.HasSatakeParameters v c) →
    ∀ (τ : F →+* ℂ) (a : ArchimedeanLanglandsParameter.Par τ f.n), ArchimedeanLanglandsParameter.Rec τ f.φ a ↔ π.RecAt τ a
end ArchimedeanWeilGroup
end
