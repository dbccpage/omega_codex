import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.FundamentalCycle
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.PeriodConstant
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.PartialFourierDefs
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) {K : Type} [Field K] [NumberField K]

def gl1 : Kˣ →* GL (Fin 1) K := Units.map (Matrix.scalar (Fin 1) : K →+* ArtinSoluble.X.Katz.SquareMatrix₂ 1 K).toMonoidHom

def pr1 (t : List Kˣ) : List (GL (Fin 1) K × GL (Fin 1) K) := t.map fun g => ((1 : GL (Fin 1) K), gl1 g)

def InBox (S T : Set (FinitePlaceType K)) (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (y : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)) : Prop :=
  ∃ x : U, y * a⁻¹.val ∈ ArtinSoluble.X.Katz.integralMatricesOff S ∧ ArtinSoluble.X.Katz.Reads S T x.1 (y * a⁻¹.val)

def latticeTestFunctionLinearMap (Φ : Finset (K →+* ℂ)) (S T : Set (FinitePlaceType K)) (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) :
    (Gal K S → ℂ_[p]) →ₗ[ℂ_[p]] (ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) → ℂ_[p]) :=
  LinearMap.pi fun y => if h : InBox S T U a y then
    (∏ σ ∈ Φ, (ArtinSoluble.Z.K.padicEmb ι σ (y 0 0))⁻¹) •
      LinearMap.proj (R := ℂ_[p]) (φ := fun _ : Gal K S => ℂ_[p])
        (cls K S (Matrix.GeneralLinearGroup.det (a * h.choose.1))⁻¹)
  else 0

def thetaForm (Φ : Finset (K →+* ℂ)) (S T : Set (FinitePlaceType K)) (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) (A : Finset (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1))
    {n : ℕ} (u : Fin n → Kˣ)
    (μ : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 → List (GL (Fin 1) K × GL (Fin 1) K) → (ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) :
    (Gal K S → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
  ∑ a ∈ A, ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) • (μ a (pr1 (stdList u π))).comp (latticeTestFunctionLinearMap ι Φ S T U a)

def hA (S T : Set (FinitePlaceType K)) (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ)
    (y : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)) : ℂ :=
  if h : InBox S T U a y then inv ι (sm ι χ k (Matrix.GeneralLinearGroup.det (a * h.choose.1)))⁻¹ else 0

def katzMonomialSymbol (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ) (K : Type) [Field K] [NumberField K] [Algebra E K]
    (k : (K →+* ℂ) → ℤ) (σ : K →+* ℂ) : MvPolynomial (Fin 1 × Fin 1) ℂ :=
  MvPolynomial.X (0, 0) ^ degOf E ιE K k σ

def IsOpenIn (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) : Prop :=
  IsOpen (U : Set (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) ∧ ∀ u ∈ U, ∀ w, ArtinGalois.Z.cpt w u ∈ RamanujanSelberg.KO w 1

def HeadFormBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (S : Set (FinitePlaceType K)), IsLevel ι E ιE K S →
    ∀ (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)), IsOpenIn U → ∀ (A : Finset (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) (n : ℕ) (u : Fin n → Kˣ)
      (μ : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 → List (GL (Fin 1) K × GL (Fin 1) K) → (ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]),
      (∀ a ∈ A, ∀ w ∈ S, ArtinGalois.Z.cpt w a = 1) → (∀ a t, ArtinSoluble.X.Katz.IsDist (μ a t)) →
      ∀ f : Gal K S → ℂ_[p], Continuous f →
        (∀ r : ℝ, (∀ x, ‖f x‖ ≤ r) → ‖thetaForm ι (Φ E ιE K) S (P ι E ιE K) U A u μ f‖ ≤ r) ∧
        ((∀ x, f x ∈ ArtinSoluble.Z.K.Witt p) → thetaForm ι (Φ E ιE K) S (P ι E ιE K) U A u μ f ∈ ArtinSoluble.Z.K.Witt p)

def HeadTestSplit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (S : Set (FinitePlaceType K)), IsLevel ι E ιE K S →
    ∀ (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)), IsOpenIn U → ∀ a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1, (∀ w ∈ S, ArtinGalois.Z.cpt w a = 1) →
    ∀ (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ), Cont (G := Gal K S) χ → IsCrit ι E ιE χ k →
      latticeTestFunctionLinearMap ι (Φ E ιE K) S (P ι E ιE K) U a (fun g => (χ g : ℂ_[p])) =
        (fun y => ι (hA ι S (P ι E ιE K) U a χ k y) *
          ∏ σ, ArtinSoluble.X.Katz.ev ι (y.map (ArtinSoluble.Z.K.padicEmb ι σ)) (katzMonomialSymbol E ιE K k σ)) ∧
      ArtinSoluble.X.Katz.IsSchwartzBruhat₂ (hA ι S (P ι E ιE K) U a χ k) ∧
      ∀ y, hA ι S (P ι E ιE K) U a χ k y ≠ 0 → ∃ x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1, (∀ w, ArtinGalois.Z.cpt w x ∈ RamanujanSelberg.KO w 1) ∧
        ArtinSoluble.X.Katz.Reads (ArtinSoluble.X.Katz.places ι Finset.univ) (P ι E ιE K) x (ArtinSoluble.X.Katz.pull (P ι E ιE K) a 1 y)

end ArtinAllFieldsProofs.Z.X
