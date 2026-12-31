import Gln.ArtinConjecture.GaloisFields.Statements.UnitaryGroups.AutomorphicForms
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.UnitaryDescentEigenforms
open Filter IsDedekindDomain NumberField ArtinGalois.UGrp ArtinGalois.UGrpF

section concrete
variable {Kp : Type} [Field Kp] [NumberField Kp] {n : ℕ} (D : Datum Kp (Fin n))
  {K : Type} [Field K] [NumberField K] [Algebra Kp K] (E : Ext D K)

def hv (g : UnitaryAdelicPoints₂ D) (v : RamanujanSelberg.Pl Kp) : NNReal :=
  max 1 (Finset.univ.sup fun p : Fin n × Fin n =>
    max (max ‖pv v ((coA D g).1 p.1 p.2).1‖₊ ‖pv v ((coA D g).1 p.1 p.2).2‖₊)
      (max ‖pv v ((coA D g).2 p.1 p.2).1‖₊ ‖pv v ((coA D g).2 p.1 p.2).2‖₊))

def hw (g : UnitaryAdelicPoints₂ D) (w : InfinitePlace Kp) : NNReal :=
  max 1 (Finset.univ.sup fun p : Fin n × Fin n =>
    max (max ‖infiniteAdeleProj ((coA D g).1 p.1 p.2).1 w‖₊ ‖infiniteAdeleProj ((coA D g).1 p.1 p.2).2 w‖₊)
      (max ‖infiniteAdeleProj ((coA D g).2 p.1 p.2).1 w‖₊ ‖infiniteAdeleProj ((coA D g).2 p.1 p.2).2 w‖₊))

def ht (g : UnitaryAdelicPoints₂ D) : ℝ := (∏ w, (hw D g w : ℝ)) * ∏ᶠ v, (hv D g v : ℝ)

def IsUnitaryAutomorphicForm (φ : (ud D).H → ℂ) : Prop :=
  @Continuous _ _ (topA D) _ φ ∧ (∀ γ ∈ (ud D).Γ, ∀ g, φ (γ * g) = φ g) ∧
  (∃ C r : ℝ, ∀ g, ‖φ g‖ ≤ C * ht D g ^ r) ∧
  (∀ v, ¬ Split D v → ∀ k ∈ (ud D).LocalSubgroup₂ v, ∀ g, φ (g * k) = φ g) ∧
  (∀ v, Split D v → ∃ U : Subgroup (GL (Fin n) (Kv v)), IsOpen (U : Set (GL (Fin n) (Kv v))) ∧
    ∀ (u : GL (Fin n) (Kv v)) (h : u ∈ UGrpF.BlockDiagonalLevi (ud D).β (Kv v)), u ∈ U → ∀ g, φ (g * (ud D).jS v ⟨u, h⟩) = φ g) ∧
  ∀ᶠ v in cofinite, Split D v → ∀ (u : GL (Fin n) (Kv v)) (h : u ∈ UGrpF.BlockDiagonalLevi (ud D).β (Kv v)),
    u ∈ RamanujanSelberg.KO v n → ∀ g, φ (g * (ud D).jS v ⟨u, h⟩) = φ g

def InSatakeEigenspace (P0 : RamanujanSelberg.Form K) (φ : (ud D).H → ℂ) : Prop :=
  IsUnitaryAutomorphicForm D φ ∧ MatchE D E (Submodule.span ℂ {φ}) P0 ∧ InfOf (ud D) (inf D E) (Submodule.span ℂ {φ}) P0

def DescEig : Prop := IsOddUnramifiedStandardSetting (K := K) D → ∀ P0 : RamanujanSelberg.Form K, IsRegularAlgebraicFormOfSetting D E P0 →
  ∃ σ : Submodule ℂ ((ud D).H → ℂ), (ud D).IsCusp σ ∧ MatchE D E σ P0 ∧ InfOf (ud D) (inf D E) σ P0 ∧
    (ud D).SphInert σ ∧ (∃ φ, φ ≠ 0 ∧ InSatakeEigenspace D E P0 φ) ∧
    (∀ φ, InSatakeEigenspace D E P0 φ → φ ∈ σ) ∧
    ∀ v, Split D v → ∀ w a, IsPlaceOfRoot D E v (sOf D v) w → RamanujanSelberg.Sat w P0.φ a → (ud D).SatRep σ v a
def ConstantTermVanishing : Prop := IsOddUnramifiedStandardSetting (K := K) D → ∀ P0 : RamanujanSelberg.Form K, IsRegularAlgebraicFormOfSetting D E P0 → ∀ φ, InSatakeEigenspace D E P0 φ →
  SymplecticTransfer.Cuspidal (ud D).Γ (ud D).𝒩 φ

def InSigma : Prop := IsOddUnramifiedStandardSetting (K := K) D → ∀ P0 : RamanujanSelberg.Form K, IsRegularAlgebraicFormOfSetting D E P0 → ∀ σ : Submodule ℂ ((ud D).H → ℂ),
  (ud D).IsCusp σ → (∀ σ' : Submodule ℂ ((ud D).H → ℂ), (ud D).IsCusp σ' → MatchE D E σ' P0 →
    InfOf (ud D) (inf D E) σ' P0 → (ud D).SphInert σ' → σ' = σ) →
  ∀ φ, InSatakeEigenspace D E P0 φ → SymplecticTransfer.Cuspidal (ud D).Γ (ud D).𝒩 φ → φ ∈ σ

def EigenformNonzero : Prop := IsOddUnramifiedStandardSetting (K := K) D → ∀ P0 : RamanujanSelberg.Form K, IsRegularAlgebraicFormOfSetting D E P0 → ∀ σ : Submodule ℂ ((ud D).H → ℂ),
  (ud D).IsCusp σ → MatchE D E σ P0 → InfOf (ud D) (inf D E) σ P0 → (ud D).SphInert σ →
  ∃ φ ∈ σ, φ ≠ 0 ∧ InSatakeEigenspace D E P0 φ

def DescEigOf : Prop := UnitaryDescentMultiplicityOne D E → ConstantTermVanishing D E → InSigma D E → EigenformNonzero D E → DescEig D E
end concrete

def ForallUnitaryExtensionData (P : ∀ (Kp : Type) [Field Kp] [NumberField Kp] (n : ℕ) (D : Datum Kp (Fin n))
    (K : Type) [Field K] [NumberField K] [Algebra Kp K] (E : Ext D K), Prop) : Prop :=
  ∀ (Kp : Type) [Field Kp] [NumberField Kp] (n : ℕ) (D : Datum Kp (Fin n))
    (K : Type) [Field K] [NumberField K] [Algebra Kp K] (E : Ext D K), P Kp n D K E
def DescEigAll : Prop := ForallUnitaryExtensionData fun _ _ _ _ D _ _ _ _ E => DescEig D E
def ConstantTermVanishingAll : Prop := ForallUnitaryExtensionData fun _ _ _ _ D _ _ _ _ E => ConstantTermVanishing D E
def InSigmaAll : Prop := ForallUnitaryExtensionData fun _ _ _ _ D _ _ _ _ E => InSigma D E
def EigenformNonzeroAll : Prop := ForallUnitaryExtensionData fun _ _ _ _ D _ _ _ _ E => EigenformNonzero D E
def DescEigOfAll : Prop := ForallUnitaryExtensionData fun _ _ _ _ D _ _ _ _ E => DescEigOf D E
end ArtinGalois.UnitaryDescentEigenforms
