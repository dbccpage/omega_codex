import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.DeRhamOnLists
set_option autoImplicit false
open NumberField Matrix
open scoped Classical ContDiff
noncomputable section
namespace ArtinGalois.WhitneyFormsOnLists
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinSoluble

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def Kop (κ : List (GL (Fin N) K) → List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → ℂ) {δ : Type} [Fintype δ] [DecidableEq δ]
    (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ :=
  fun s a j => ∑ᶠ t, κ s t a * θ t a j

structure IsIdentityLiftKernel (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (κ : List (GL (Fin N) K) → List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → ℂ) : Prop where
  fin : ∀ s a, {t | κ s t a ≠ 0}.Finite
  len : ∀ s t a, κ s t a ≠ 0 → t.length = s.length
  inv : ∀ γ s t a, κ (s.map (γ * ·)) (t.map (γ * ·)) (iK K N γ * a) = κ s t a
  lev : ∀ u ∈ U, ∀ s t a, κ s t (a * u) = κ s t a
  aug : ∀ x a, ∑ᶠ t, κ [x] t a = 1
  chain : ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ), θ [] = 0 →
    Kop κ (ArtinSoluble.Z.K.cob θ) = ArtinSoluble.Z.K.cob (Kop κ θ)

structure EquivariantPartitionOfUnity₂ (X : Setup K N) (φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ) : Prop where
  smooth : ∀ g a, ContDiffOn ℝ ∞ (fun x => φ g x a) X.cone
  eqv : ∀ γ g, ∀ x ∈ X.cone, ∀ a, φ (γ * g) (X.act γ x) (iK K N γ * a) = φ g x a
  lev : ∀ u ∈ X.U, ∀ g x a, φ g x (a * u) = φ g x a
  scale : ∀ r : ℝ, 0 < r → ∀ g, ∀ x ∈ X.cone, ∀ a, φ g (r • x) a = φ g x a
  locfin : ∀ x ∈ X.cone, ∀ a, ∃ V ∈ nhds x, {g | ∃ y ∈ V, φ g y a ≠ 0}.Finite
  sum : ∀ x ∈ X.cone, ∀ a, ∑ᶠ g, φ g x a = 1
end

def HtpyAlg : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (δ : Type) [Fintype δ] [DecidableEq δ]
  (V : GL (Fin N) K →* Matrix δ δ ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (κ : List (GL (Fin N) K) → List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → ℂ)
  (q : ℕ), IsIdentityLiftKernel U κ → ∀ η : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ, ArtinSoluble.L.Op.IsComplexCochain V U η → ArtinSoluble.Z.K.cob η = 0 →
    (∀ s, s.length ≠ q + 1 → η s = 0) → ArtinSoluble.L.Op.Exact (ArtinSoluble.L.Op.IsComplexCochain V U) (fun s a j => η s a j - Kop κ η s a j)

def EquivariantPartitionOfUnityExists : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N),
  X.Std → ∃ φ, EquivariantPartitionOfUnity₂ X φ

def WhitneyOf : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ)
  (eq : X.δ ≃ (E → 𝒱.d)), Match X e Φ 𝒱 k X.U eq → X.Std → ∀ φ, EquivariantPartitionOfUnity₂ X φ →
    ∃ (κ : List (GL (Fin N) K) → List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → ℂ)
      (W : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d) → X.ValuedDifferentialForm X.q), IsIdentityLiftKernel X.U κ ∧
      ∀ η : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d), ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U η → ArtinSoluble.Z.K.cob η = 0 →
        (∀ s, s.length ≠ X.q + 1 → η s = 0) →
        SClosed X false (W η) ∧ ∀ s a j, dRγ X (W η) s a (eq.symm j) = Kop κ η s a j

def DeRhamListOfWhitney : Prop := EquivariantPartitionOfUnityExists → WhitneyOf → HtpyAlg → ArtinGalois.StraightSimplexDeRham.DeRhamStraightSimplices
end ArtinGalois.WhitneyFormsOnLists
