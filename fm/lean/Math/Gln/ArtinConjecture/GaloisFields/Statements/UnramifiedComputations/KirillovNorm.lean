import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.InertWeight
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor

def hcZ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then MvPolynomial.eval t (MvPolynomial.hsymm ι ℂ k.toNat) else 0
def schurIntWeight {m : ℕ} (l : Fin (m + 1) → ℤ) (y : Fin (m + 1) → ℂ) : ℂ :=
  (∏ i, y i) ^ l (Fin.last m) * (Matrix.of fun i j : Fin (m + 1) => hcZ y (l i - l (Fin.last m) - i + j)).det
def intSnocZero {m : ℕ} (b : Fin m → ℕ) : Fin (m + 1) → ℤ := fun i => if h : i.val < m then (b ⟨i.val, h⟩ : ℤ) else 0
def uniformizerPowerDiagonal (x : LocalCorrespondence.LF) {N : ℕ} (ϖ : x.Kˣ) (l : Fin N → ℤ) : x.G N :=
  ⟨Matrix.diagonal fun i => ((ϖ ^ l i : x.Kˣ) : x.K), Matrix.diagonal fun i => (((ϖ ^ l i)⁻¹ : x.Kˣ) : x.K),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact (ϖ ^ l i).mul_inv,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact (ϖ ^ l i).inv_mul⟩
def localHeckeOperator (x : LocalCorrespondence.LF) {N : ℕ} (W : x.G N → ℂ) (d g : x.G N) : ℂ :=
  ∑ᶠ (h : x.G N ⧸ RamanujanSelberg.KO x.v N) (_ : h ∈ MulAction.orbit (RamanujanSelberg.KO x.v N) (d : x.G N ⧸ RamanujanSelberg.KO x.v N)),
    W (g * Quotient.out h)
def HeckeEig (x : LocalCorrespondence.LF) {N : ℕ} (α : Fin N → ℂ) (W : x.G N → ℂ) : Prop :=
  ∀ ϖ : x.Kˣ, RamanujanSelberg.Unif x.v ϖ → ∀ i ≤ N, ∀ g : x.G N,
    localHeckeOperator x W (RamanujanSelberg.blockScalarDiagonal i ϖ) g = (Real.sqrt x.q : ℂ) ^ (i * (N - i)) * (Multiset.map α Finset.univ.val).esymm i * W g

def InertComponentUnramifiedSatake : Prop := ArtinGalois.PW.A4true → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.PW.PlAx → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU →
  ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S,
    ∀ h : ¬ (places k).split v, ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
      ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qi v h).w φ σ →
      ∀ W, SphAt (g.Qi v h) σ (cpt (g.Qi v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) W →
        ∃ α : Fin (2 * n + 1) → ℂ,
          (Multiset.map α Finset.univ.val = (Matrix.charpoly ((((W0 T Tw n gc).ev i τ).2 v).val.val : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)).roots ∨
           Multiset.map (fun j => conj (α j)) Finset.univ.val = (Matrix.charpoly ((((W0 T Tw n gc).ev i τ).2 v).val.val : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)).roots) ∧
          (∀ j, ‖α j‖ = 1) ∧ HeckeEig (g.Qi v h).x α W

def ShintaniFormulaHeckeEigenfunction : Prop := ∀ (x : LocalCorrespondence.LF) (m : ℕ) (ψ : AddChar x.K Circle) (c : Fin (m + 1) → x.K) (α : Fin (m + 1) → ℂ)
  (ϖ : x.Kˣ) (W : x.G (m + 1) → ℂ), RamanujanSelberg.Unif x.v ϖ →
  (∀ a : Fin (m + 1), a.val < m → (∀ y : x.K, ‖y‖ ≤ 1 → ψ (c a * y) = 1) ∧ ∃ y : x.K, ‖y‖ ≤ RamanujanSelberg.q x.v ∧ ψ (c a * y) ≠ 1) →
  (∀ u g : x.G (m + 1), u.val.BlockTriangular id → (∀ i, u.val i i = 1) →
    W (u * g) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then c i * u.val i j else 0) : ℂ) * W g) →
  (∀ (a u : x.G (m + 1)), (∀ i j, ‖u.val i j‖ ≤ 1) → (∀ i j, ‖(u⁻¹ : x.G (m + 1)).val i j‖ ≤ 1) → W (a * u) = W a) →
  HeckeEig x α W →
  ∀ l : Fin (m + 1) → ℤ, W (uniformizerPowerDiagonal x ϖ l) =
    (if Antitone l then (Real.sqrt x.q : ℂ) ^ (-(∑ i : Fin (m + 1), ((m : ℤ) - 2 * (i : ℤ)) * l i)) * schurIntWeight l α else 0) * W 1

def KirillovNormPartitionSum : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k)
  (Q : QL G) (m : ℕ) (t : Q.x.G (m + 1)), IsCompactMeasureNormalized Q.Dx → 1 < Q.x.q → t.val.IsDiag → ∃ c : ℝ, 0 < c ∧ ∀ (α : Fin (m + 1) → ℂ), (∀ i, ‖α i‖ = 1) →
    Summable (fun b : {b : Fin m → ℕ // Antitone b} =>
      (Q.x.q : ℝ) ^ (-(∑ i, (b.1 i : ℝ))) * ‖schurIntWeight (intSnocZero b.1) α‖ ^ 2) →
    ∀ W : Q.x.G (m + 1) → ℂ,
      (∀ (a u : Q.x.G (m + 1)), (∀ i j, ‖u.val i j‖ ≤ 1) → (∀ i j, ‖(u⁻¹ : Q.x.G (m + 1)).val i j‖ ≤ 1) →
        W (a * u) = W a) →
      (∀ l : Fin (m + 1) → ℤ, W (t * uniformizerPowerDiagonal Q.x Q.Dx.ϖ l) =
        if Antitone l then (Real.sqrt Q.x.q : ℂ) ^ (-(∑ i : Fin (m + 1), ((m : ℤ) - 2 * (i : ℤ)) * l i)) * schurIntWeight l α
        else 0) →
      Q.kirillovProduct₂ W W = ((c * ∑' b : {b : Fin m → ℕ // Antitone b},
        (Q.x.q : ℝ) ^ (-(∑ i, (b.1 i : ℝ))) * ‖schurIntWeight (intSnocZero b.1) α‖ ^ 2 : ℝ) : ℂ)

def CauchyTr : Prop := ∀ (m : ℕ) (q : ℝ) (α : Fin (m + 1) → ℂ), 1 < q → (∀ i, ‖α i‖ = 1) →
  HasSum (fun b : {b : Fin m → ℕ // Antitone b} => q ^ (-(∑ i, (b.1 i : ℝ))) * ‖schurIntWeight (intSnocZero b.1) α‖ ^ 2)
    ((1 - q ^ (-((m : ℝ) + 1))) * (∏ i, ∏ j, ‖1 - α i * conj (α j) / (q : ℂ)‖)⁻¹)

def LocalRankinSelbergValueProduct : Prop := ArtinGalois.PW.PlAx → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π → ∀ v : (places k).V, v ∉ (W0 T Tw n gc).S →
    ¬ (places k).split v → ∀ α : Fin (2 * n + 1) → ℂ,
      Multiset.map α Finset.univ.val = (Matrix.charpoly ((((W0 T Tw n gc).ev i τ).2 v).val.val : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)).roots →
      (∀ j, ‖α j‖ = 1) →
      ‖localRankinSelbergLAtOne (base T) v π‖ = (∏ a, ∏ b, ‖1 - α a * conj (α b) / ((places k).q v : ℂ)‖)⁻¹

def I3J : Prop := InertComponentUnramifiedSatake → ShintaniFormulaHeckeEigenfunction → KirillovNormPartitionSum → CauchyTr → LocalRankinSelbergValueProduct → ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor.I3
end ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm
