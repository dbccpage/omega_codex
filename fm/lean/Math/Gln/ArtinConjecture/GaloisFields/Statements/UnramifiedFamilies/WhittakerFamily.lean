import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.NormalizingTranslation
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.CompactnessAndTorus
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.LocalHypotheses
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

section defs
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

def conjugateMaximalCompactTestFunction (Q : QS G) (n : ℕ) (t₁ : GL (Fin (2 * n + 1)) Q.x.K) (c : ℂ) (ω : Q.x.Kˣ →* ℂˣ)
    (s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) : ℂ :=
  c * if h : ∃ z : Q.x.Kˣ, IsPrincipalCongruent ((z : Q.x.K)⁻¹ • ((t₁⁻¹ : GL (Fin (2 * n + 1)) Q.x.K).val * s * t₁.val)) 0
    then (ω h.choose : ℂ) else 0

def phiNu (Q : QS G) (n : ℕ) (t₁ : GL (Fin (2 * n + 1)) Q.x.K)
    (Φ0 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K → ℂ)
    (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (Bool × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k)))
    (s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) : ℂ :=
  ∑ j, c j * (l j).foldr (fun p F => hkS Q.w p F)
    (fun x => Φ0 ((x.1 * t₁⁻¹).val⁻¹ * s * (x.2 * t₁⁻¹).val)) (t₁, t₁)

def cocharacterDiagonal {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {N : ℕ} (μ : Fin N → ℤ) : x.G N :=
  ⟨diagonal (fun i => ((D.ϖ ^ μ i : x.Kˣ) : x.K)), diagonal (fun i => (((D.ϖ ^ μ i)⁻¹ : x.Kˣ) : x.K)),
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; simp [zpow_ne_zero _ (Units.ne_zero D.ϖ)],
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; simp [zpow_ne_zero _ (Units.ne_zero D.ϖ)]⟩

def casselmanShalikaValue₂ (w : RamanujanSelberg.Pl k) {N : ℕ} (μ : Fin N → ℤ) (y : Fin N → ℂ) : ℂ :=
  if Antitone μ then dl w (1 / 2) μ * SymplecticTransfer.schur μ y else 0

def HeckeListBounded (w : RamanujanSelberg.Pl k) (N : ℕ) (ϖ : (w.adicCompletion k)ˣ) (L : ℝ) (J : ℕ) (c : Fin J → ℂ)
    (l : Fin J → List (Bool × GL (Fin N) (w.adicCompletion k))) (B : ℝ) : Prop :=
  (∑ j, ‖c j‖ ≤ B) ∧ ∃ m : GL (Fin N) (w.adicCompletion k) → (Fin N → ℤ), ∀ j,
    (∀ p ∈ l j, Antitone (m p.2) ∧ (∀ i, 0 ≤ m p.2 i) ∧ dpow w ϖ (m p.2) p.2) ∧
    ((l j).map fun p => ((LocalCorrespondence.lf w).q : ℝ) ^ (∑ i, m p.2 i)).prod ≤ L

def FamHyp (Q : QS G) (n : ℕ) (sp : Prop) (t₁ : GL (Fin (2 * n + 1)) Q.x.K) (ζ : Circle)
    (W₁ W₂ : grp n sp → Q.x.G (2 * n + 1) → ℂ) (e : grp n sp → Fin (2 * n + 1) → ℂ) : Prop :=
  (∀ o (u g : Q.x.G (2 * n + 1)), u.val.BlockTriangular id → (∀ i, u.val i i = 1) →
    W₁ o (u * g) = (Q.D.ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * W₁ o g ∧
    W₂ o (u * g) = (Q.D.ψ⁻¹ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * W₂ o g) ∧
  (∀ o (g h : Q.x.G (2 * n + 1)), h ∈ RamanujanSelberg.KO Q.w (2 * n + 1) →
    W₁ o (g * (t₁ * h * t₁⁻¹)) = W₁ o g ∧ W₂ o (g * (t₁ * h * t₁⁻¹)) = W₂ o g) ∧
  (∀ o, W₁ o 1 = 1 ∧ W₂ o 1 = 1) ∧
  (∀ o (μ : Fin (2 * n + 1) → ℤ), W₁ o (cocharacterDiagonal Q.D μ) = casselmanShalikaValue₂ Q.w μ (e o) ∧
    W₂ o (cocharacterDiagonal Q.D μ) = casselmanShalikaValue₂ Q.w μ (fun i => (starRingEnd ℂ) (e o i))) ∧
  (∀ o (g : GL (Fin (2 * n + 1)) (Q.w.adicCompletion k)) (y : GL (Fin (2 * n + 1)) (Q.w.adicCompletion k)),
    hkLoc Q.w g (fun x => W₁ o (x * t₁⁻¹)) y = sphericalHeckeEigenvalue₂ Q.w (e o) g * W₁ o (y * t₁⁻¹) ∧
    hkLoc Q.w g (fun x => W₂ o (x * t₁⁻¹)) y =
      sphericalHeckeEigenvalue₂ Q.w (fun i => (starRingEnd ℂ) (e o i)) g * W₂ o (y * t₁⁻¹)) ∧
  (∀ o, Matrix.charpoly ((ζ : ℂ) • o.val.val) = ∏ i, (Polynomial.X - Polynomial.C (e o i))) ∧
  (∀ g₁ g₂, Measurable fun o => W₁ o g₁ * W₂ o g₂)
end defs

def UnramifiedWhittakerFamily : Prop := LocalWhittakerBounds₂ → ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  (G : Glob F k) (Q : QS G), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∀ n : ℕ,
  ∃ t₁ : GL (Fin (2 * n + 1)) Q.x.K, t₁.val.IsDiag ∧ (SplitAdditiveCharactersUnramified G Q → t₁ = 1) ∧
  (∀ a b : Fin (2 * n + 1), b.val = a.val + 1 →
    (∀ y : Q.x.K, ‖y‖ ≤ 1 → Q.D.ψ (t₁.val a a * (t₁.val b b)⁻¹ * y) = 1) ∧
    ∃ y : Q.x.K, ‖y‖ ≤ Q.x.q ∧ Q.D.ψ (t₁.val a a * (t₁.val b b)⁻¹ * y) ≠ 1) ∧ ∀ (sp : Prop), sp → ∀ ζ : Circle,
  ∃ (τ₁ τ₂ : grp n sp → LocalCorrespondence.Irr Q.x (2 * n + 1)) (W₁ W₂ : grp n sp → Q.x.G (2 * n + 1) → ℂ)
    (e : grp n sp → Fin (2 * n + 1) → ℂ),
    FamHyp Q n sp t₁ ζ W₁ W₂ e ∧
    (∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ o,
      (r Q.x (2 * n + 1) (τ₁ o)).IsTemperedParameter ∧ (r Q.x (2 * n + 1) (τ₂ o)).IsTemperedParameter) ∧
    (∀ o, W₁ o ∈ (τ₁ o).Wh Q.D.ψ ∧ W₂ o ∈ (τ₂ o).Wh Q.D.ψ⁻¹) ∧
    (∀ o, (τ₁ o).IsDual (τ₂ o)) ∧
    (∀ o, IsUnramifiedWithPowerSums (τ₁ o) fun m => (((ζ : ℂ) • o.val.val) ^ m).trace) ∧
    (∀ (r : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x r) (s : ℂ),
      Measurable fun o => rankinSelbergGamma Q.D (τ₁ o) σ₁ s * rankinSelbergGamma Q.Dm (τ₂ o) σ₂ s) ∧
    GaugeW Q.D W₁ ∧ GaugeW Q.D W₂
end ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace
