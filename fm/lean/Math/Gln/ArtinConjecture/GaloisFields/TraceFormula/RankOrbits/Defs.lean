import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.HeckeOperatorsL2
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA

section field
variable {F k : Type} [Field F] [Field k] [Algebra F k] {N : ℕ}
def IsRankSectionMatrix (N r : ℕ) (y : Matrix (Fin N) (Fin N) k) : Prop :=
  IsUpperUnitriangular₆ y ∧ (∀ i j : Fin N, i ≠ j → j.val < r → y i j = 0) ∧ ∀ i j : Fin N, i ≠ j → N - r ≤ i.val → y i j = 0
def IsInUnipotentStabiliser₂ (c : Conj F k) (N r : ℕ) (w : Matrix (Fin N) (Fin N) k) : Prop :=
  IsRankSectionMatrix N r w ∧ (∀ i j : Fin N, i ≠ j → (i.val < r ∨ N - r ≤ j.val) → w i j = 0) ∧ ∀ i j, c.σ (w i j) = w i j
end field

variable {k : Fld} [NumberField k] [IsCMField k]

def gQ {N : ℕ} (M : Matrix (Fin N) (Fin N) k) : RamanujanSelberg.G k N := GlobalChoices.un (M.map (algebraMap k (RamanujanSelberg.Ad k)))

def RankSectionQuotient (k : Fld) [NumberField k] [IsCMField k] (N r : ℕ) : Type :=
  Quot fun y y' : {y : Matrix (Fin N) (Fin N) k // IsRankSectionMatrix N r y} => ∃ w, IsInUnipotentStabiliser₂ (cmComplexConjugation k) N r w ∧ y'.1 = w * y.1

def dg (N r : ℕ) (x₁ x₃ : RamanujanSelberg.G k r) : RamanujanSelberg.G k N := GlobalChoices.un (of fun i j : Fin N =>
  if h : i.val < r ∧ j.val < r then (x₁ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
  else if h' : N - r ≤ i.val ∧ N - r ≤ j.val then
    (x₃ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨i.val - (N - r), by omega⟩ ⟨j.val - (N - r), by omega⟩
  else if i = j then 1 else 0)

def bd (N r : ℕ) (x : RamanujanSelberg.G k r) : RamanujanSelberg.G k N :=
  GlobalChoices.un (of fun i j : Fin N => if h : i.val < r ∧ j.val < r then (x : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
    else if i = j then 1 else 0)

abbrev YCo (k : Fld) [NumberField k] (N r : ℕ) : Type := (QL.InertMiddleCoordinates N r → RamanujanSelberg.Ad k) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)

def yfull (N r : ℕ) (c : YCo k N r) : RamanujanSelberg.G k N := GlobalChoices.un (of fun i j : Fin N =>
  if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val then
    (if h' : r ≤ i.val ∧ j.val < N - r then c.1 ⟨(i, j), h.1, h'.1, h'.2⟩ else c.2 ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩) else 0)

def ubA (g : GlobalChoices k) (N r : ℕ) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) : RamanujanSelberg.G k N :=
  yfull N r (fun p => (b.1 p).1, b.2)

def sectionBoxMeasure (g : GlobalChoices k) (N r : ℕ) (D : Set (RamanujanSelberg.Ad k)) : Measure (YCo k N r) :=
  (Measure.pi fun _ => g.μ.restrict D).prod (Measure.pi fun _ => g.μ.restrict D)

def bM (g : GlobalChoices k) (N r : ℕ) : Measure ((QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :=
  (Measure.pi fun _ => g.μm).prod (Measure.pi fun _ => g.μ)

def StA (g : GlobalChoices k) (N r : ℕ) (h : RamanujanSelberg.G k N) : Prop :=
  (∀ i j : Fin N, i ≠ j → ¬ (r ≤ i.val ∧ i.val < N - r ∧ r ≤ j.val ∧ j.val < N - r) →
    (h : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j = 0) ∧
  (∀ i, (h : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i i = 1) ∧
  (∀ i j : Fin N, j < i → (h : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j = 0) ∧
  ∀ i j, g.c ((h : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j) = (h : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j

end ArtinGaloisProofs.RankOrbits

namespace ArtinGalois.AutomorphicHeckeAnalysis.RankOrbitStatements
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGaloisProofs.RankOrbits

def UnipotentBlockMeasureDecomposition : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ), 1 ≤ r → 2 * r < N →
  ∀ D : Set (RamanujanSelberg.Ad k), IsAddFundamentalDomain (kA k) D g.μ →
  ∃ E : Set (AdelicUpperUnipotent k N), IsFundamentalDomain ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) E (g.Z N).μU ∧
    MeasurePreserving (fun p : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × YCo k N r => yfull N r p.2 * dg N r (p.1.1 : RamanujanSelberg.G k r) (p.1.2 : RamanujanSelberg.G k r))
      ((((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)).prod (sectionBoxMeasure g N r D))
      (Measure.map (fun u : AdelicUpperUnipotent k N => (u : RamanujanSelberg.G k N)) ((g.Z N).μU.restrict E))

def StabiliserUnfolding : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ), 1 ≤ r → 2 * r < N →
  (∀ x, g.c (g.c x) = x) → ∀ D : Set (RamanujanSelberg.Ad k), IsAddFundamentalDomain (kA k) D g.μ →
  ∀ φ : RamanujanSelberg.G k N → ℂ, (∀ h, StA g N r h → ∀ y, φ (h * y) = φ y) →
    (∀ q : RankSectionQuotient k N r, AEStronglyMeasurable (fun c => φ (gQ q.out.1 * yfull N r c)) (sectionBoxMeasure g N r D)) →
    Integrable (fun c => ∑' q : RankSectionQuotient k N r, ‖φ (gQ q.out.1 * yfull N r c)‖) (sectionBoxMeasure g N r D) →
    Integrable (fun b => φ (ubA g N r b)) (bM g N r) ∧
      ∫ c, ∑' q : RankSectionQuotient k N r, φ (gQ q.out.1 * yfull N r c) ∂(sectionBoxMeasure g N r D) = ∫ b, φ (ubA g N r b) ∂(bM g N r)

def ConjPreservesSectionMeasure : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ), 1 ≤ r → 2 * r < N →
  ∀ x₁ x₃ : AdelicUpperUnipotent k r, ∃ T : ((QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) → ((QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)),
    MeasurePreserving T (bM g N r) (bM g N r) ∧ Function.Bijective T ∧
    ∀ b, ubA g N r (T b) = (dg N r (x₁ : RamanujanSelberg.G k r) x₃)⁻¹ * ubA g N r b * dg N r (x₁ : RamanujanSelberg.G k r) x₃

def ConjPreservesUnipotentIntegral : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (r : ℕ), (∀ x, g.c (g.c x) = x) →
  ∀ F : RamanujanSelberg.G k r → ℂ, (∀ γ : RamanujanSelberg.G k r, γ ∈ RationalGeneralLinear k r → γ ∈ AdelicUpperUnipotent k r → ∀ u, F (γ * u) = F u) →
    IntegrableOn (fun u : AdelicUpperUnipotent k r => F u) (g.Z r).DU (g.Z r).μU →
    IntegrableOn (fun u : AdelicUpperUnipotent k r => F (g.bar u)) (g.Z r).DU (g.Z r).μU ∧
      ∫ u in (g.Z r).DU, F (g.bar u) ∂(g.Z r).μU = ∫ u in (g.Z r).DU, F u ∂(g.Z r).μU

def Chi : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ), 1 ≤ r → 2 * r < N →
  (∀ x, g.c (g.c x) = x) →
  (∀ (x₁ x₃ : AdelicUpperUnipotent k r) (c : YCo k N r), (g.Z N).χ (yfull N r c * dg N r (x₁ : RamanujanSelberg.G k r) x₃) =
    (g.Z N).χ (yfull N r c) * (g.Z r).χ x₁ * (g.Z r).χ x₃) ∧
  (∀ (x₁ x₃ : AdelicUpperUnipotent k r) (c : YCo k N r), (g.Z N).χ ((dg N r (x₁ : RamanujanSelberg.G k r) x₃)⁻¹ * yfull N r c * dg N r (x₁ : RamanujanSelberg.G k r) x₃) =
    (g.Z N).χ (yfull N r c)) ∧
  (∀ (a : GL (Fin r) k) (x₁ x₃ : AdelicUpperUnipotent k r) (y : RamanujanSelberg.G k N),
    g.act (gQ (ArtinGalois.KA.sCirc (cmComplexConjugation k) N r a.val)) (y * dg N r (x₁ : RamanujanSelberg.G k r) x₃) =
      g.act (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k))))
        (bd N r ((g.bar (x₃ : RamanujanSelberg.G k r))⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) a * (x₁ : RamanujanSelberg.G k r)) *
          ((dg N r (x₁ : RamanujanSelberg.G k r) x₃)⁻¹ * y * dg N r (x₁ : RamanujanSelberg.G k r) x₃))) ∧
  (∀ (a : GL (Fin r) k) (x₂ x₁ : AdelicUpperUnipotent k r),
    ab ((x₂ : RamanujanSelberg.G k r) * Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) a * (x₁ : RamanujanSelberg.G k r)) = 1) ∧
  (∀ u : RamanujanSelberg.G k r, (g.Z r).χ (g.bar u) = ((g.Z r).χ u)⁻¹) ∧
  (∀ (a : GL (Fin r) k) (h : RamanujanSelberg.G k N), StA g N r h →
    g.act (gQ (ArtinGalois.KA.sCirc (cmComplexConjugation k) N r a.val)) h = gQ (ArtinGalois.KA.sCirc (cmComplexConjugation k) N r a.val)) ∧
  ∀ h : RamanujanSelberg.G k N, StA g N r h → (g.Z N).χ h = 1

end ArtinGalois.AutomorphicHeckeAnalysis.RankOrbitStatements
