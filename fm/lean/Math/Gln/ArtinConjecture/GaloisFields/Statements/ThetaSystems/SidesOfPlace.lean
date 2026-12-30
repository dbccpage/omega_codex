import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MeanLocalContinuation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Lc
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6

abbrev PlaceSide (sp : Prop) : Type := {s : Bool // s = true → sp}
def ConjugateSide {sp : Prop} (s : PlaceSide sp) : PlaceSide sp := if h : sp then ⟨!s.1, fun _ => h⟩ else s
def LocalSideVariable (n : ℕ) (sp : Prop) (ζ : ℂ) (s : PlaceSide sp) (m : ℕ+) (g : grp n sp) : ℂ :=
  ((if sp then (if s.1 then conj (((ζ • g.val.val) ^ (m : ℕ)).trace) else ((ζ • g.val.val) ^ (m : ℕ)).trace)
    else (g.val.val ^ (m : ℕ)).trace) - (if ¬ sp ∧ Odd (m : ℕ) then 1 else 0)) / (Real.sqrt (m : ℕ) : ℂ)
def PLc (q : ℕ) {sp : Prop} {m m' : ℕ} (A : Fin m → PlaceSide sp → Multiset ℂ) (B : Fin m' → PlaceSide sp → Multiset ℂ)
    (z : (Fin m → ℂ) × (Fin m' → ℂ)) (s : PlaceSide sp) (k : ℕ+) : ℂ :=
  (∑ j, ((B j s).map fun β => (β * (q : ℂ) ^ (-z.2 j)) ^ (k : ℕ)).sum -
    ∑ a, ((A a s).map fun α => (α * (q : ℂ) ^ (-z.1 a)) ^ (k : ℕ)).sum) / (Real.sqrt (k : ℕ) : ℂ)
def LocalFactorOnLocalGroup (n : ℕ) (sp : Prop) (ζ : ℂ) (c : PlaceSide sp → ℕ+ → ℂ) (g : grp n sp) : ℂ :=
  exp (∑' sk : PlaceSide sp × ℕ+, c sk.1 sk.2 * LocalSideVariable n sp ζ sk.1 sk.2 g -
    (∑' sk : PlaceSide sp × ℕ+, c sk.1 sk.2 * c (ConjugateSide sk.1) sk.2) / 2)

def LocalFactorMeanBound : Prop := ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ∀ R : ℕ, ∃ (n₀ : ℕ) (K₁ : ℝ), ∀ n ≥ n₀,
  ∀ (sp : Prop) (μ : Measure (grp n sp)), IsProbabilityMeasure μ → μ.IsMulLeftInvariant →
  ∀ (ζ : Circle) (q : ℕ), 2 ≤ q → ∀ (m m' : ℕ) (A : Fin m → PlaceSide sp → Multiset ℂ) (B : Fin m' → PlaceSide sp → Multiset ℂ),
    (∀ s, ∑ a, (A a s).card ≤ R) → (∀ s, ∑ j, (B j s).card ≤ 2 * R) →
    (∀ a s, ∀ α ∈ A a s, ‖α‖ ≤ (q : ℝ) ^ (-th R)) → (∀ j s, ∀ β ∈ B j s, ‖β‖ ≤ (q : ℝ) ^ (-th (2 * R))) →
    ∃ h : (Fin m → ℂ) × (Fin m' → ℂ) → ℂ, DifferentiableOn ℂ h (Uset (th R) m m') ∧
      (∀ z, Reg (th R) 0 z → h z = ∫ g, LocalFactorOnLocalGroup n sp (ζ : ℂ) (PLc q A B z) g ∂μ) ∧
      ∀ σ z, 0 ≤ σ → Reg (th R) σ z → ‖h z - 1‖ ≤ K₁ * (q : ℝ) ^ (-2 - σ)

def DatumIsPowerSumOfRoots : Prop := SatakeBoundAndDual → PlAx → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∀ π : Form k, (base T).rank π ≤ R →
  ∀ v : (base T).V, ∃ r : PlaceSide ((base T).split v) → Multiset ℂ, (∀ s, (r s).card ≤ (base T).rank π) ∧
    (∀ s, ∀ β ∈ r s, ‖β‖ ≤ ((base T).q v : ℝ) ^ (-th R)) ∧
    ∀ (p : (base T).P) (h : pl p = v), (base T).dat π p =
      ((r ⟨p.1.2.1, fun hs => h ▸ p.2 hs⟩).map (· ^ deg p)).sum / (Real.sqrt (deg p : ℕ) : ℂ)

def LocalMeanOfBoundAndRoots : Prop := LocalFactorMeanBound → DatumIsPowerSumOfRoots → ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalMeanFormulaPair
def LocalFactorMeanBoundClaim : Prop := LocalFactorMeanBound
def J : Prop := LocalFactorMeanBound → ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalMeanFormulaPair
end ArtinGalois.AutomorphicHeckeAnalysis.Lc
