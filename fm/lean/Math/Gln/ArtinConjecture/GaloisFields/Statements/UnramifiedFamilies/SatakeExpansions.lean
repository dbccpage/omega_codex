import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.LocalTestFunctions
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SatM
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section defs
variable {k : Type} [Field k] [NumberField k]
def HeckeListBounded (w : RamanujanSelberg.Pl k) (N : ℕ) (ϖ : (w.adicCompletion k)ˣ) (L : ℝ) (J : ℕ) (c : Fin J → ℂ)
    (l : Fin J → List (Bool × GL (Fin N) (w.adicCompletion k))) (B : ℝ) : Prop :=
  (∑ j, ‖c j‖ ≤ B) ∧ ∃ m : GL (Fin N) (w.adicCompletion k) → (Fin N → ℤ), ∀ j,
    (∀ p ∈ l j, Antitone (m p.2) ∧ (∀ i, 0 ≤ m p.2 i) ∧ dpow w ϖ (m p.2) p.2) ∧
    ((l j).map fun p => ((LocalCorrespondence.lf w).q : ℝ) ^ (∑ i, m p.2 i)).prod ≤ L
end defs

set_option synthInstance.maxHeartbeats 400000 in
def cosetCountInDoubleCoset {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) {N : ℕ} (h : GL (Fin N) (w.adicCompletion k)) : ℕ :=
  (MulAction.orbit (RamanujanSelberg.KO w N) (h : GL (Fin N) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w N)).ncard

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
def IsBoundedHeckeData {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (n O : ℕ) (ν : (Bool × ℕ+) →₀ ℕ) {J : ℕ}
    (cc : Fin J → ℂ) (l : Fin J → List (GL (Fin (2 * n + 1)) (w.adicCompletion k))) : Prop :=
  (∀ j, ∀ h ∈ l j, (∀ a b, ‖(h.val a b : (LocalCorrespondence.lf w).K)‖ ≤ 1) ∧
    (MulAction.orbit (RamanujanSelberg.KO w (2 * n + 1)) (h : GL (Fin (2 * n + 1)) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w (2 * n + 1))).Finite) ∧
  (∀ j, ((l j).map fun h => ‖(h.val.det : (LocalCorrespondence.lf w).K)‖⁻¹).prod ≤ (locLen (LocalCorrespondence.lf w).q ν : ℝ)) ∧
  ∑ j, ‖cc j‖ * ((l j).map fun h => (cosetCountInDoubleCoset w h : ℝ)).prod ≤ (locLen (LocalCorrespondence.lf w).q ν : ℝ) ^ O

def SatakeExpansionSymmetricMonomial : Prop := SatakeG → ∀ n : ℕ, ∃ O : ℕ, ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k)
  (ϖ : (w.adicCompletion k)ˣ), RamanujanSelberg.Unif w ϖ → ∀ (sp : Prop) (ν : (Bool × ℕ+) →₀ ℕ),
  ∃ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (Bool × GL (Fin (2 * n + 1)) (w.adicCompletion k))),
    HeckeListBounded w (2 * n + 1) ϖ (locLen (LocalCorrespondence.lf w).q ν) J c l ((locLen (LocalCorrespondence.lf w).q ν : ℝ) ^ O) ∧
    ∀ a₁ a₂ : Fin (2 * n + 1) → ℂ, (∀ b, a₁ b ≠ 0) → (∀ b, a₂ b ≠ 0) →
      ∑ j, c j * ((l j).map fun p => sphericalHeckeEigenvalue₂ w (if p.1 then a₂ else a₁) p.2).prod = symMono sp a₁ a₂ ν

def InertMonomialSatakeExpansion : Prop := SatakeG → ∀ n : ℕ, ∃ O : ℕ, ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (sp : Prop), ¬ sp →
  ∀ ν : (Bool × ℕ+) →₀ ℕ, (∀ p ∈ ν.support, p.1 = false) → ∃ (J : ℕ) (cc : Fin J → ℂ)
    (l : Fin J → List (GL (Fin (2 * n + 1)) (w.adicCompletion k))),
    (∀ a : Fin (2 * n + 1) → ℂ, (∀ b, a b ≠ 0) → ∑ j, cc j * ((l j).map fun h => sphericalHeckeEigenvalue₂ w a h).prod = symMono sp a a ν) ∧
    IsBoundedHeckeData w n O ν cc l

def InertSatakeExpansionOfSplit : Prop := SatakeExpansionSymmetricMonomial → InertMonomialSatakeExpansion
end ArtinGalois.AutomorphicHeckeAnalysis.SatM
