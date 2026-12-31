import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.UniformLanglandsTriple
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
set_option autoImplicit false
open NumberField Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.EulerProductComparison
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW ArtinGalois.Aut ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs

variable {k : Fld} [NumberField k] [IsCMField k]

def dl (f : RamanujanSelberg.Form k) (w : RamanujanSelberg.Pl k) (m : ℕ+) : ℂ :=
  ((roots f w).map (· ^ (m : ℕ))).sum / (Real.sqrt ((m : ℕ) * (Ideal.absNorm w.asIdeal : ℝ) ^ (m : ℕ)) : ℂ)
def tm (f g : RamanujanSelberg.Form k) (z : ℂ) (x : RamanujanSelberg.Pl k × ℕ+) : ℂ :=
  dl f x.1 x.2 * conj (dl g x.1 x.2) * (((Ideal.absNorm x.1.asIdeal ^ (x.2 : ℕ) : ℕ) : ℂ)) ^ (-z)
def ls (f g : RamanujanSelberg.Form k) (w : RamanujanSelberg.Pl k) (z : ℂ) : ℂ := ∑' m : ℕ+, tm f g z (w, m)

def I0 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (f g : RamanujanSelberg.Form k), IsNormalizedForm f → IsNormalizedForm g →
  ∀ z : ℂ, 0 < z.re → Summable (tm f g z)
def I1 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ f g : RamanujanSelberg.Form k, IsNormalizedForm f → IsNormalizedForm g → ∃ η E, IsRankinSelbergFamily r f g η ∧ IsFin η (fun s => (s - 1) ^ δ f g) E
def I2 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (f g : RamanujanSelberg.Form k) η, IsNormalizedForm f → IsNormalizedForm g → IsRankinSelbergFamily r f g η → ∀ Φ, IsGeometricFrobeniusFamily Φ → ∀ w : RamanujanSelberg.Pl k, Unr w f.φ → Unr w g.φ →
    ∀ z : ℂ, 0 < z.re → Summable (fun m : ℕ+ => tm f g z (w, m)) ∧
      Complex.exp (ls f g w z) * (η.fin w).WeilDeligneLFactorInv (Φ w) (1 + z) = 1
def I3 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ R : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : RamanujanSelberg.Form k) η, IsNormalizedForm f → IsNormalizedForm g → f.n ≤ R → g.n ≤ R → IsRankinSelbergFamily r f g η →
    ∀ Φ, IsGeometricFrobeniusFamily Φ → ∀ w : RamanujanSelberg.Pl k, ∀ b : Bool, ∃ ρ : ℂ → ℂ, AnalyticOnNhd ℂ ρ {z | -1 / ((R : ℝ) ^ 2 + 1) ≤ z.re} ∧
      (∀ z : ℂ, 0 < z.re → ρ z = (if b then Complex.exp (ls f g w z) else 1) * (η.fin w).WeilDeligneLFactorInv (Φ w) (1 + z)) ∧
      ∀ z : ℂ, -1 / ((R : ℝ) ^ 2 + 1) ≤ z.re → ρ z ≠ 0 ∧ ‖ρ z‖ ≤ M ∧ ‖ρ z‖⁻¹ ≤ M
def I5 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], ∃ e : (places k).P ≃ RamanujanSelberg.Pl k × ℕ+,
  (∀ p, (e p).1 = wOf p ∧ ((e p).2 : ℕ) = deg p) ∧ (∀ p : (places k).P, bar (bar p) = p) ∧
  (∀ p p' : (places k).P, wOf p = wOf p' → pl p = pl p') ∧ (∀ p : (places k).P, nm p = Ideal.absNorm (wOf p).asIdeal ^ deg p) ∧
  ∀ v : (places k).V, ∀ p : (places k).P, pl p = v → wOf p = v.1 ∨ wOf p = conjOf v.1
def I6 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (M : ℝ), 1 ≤ M → ∀ e > (0 : ℝ), ∃ K : ℝ,
  ∀ f : RamanujanSelberg.Form k, IsNormalizedForm f → {w : RamanujanSelberg.Pl k | ¬ Unr w f.φ}.Finite ∧ M ^ {w : RamanujanSelberg.Pl k | ¬ Unr w f.φ}.ncard ≤ K * cond f ^ e

def UniformLocalLanglandsBridgeAssembly : Prop := I0 → I1 → I2 → I3 → I5 → I6 → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.PW.UniformLocalLanglandsBridge
def I0N : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → I0
def I1N : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → I1
def I2N : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.BaseChangeIntermediate.NearPar → I2
def I3N : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehBound → I3
def I6N : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → I6
end ArtinGalois.EulerProductComparison
