import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.Tangent
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.FamilyFibres
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGalois.PadicLogIdentityTheorem
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.DualNumberPointsTangent ArtinGalois.DeRhamExtensionStatements

def PadicLogMulPrincipalUnits : Prop := ∀ x y : Qp p, ‖x - 1‖ < 1 → ‖y - 1‖ < 1 → padicLogarithm (x * y) = padicLogarithm x + padicLogarithm y

def WtZero : Prop :=
  ∀ (f : ℕ) (σ : Type) [Fintype σ] (L : Layer p f σ) (J : Set (ZMod f)), 0 < f → J ≠ .univ →
    ∃ (e : ℕ) (lam : Fin e → σ → Qp p),
      (∀ k w s τ, τ ∈ J → Over f s τ → HasWt (lamHom (L.π w) (lam k)) s 0) ∧
      (∀ lam' : σ → Qp p, (∀ w s τ, τ ∈ J → Over f s τ → HasWt (lamHom (L.π w) lam') s 0) →
        ∃ z : Fin e → Qp p, lam' = ∑ k, z k • lam k) ∧
      ∀ x : σ → ℚ_[p], (∀ k, ∑ i, lam k i * ((x i : ℚ_[p]) : Qp p) = 0) → x = 0

def expLin {C : Type} [Field C] {e : ℕ} (c : Fin e → C) : MvPowerSeries (Fin e) C :=
  fun m => ∏ i, c i ^ m i / ((m i).factorial : C)

def Tate {C : Type} [NormedField C] {e : ℕ} (a : MvPowerSeries (Fin e) C) : Prop :=
  Tendsto (fun m => ‖a m‖) cofinite (𝓝 0)

def Kummer6 : Prop :=
  ∀ (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C] (e : ℕ) (c : Fin e → C)
    (a b : MvPowerSeries (Fin e) C), Tate a → Tate b → b ≠ 0 →
    (∀ i, ‖c i‖ < ‖(p : C)‖ ^ (1 / ((p : ℝ) - 1))) → expLin c * b ^ p = a ^ p →
      ∀ i, ‖c i / p‖ < ‖(p : C)‖ ^ (1 / ((p : ℝ) - 1))

def CosetIdentityOfKummer : Prop := (∀ (q : ℕ) [Fact q.Prime], @PadicLogMulPrincipalUnits q _ ∧ @WtZero q _ ∧ @Kummer6 q _) → DeRhamFamilyPropositionB

def ZeroLocusIdentityOfKummer : Prop := (∀ (q : ℕ) [Fact q.Prime], @PadicLogMulPrincipalUnits q _ ∧ @WtZero q _ ∧ @Kummer6 q _) →
  ∀ (q : ℕ) [Fact q.Prime], @ZeroLocusCosetIdentity q _
end
end ArtinGalois.PadicLogIdentityTheorem
