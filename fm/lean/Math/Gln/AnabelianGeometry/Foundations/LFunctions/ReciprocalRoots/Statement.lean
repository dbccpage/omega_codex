import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.NewtonBounds.Main
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity

noncomputable section

namespace PadicSections
namespace G
namespace WittIntegralReciprocalRoots

open KummerReductionSourceData HE

def WittVectorsIntegral : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (om : TeichmullerMapData k p) (Q : ℕ) (x : PadicAlgCl p),
    x ∈ TeichmullerWittSubring k om Q → ‖x‖ ≤ 1

def RootsLeaf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (L : Polynomial (PadicAlgCl p)) (sq : ℕ → PadicAlgCl p),
    L.natDegree ≤ r → L.coeff 0 = 1 → (∀ i, ‖L.coeff i‖ ≤ 1) →
    (∀ N : ℕ, 1 ≤ N → (N : PadicAlgCl p) * L.coeff N = ∑ m ∈ Finset.Icc 1 N, sq m * L.coeff (N - m)) →
    ∃ α : Fin r → PadicAlgCl p, (∀ i, ‖α i‖ ≤ 1) ∧ (∀ m, 1 ≤ m → NewtonIdentityPowerSums.ps α m = - sq m) ∧
      (∀ al : PadicAlgCl p, al ≠ 0 → L.eval al⁻¹ = 0 → ∃ i, α i = al) ∧
      (∀ i, α i ≠ 0 → L.eval (α i)⁻¹ = 0)

def ReciprocalRootsStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X → Far X → Ind X →
    ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
    ∀ Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → TraceFormulaOnWittModel X om X.S Md →
    ∀ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)),
      WRing X om W0 → Mv.IsNonemptyWordModel → TrV X om W0 Mv → TgtV Mv → (∀ j, LetterConditionOnModels Md Mv (Slj X j) j) →
    ∀ (r b₀ : ℕ) (Ex : ∀ n : ℕ, Finset (Fin 3 → ZMod (qq X ^ n - 1))), (∀ n, (Ex n).card ≤ b₀) →
    ∃ n : ℕ, 1 ≤ n ∧ ∃ a : Fin 3 → ZMod (qq X ^ n - 1), a ∉ Ex n ∧
    ∃ (κ s : ℕ) (b : Fin s → PadicAlgCl p) (μ : PadicAlgCl p) (ρ γ : ℝ),
      ‖((qq X ^ n : ℕ) : PadicAlgCl p)‖ < ρ ∧ ρ < 1 ∧ ρ < γ ∧
      (∀ i, ‖b i‖ ≤ 1) ∧ (∀ i, γ ≤ ‖b i‖) ∧ ‖μ‖ = ρ ∧
      ‖(p : PadicAlgCl p) ^ κ‖ < ‖((max (max r s) 2).factorial : PadicAlgCl p)‖ * ρ ^ (max (max r s) 2) ∧
      (∀ m, 1 ≤ m → m ≤ 2 →
        ‖- sm (K := RatFunc X.k) X.k om (FourPuncturePlaces X.k X.c) (qq X ^ n) m (fz X.k X.c fun w => (a w).val) - μ ^ m‖
          ≤ ‖(p : PadicAlgCl p) ^ κ‖) ∧
      (∀ m, 1 ≤ m → m ≤ max (max r s) 2 →
        ‖- sm (K := K) X.k om X.S (qq X ^ n) m (ba X n a) - NewtonIdentityPowerSums.ps b m‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖)


end WittIntegralReciprocalRoots
end G
end PadicSections
