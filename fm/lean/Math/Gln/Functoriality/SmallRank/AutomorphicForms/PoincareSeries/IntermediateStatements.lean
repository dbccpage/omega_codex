import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.SymplecticBasic
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Telescoping
open NumberField IsDedekindDomain Matrix MeasureTheory
noncomputable section
namespace AdelicSymplecticBasics

def StFrames : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ)
    (𝓕 : Frames F S0 n), 1 ≤ n → LeviPartRealBound 𝓕 → ∃ fr : CellEstimates.Frames S0 n 𝓕.Lag, Compat 𝓕 fr

def StReal : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ)
    (wr : Mat n ℝ → ℂ) (κ κ' A' : ℝ), 1 ≤ n → RealTorusDecayBound wr κ → κ' < κ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ gL ∈ Sp n F, ∀ (T : ℕ) (g : SAdicSymplecticGroup F S0 n) (a : GL (Fin n) F) (w : InfinitePlace F), 1 ≤ T →
      ‖wr ((siegelLeviBlockMatrix a * gL).map (re w) * scalarLeviMatrix n ℝ T * (g.1 w).val)‖ ≤ C * ∏ i : Fin n,
        (CellEstimates.realTorusAbs gL.toBlocks₂₁ gL.toBlocks₂₂ T (archimedeanComponent₂ g) (re w) a.val i ^ (n - i.1) *
          min (CellEstimates.realTorusAbs gL.toBlocks₂₁ gL.toBlocks₂₂ T (archimedeanComponent₂ g) (re w) a.val i)
            (CellEstimates.realTorusAbs gL.toBlocks₂₁ gL.toBlocks₂₂ T (archimedeanComponent₂ g) (re w) a.val i)⁻¹ ^ κ' *
          if i.1 + 1 = n then
            (1 + CellEstimates.realTorusAbs gL.toBlocks₂₁ gL.toBlocks₂₂ T (archimedeanComponent₂ g) (re w) a.val i) ^ (-A') else 1)

def StFinS : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ)
    (𝓕 : Frames F S0 n) (v : S0) (wv : Mat n (Fv F v) → ℂ) (B : ℝ), LocalWhittakerBound wv → ∃ C : ℝ, 1 ≤ C ∧
    ∀ L (T : ℕ) (g : Sp n (Fv F v)) (a : GL (Fin n) F), IsPrimeToPlaces S0 T → (∀ i j, ‖g.val i j‖ ≤ B) →
      ‖wv ((siegelLeviBlockMatrix a * 𝓕.g L).map (toV v.1) * scalarLeviMatrix n _ T * g.val)‖ ≤ C ∧
      (wv ((siegelLeviBlockMatrix a * 𝓕.g L).map (toV v.1) * scalarLeviMatrix n _ T * g.val) ≠ 0 →
        ∀ k < n, C⁻¹ ≤ CellEstimates.wedgeF v.1 a.val k ∧ CellEstimates.wedgeF v.1 a.val k ≤ C)

def StW1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ)
    (𝓕 : Frames F S0 n) (W : 𝓕.Lag → ℝ → GL (Fin n) F → ℂ) (b1 : ℝ), 0 ≤ b1 → W1 𝓕 W b1 →
    (∃ Cv : Pl F → ℝ, {v | Cv v ≠ 1}.Finite ∧ ∀ L t a, W L t a ≠ 0 →
      ∀ v ∉ S0, ∀ i j : Fin n, j.1 = i.1 + 1 → CellEstimates.finiteTorusAbs v a.val i / CellEstimates.finiteTorusAbs v a.val j ≤ Cv v) ∧
    ∃ C : ℝ, ∀ L t a, ‖W L t a‖ ≤ C * (∏ᶠ (v : Pl F) (_ : v ∉ S0),
      ∏ i, max (CellEstimates.finiteTorusAbs v a.val i) (CellEstimates.finiteTorusAbs v a.val i)⁻¹) ^ b1
end AdelicSymplecticBasics

namespace CellEstimates
def StFubini : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S : Finset (FinitePrime F)) (n : ℕ)
    (𝓛 P : Type) [TopologicalSpace P] (fr : Frames S n 𝓛) (pa : Params F n P) (se : Series F n 𝓛 P)
    (b₁ κ' ς e : ℝ), 1 ≤ n → 0 ≤ b₁ → 0 ≤ ς → (e = 1 ∨ e = -1) →
    ς + db n (Module.finrank ℚ F) b₁ ≤ κ' → se.Bounds fr pa b₁ κ' → ∀ L T y p, IsPrimeToExceptionalSet S T →
    se.coef S pa e ς L T y p = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      ∑' a : {a // a ∈ se.reps ∧ ∀ i : Fin n, i.1 + 1 = n → a i = y},
        se.w L T a p * dJ n e ς se.Γ (fun t => se.W L t a) (finiteAbsOutside S a.1.det)
          (pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F)) t

def StSums : Prop :=
  ∀ (n d : ℕ) (b : ℝ), 1 ≤ n → 0 ≤ b → ∃ ς₀ : ℝ, ∀ ς ≥ ς₀,
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S : Finset (FinitePrime F)),
      Module.finrank ℚ F = d → ∀ (𝓛 P : Type) [TopologicalSpace P] (fr : Frames S n 𝓛)
      (pa : Params F n P),
      (∀ (aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ) (cA : 𝓛 → ℕ → (Fin n → F) → P → ℂ),
        FrameIndicatorProperties fr aA → Lemma42 fr pa 1 ς b cA → ∀ T r' N p, IsPrimeToExceptionalSet S T → PrimeTo S N →
        Summable fun Ly : 𝓛 × (Fin n → F) => aA Ly.1 r' N Ly.2 * cA Ly.1 T Ly.2 p) ∧
      ∀ (ψ : Psi S) (cB : 𝓛 → ℕ → (Fin n → F) → P → ℂ) (γ₀ : ℂ) (μ : 𝓛 → (Fin n → F) → ℂ),
        ψ.Good → (∀ L y, ‖μ L y‖ = 1) → Lemma42 fr pa (-1) ς b cB →
        ∀ T r' N p, IsPrimeToExceptionalSet S T → PrimeTo S N →
        Summable fun Ly : {L // (fr.c L).det ≠ 0} × (Fin n → F) =>
          γ₀ * gauss ψ ((fr.c Ly.1)⁻¹ * fr.c' Ly.1) r' N Ly.2 *
            (μ Ly.1 Ly.2 * (finiteAbsOutside S (fr.c Ly.1).det ^ (-(1 / 2) : ℝ) : ℝ) *
              cB Ly.1 T (-(fr.c Ly.1 *ᵥ Ly.2)) p)
end CellEstimates
