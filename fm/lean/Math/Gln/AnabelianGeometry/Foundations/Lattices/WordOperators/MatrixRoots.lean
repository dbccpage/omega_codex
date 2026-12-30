import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.SourceDigitWords

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet

def HMatRoots : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n rh : ℕ) (B : Matrix (Fin n) (Fin n) (PadicAlgCl p)) (γ : ℝ),
    (∀ i j, ‖B i j‖ ≤ 1) → (∀ i, 1 ≤ i → (B ^ i).rank = rh) → γ ≤ ‖B.charpoly.coeff (n - rh)‖ →
    ∃ b : Fin rh → PadicAlgCl p, (∀ i, ‖b i‖ ≤ 1) ∧ (∀ i, γ ≤ ‖b i‖) ∧
      ∀ m, 1 ≤ m → (B ^ m).trace = NewtonIdentityPowerSums.ps b m

def SourceMatrixBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X → Far X → Ind X →
    ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
    ∀ Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → TraceFormulaOnWittModel X om X.S Md →
    ∀ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)),
      WRing X om W0 → Mv.IsNonemptyWordModel → TrV X om W0 Mv → TgtV Mv → (∀ j, LetterConditionOnModels Md Mv (Slj X j) j) →
    ∃ C R c0 : ℕ, ∀ m, C < m → ∃ K1 : ℕ, ∀ ka, K1 ≤ ka →
    ∃ (wep : List (Idx X.J X.t → ℕ)) (wj : Fin X.J → List (Idx X.J X.t → ℕ)),
      wep ≠ [] ∧ (∀ j, wj j ≠ []) ∧
      (∀ l ∈ wep, ∀ idx, l idx < qq X) ∧ (∀ j, ∀ l ∈ wj j, ∀ idx, l idx < qq X) ∧
      (∀ j, ∀ l ∈ wj j, ∀ j', j' ≠ j → InBackground (qq X) (DigitBackgroundSet.prj j' l)) ∧
      (∀ j, ActsAsScaledRankOneIdempotent Mv ka c0 wep j) ∧
      (∀ j, DigitWordLettersInG X ((wj j).map (DigitBackgroundSet.prj j))) ∧ (∀ j, IdemAt Mv ka ((wj j).map (DigitBackgroundSet.prj j))) ∧
      ∀ f1 ga0 : List (Fin 3 → ℕ), (∀ l ∈ f1, ∀ w, l w < qq X) → (∀ l ∈ ga0, ∀ w, l w < qq X) →
        DigitWordLettersInG X ga0 → IsRankOneIdempotentWord Mv ka f1 → TgtBlk Mv ka m f1 (ga0 ++ f1) (fun j => (wj j).map (DigitBackgroundSet.prj j)) →
      ∀ n₀, ka ≤ n₀ → ∀ (N i : ℕ) (d : ℕ → Fin 3 → ℕ) (ta : ℕ) (c : Fin X.J → ℕ), 1 ≤ N →
        IsWordPattern X wep wj f1 (ga0 ++ f1) n₀ N i d ta c →
        ∃ (n' rh : ℕ) (B : Matrix (Fin n') (Fin n') (PadicAlgCl p)), rh ≤ R ∧
          (∀ i j, ‖B i j‖ ≤ 1) ∧ (∀ i, 1 ≤ i → (B ^ i).rank = rh) ∧
          ‖(p : PadicAlgCl p) ^ C‖ ≤ ‖B.charpoly.coeff (n' - rh)‖ ∧
          ∀ m', 1 ≤ m' → ∀ u : List (LetterTuple X), HasSourceDigitLetters u (uW X i.factorial d) →
          ∀ hst : ∀ x ∈ Md.L ka, (Md.ModelWordOperator ka u ^ m') x ∈ Md.L ka,
          ∃ tt : WittRingOfSource X om, LinearMap.trace _ _ ((Md.ModelWordOperator ka u ^ m').restrict hst) = Ideal.Quotient.mk _ tt ∧
            ‖(tt : PadicAlgCl p) - (B ^ m').trace‖ ≤ ‖(p : PadicAlgCl p) ^ ka‖

theorem hSrcMat_of (hR : HMatRoots) (hB : SourceMatrixBound) : HSrcMat := by
  intro p _ K _ X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK
  obtain ⟨C, R, c0, hC⟩ := hB p K X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK
  refine ⟨C, R, c0, fun m hm => ?_⟩
  obtain ⟨K1, hK1⟩ := hC m hm
  refine ⟨K1, fun ka hka => ?_⟩
  obtain ⟨wep, wj, s1, s2, s3, s4, s5, s6, s7, s8, hs⟩ := hK1 ka hka
  refine ⟨wep, wj, s1, s2, s3, s4, s5, s6, s7, s8, ?_⟩
  intro f1 ga0 t1 t2 t3 t4 t5 n₀ hn₀ N i d ta c hN hpat
  obtain ⟨n', rh, B, hrh, hB1, hBr, hBc, htr⟩ := hs f1 ga0 t1 t2 t3 t4 t5 n₀ hn₀ N i d ta c hN hpat
  obtain ⟨b, hb1, hbg, hbt⟩ := hR p n' rh B _ hB1 hBr hBc
  refine ⟨rh, b, hrh, hb1, hbg, fun m' hm' u hu hst => ?_⟩
  obtain ⟨tt, htt, hle⟩ := htr m' hm' u hu hst
  exact ⟨tt, htt, by rw [← hbt m' hm']; exact hle⟩

end WordOperatorStatements
end G
end PadicSections
