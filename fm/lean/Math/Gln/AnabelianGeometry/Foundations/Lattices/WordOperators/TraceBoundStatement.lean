import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ReciprocalRoots.Statement
import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.Pattern

noncomputable section

namespace PadicSections
namespace G
namespace WittIntegralReciprocalRoots

open KummerReductionSourceData HE DigitBackgroundSet

def FixedWordsExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X → Far X → Ind X →
    ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
    ∀ Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → TraceFormulaOnWittModel X om X.S Md →
    ∀ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)),
      WRing X om W0 → Mv.IsNonemptyWordModel → TrV X om W0 Mv → TgtV Mv → (∀ j, LetterConditionOnModels Md Mv (Slj X j) j) →
    ∀ r : ℕ, ∃ (n₀ : ℕ) (wep : List (Idx X.J X.t → ℕ)) (wj : Fin X.J → List (Idx X.J X.t → ℕ))
      (f1 f2 : List (Fin 3 → ℕ)),
      wep ≠ [] ∧ (∀ j, wj j ≠ []) ∧
      (∀ l ∈ wep, ∀ idx, l idx < qq X) ∧ (∀ j, ∀ l ∈ wj j, ∀ idx, l idx < qq X) ∧
      (∀ l ∈ f1, ∀ w, l w < qq X) ∧ (∀ l ∈ f2, ∀ w, l w < qq X) ∧
      (∀ j, ∀ l ∈ wj j, ∀ j', j' ≠ j → InBackground (qq X) (DigitBackgroundSet.prj j' l)) ∧
      ∀ (N i : ℕ) (d : ℕ → Fin 3 → ℕ) (ta : ℕ) (c : Fin X.J → ℕ), 1 ≤ N →
        IsWordPattern X wep wj f1 f2 n₀ N i d ta c →
        ∃ (κ s : ℕ) (b : Fin s → PadicAlgCl p) (μ : PadicAlgCl p) (ρ γ : ℝ),
          ‖((qq X ^ i.factorial : ℕ) : PadicAlgCl p)‖ < ρ ∧ ρ < 1 ∧ ρ < γ ∧
          (∀ i, ‖b i‖ ≤ 1) ∧ (∀ i, γ ≤ ‖b i‖) ∧ ‖μ‖ = ρ ∧
          ‖(p : PadicAlgCl p) ^ κ‖ < ‖((max (max r s) 2).factorial : PadicAlgCl p)‖ * ρ ^ (max (max r s) 2) ∧
          (∀ m, 1 ≤ m → m ≤ 2 →
            ‖- sm (K := RatFunc X.k) X.k om (FourPuncturePlaces X.k X.c) (qq X ^ i.factorial) m
                (fz X.k X.c fun w => (aOf X i.factorial d w).val) - μ ^ m‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖) ∧
          (∀ m, 1 ≤ m → m ≤ max (max r s) 2 →
            ‖- sm (K := K) X.k om X.S (qq X ^ i.factorial) m (ba X i.factorial (aOf X i.factorial d))
                - NewtonIdentityPowerSums.ps b m‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖)

theorem q_gt_two {K : Type} [Field K] (p : ℕ) (X : Src K) (hX : SrcAx p X) : 2 < qq X := by
  classical
  obtain ⟨hfin, -, -, h0, h1, -⟩ := hX
  letI := Fintype.ofFinite X.k
  have h3 : ({0, 1, X.c} : Finset X.k).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h1.symm]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨zero_ne_one, h0.symm⟩
  have hle := Finset.card_le_univ ({0, 1, X.c} : Finset X.k)
  rw [h3] at hle
  rw [qq, Nat.card_eq_fintype_card]; omega

theorem traceBound_of_hypotheses (hD : ∀ {K : Type} [Field K], D6c (K := K)) (hF : FixedWordsExistence) : ReciprocalRootsStatement := by
  intro p _ K _ X hX hFa hI om hA Md h1 h3 W0 Mv hW h2 h4 h5 hK r b₀ Ex hEx
  obtain ⟨n₀, wep, wj, f1, f2, g1, g2, g3, g4, g5, g6, g7, hfix⟩ :=
    hF p K X hX hFa hI om hA Md h1 h3 W0 Mv hW h2 h4 h5 hK r
  obtain ⟨N, hN, i, d, ta, c, hbad, hpat⟩ :=
    hD p X hX (q_gt_two p X hX) hFa hI wep wj f1 f2 n₀ b₀ Ex g1 g2 g3 g4 g5 g6 g7 hEx
  obtain ⟨κ, s, b, μ, ρ, γ, hh⟩ := hfix N i d ta c hN hpat
  exact ⟨i.factorial, Nat.factorial_pos i, aOf X i.factorial d, hbad, κ, s, b, μ, ρ, γ, hh⟩

end WittIntegralReciprocalRoots
end G
end PadicSections
