import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.TargetDigitWords

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {W0 : Subring (PadicAlgCl p)}

def ActsAsScaledRankOneIdempotent (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)) (ka c0 : ℕ) (wep : List (Idx X.J X.t → ℕ))
    (j : Fin X.J) : Prop :=
  ∃ f' : List (Fin 3 → ℕ), (∀ l ∈ f', ∀ w, l w < qq X) ∧ IsRankOneIdempotentWord Mv ka f' ∧
    ∃ t : W0, ‖(p : PadicAlgCl p) ^ c0‖ ≤ ‖(t : PadicAlgCl p)‖ ∧
      ∀ uw uf : List (SiV X), HasTargetDigitLetters uw (wep.map (DigitBackgroundSet.prj j)) → HasTargetDigitLetters uf f' →
        ∀ x ∈ Mv.L ka, Mv.ModelWordOperator ka uw x =
          (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ ka}) t : TruncatedWittModel.PowerQuotientRing W0 (p : W0) ka) • Mv.ModelWordOperator ka uf x

def TargetSumsNearPowerBounded : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
    ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
    ∀ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)),
      WRing X om W0 → Mv.IsNonemptyWordModel → TrV X om W0 Mv → TgtV Mv →
    ∀ (ka m c0 : ℕ), 1 ≤ m → m + X.J * c0 < ka →
    ∀ (wep : List (Idx X.J X.t → ℕ)) (wj : Fin X.J → List (Idx X.J X.t → ℕ))
      (f1 f2 : List (Fin 3 → ℕ)) (n₀ : ℕ), ka ≤ n₀ →
      (∀ l ∈ wep, ∀ idx, l idx < qq X) → (∀ j, ∀ l ∈ wj j, ∀ idx, l idx < qq X) →
      (∀ l ∈ f1, ∀ w, l w < qq X) → (∀ l ∈ f2, ∀ w, l w < qq X) →
      (∀ j, ActsAsScaledRankOneIdempotent Mv ka c0 wep j) →
      IsRankOneIdempotentWord Mv ka f1 → TgtBlk Mv ka m f1 f2 (fun j => (wj j).map (DigitBackgroundSet.prj j)) →
    ∀ (N i : ℕ) (d : ℕ → Fin 3 → ℕ) (ta : ℕ) (c : Fin X.J → ℕ), 1 ≤ N →
      IsWordPattern X wep wj f1 f2 n₀ N i d ta c →
      ∃ μ : PadicAlgCl p, ‖(p : PadicAlgCl p) ^ (m + X.J * c0)‖ ≤ ‖μ‖ ∧
        ‖μ‖ ≤ ‖(p : PadicAlgCl p) ^ m‖ ∧
        ‖((qq X ^ i.factorial : ℕ) : PadicAlgCl p)‖ < ‖μ‖ ∧
        ∀ m', 1 ≤ m' → m' ≤ 2 →
          ‖- sm (K := RatFunc X.k) X.k om (FourPuncturePlaces X.k X.c) (qq X ^ i.factorial) m'
              (fz X.k X.c fun w => (aOf X i.factorial d w).val) - μ ^ m'‖ ≤ ‖(p : PadicAlgCl p) ^ ka‖

def SourceWordBoundsWithConstant : Prop :=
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
        ∃ (s : ℕ) (b : Fin s → PadicAlgCl p), s ≤ R ∧ (∀ i, ‖b i‖ ≤ 1) ∧
          (∀ i, ‖(p : PadicAlgCl p) ^ C‖ ≤ ‖b i‖) ∧
          ∀ m', 1 ≤ m' →
            ‖- sm (K := K) X.k om X.S (qq X ^ i.factorial) m' (ba X i.factorial (aOf X i.factorial d))
                - NewtonIdentityPowerSums.ps b m'‖ ≤ ‖(p : PadicAlgCl p) ^ ka‖

theorem fixedWordsExistence_of2 (hT : TargetSumsNearPowerBounded) (hW : TargetIdempotentWordExists) (hS : SourceWordBoundsWithConstant) (hN : PadicNormLevelBound) : WittIntegralReciprocalRoots.FixedWordsExistence := by
  intro p _ K _ X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK r
  obtain ⟨C, R, c0, hSR⟩ := hS p K X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK
  obtain ⟨hp0, hp1, hNk⟩ := hN p
  obtain ⟨K1, hK1⟩ := hSR (C + 1) (Nat.lt_succ_self C)
  obtain ⟨K2, hK2⟩ := hNk (max (max r R) 2) (C + 1 + X.J * c0)
  obtain ⟨wep, wj, s1, s2, s3, s4, s5, s6, s7, s8, hsrc⟩ := hK1 (K1 + K2 + C + X.J * c0 + 2) (by omega)
  have g1 : ∀ j, (wj j).map (DigitBackgroundSet.prj j) ≠ [] := fun j => by simpa using s2 j
  have g2 : ∀ j, ∀ l ∈ (wj j).map (DigitBackgroundSet.prj j), ∀ w, l w < qq X := by
    intro j l hl w
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact s4 j l' hl' _
  obtain ⟨f1, ga0, t1, t2, t3, t4, t5⟩ := hW p K X hX om hA W0 Mv hW0 h2 h4 h5
    (K1 + K2 + C + X.J * c0 + 2) (C + 1) (by omega) (by omega) (fun j => (wj j).map (DigitBackgroundSet.prj j)) g1 g2 s7 s8
  have t12 : ∀ l ∈ ga0 ++ f1, ∀ w, l w < qq X := by
    intro l hl w
    rcases List.mem_append.1 hl with h | h
    · exact t2 l h w
    · exact t1 l h w
  refine ⟨K1 + K2 + C + X.J * c0 + 2, wep, wj, f1, ga0 ++ f1, s1, s2, s3, s4, t1, t12, s5, ?_⟩
  intro N i d ta c hN1 hpat
  obtain ⟨μ, hμ1, hμ2, hq, htg⟩ := hT p K X hX om hA W0 Mv hW0 h2 h4 h5 (K1 + K2 + C + X.J * c0 + 2)
    (C + 1) c0 (by omega) (by omega) wep wj f1 (ga0 ++ f1) (K1 + K2 + C + X.J * c0 + 2) le_rfl
    s3 s4 t1 t12 s6 t4 t5 N i d ta c hN1 hpat
  obtain ⟨s, b, hsR, hb1, hbC, hsr⟩ := hsrc f1 ga0 t1 t2 t3 t4 t5 (K1 + K2 + C + X.J * c0 + 2) le_rfl
    N i d ta c hN1 hpat
  have hpm : ‖(p : PadicAlgCl p) ^ (C + 1)‖ < ‖(p : PadicAlgCl p) ^ C‖ := by
    rw [norm_pow, norm_pow]
    exact pow_lt_pow_right_of_lt_one₀ hp0 hp1 (by omega)
  have hp1' : ‖(p : PadicAlgCl p) ^ (C + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hp1 (by omega)
  refine ⟨K1 + K2 + C + X.J * c0 + 2, s, b, μ, ‖μ‖, ‖(p : PadicAlgCl p) ^ C‖, hq,
    lt_of_le_of_lt hμ2 hp1', lt_of_le_of_lt hμ2 hpm, hb1, hbC, rfl,
    ?_, htg, fun m' hm' _ => hsr m' hm'⟩
  have hk := hK2 (K1 + K2 + C + X.J * c0 + 2) (by omega) (max (max r s) 2) (by omega)
  refine lt_of_lt_of_le hk ?_
  gcongr

end WordOperatorStatements
end G
end PadicSections
