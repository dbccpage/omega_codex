import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.TraceBoundStatement

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet

def HasTargetDigitLetters {K : Type} [Field K] {X : Src K} (u : List (SiV X)) (l : List (Fin 3 → ℕ)) : Prop :=
  u.map (fun a w => (a w).val) = l

def repeatedMiddleBlock (J : ℕ) (g : Fin J → List (Fin 3 → ℕ)) (N : ℕ) : List (Fin 3 → ℕ) :=
  (List.finRange J).flatMap (fun j => (List.replicate N (g j)).flatten)

def DigitWordLettersInG {K : Type} [Field K] (X : Src K) (l : List (Fin 3 → ℕ)) : Prop :=
  ∀ u : List (SiV X), HasTargetDigitLetters u l → ∀ a ∈ u, a ∈ GapLetters X

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {W0 : Subring (PadicAlgCl p)}

def IdemAt (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)) (ka : ℕ) (l : List (Fin 3 → ℕ)) : Prop :=
  ∀ u : List (SiV X), HasTargetDigitLetters u l → ∀ x ∈ Mv.L ka, Mv.ModelWordOperator ka u (Mv.ModelWordOperator ka u x) = Mv.ModelWordOperator ka u x

def IsRankOneIdempotentWord (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)) (ka : ℕ) (f1 : List (Fin 3 → ℕ)) : Prop :=
  f1 ≠ [] ∧ ∀ u : List (SiV X), HasTargetDigitLetters u f1 → (∀ a ∈ u, a ∈ BackgroundLetterSet X) ∧
    ∀ κ, 1 ≤ κ → κ ≤ ka → ∃ v ∈ Mv.L κ,
      ∃ φ : Mv.A κ →ₗ[TruncatedWittModel.PowerQuotientRing W0 (p : W0) κ] TruncatedWittModel.PowerQuotientRing W0 (p : W0) κ,
        φ v = 1 ∧ ∀ x ∈ Mv.L κ, Mv.ModelWordOperator κ u x = φ x • v

def TgtBlk (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)) (ka m : ℕ) (f1 f2 : List (Fin 3 → ℕ))
    (g : Fin X.J → List (Fin 3 → ℕ)) : Prop :=
  ∃ t : W0, ‖(t : PadicAlgCl p)‖ = ‖(p : PadicAlgCl p) ^ m‖ ∧
    ∀ N, 1 ≤ N → ∀ ub uf : List (SiV X), HasTargetDigitLetters ub (f1 ++ repeatedMiddleBlock X.J g N ++ f2) → HasTargetDigitLetters uf f1 →
      ∀ x ∈ Mv.L ka, Mv.ModelWordOperator ka ub x =
        (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ ka}) t : TruncatedWittModel.PowerQuotientRing W0 (p : W0) ka) • Mv.ModelWordOperator ka uf x

end WordOperatorStatements
end G
end PadicSections

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet

def TargetSumsNearPower : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
    ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
    ∀ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)),
      WRing X om W0 → Mv.IsNonemptyWordModel → TrV X om W0 Mv → TgtV Mv →
    ∀ (ka m : ℕ), 1 ≤ m → m < ka →
    ∀ (wep : List (Idx X.J X.t → ℕ)) (wj : Fin X.J → List (Idx X.J X.t → ℕ))
      (f1 f2 : List (Fin 3 → ℕ)) (n₀ : ℕ), ka ≤ n₀ →
      (∀ l ∈ wep, ∀ idx, l idx < qq X) → (∀ j, ∀ l ∈ wj j, ∀ idx, l idx < qq X) →
      (∀ l ∈ f1, ∀ w, l w < qq X) → (∀ l ∈ f2, ∀ w, l w < qq X) →
      (∀ l ∈ wep, ∀ j, InBackground (qq X) (DigitBackgroundSet.prj j l)) →
      IsRankOneIdempotentWord Mv ka f1 → TgtBlk Mv ka m f1 f2 (fun j => (wj j).map (DigitBackgroundSet.prj j)) →
    ∀ (N i : ℕ) (d : ℕ → Fin 3 → ℕ) (ta : ℕ) (c : Fin X.J → ℕ), 1 ≤ N →
      IsWordPattern X wep wj f1 f2 n₀ N i d ta c →
      ∃ μ : PadicAlgCl p, ‖μ‖ = ‖(p : PadicAlgCl p) ^ m‖ ∧
        ‖((qq X ^ i.factorial : ℕ) : PadicAlgCl p)‖ < ‖μ‖ ∧
        ∀ m', 1 ≤ m' → m' ≤ 2 →
          ‖- sm (K := RatFunc X.k) X.k om (FourPuncturePlaces X.k X.c) (qq X ^ i.factorial) m'
              (fz X.k X.c fun w => (aOf X i.factorial d w).val) - μ ^ m'‖ ≤ ‖(p : PadicAlgCl p) ^ ka‖

def TargetIdempotentWordExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
    ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
    ∀ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)),
      WRing X om W0 → Mv.IsNonemptyWordModel → TrV X om W0 Mv → TgtV Mv →
    ∀ (ka m : ℕ), 1 ≤ m → m < ka →
    ∀ g : Fin X.J → List (Fin 3 → ℕ), (∀ j, g j ≠ []) → (∀ j, ∀ l ∈ g j, ∀ w, l w < qq X) →
      (∀ j, DigitWordLettersInG X (g j)) → (∀ j, IdemAt Mv ka (g j)) →
    ∃ f1 ga0 : List (Fin 3 → ℕ), (∀ l ∈ f1, ∀ w, l w < qq X) ∧ (∀ l ∈ ga0, ∀ w, l w < qq X) ∧
      DigitWordLettersInG X ga0 ∧ IsRankOneIdempotentWord Mv ka f1 ∧ TgtBlk Mv ka m f1 (ga0 ++ f1) g

def SourceWordBounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X → Far X → Ind X →
    ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
    ∀ Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → TraceFormulaOnWittModel X om X.S Md →
    ∀ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)),
      WRing X om W0 → Mv.IsNonemptyWordModel → TrV X om W0 Mv → TgtV Mv → (∀ j, LetterConditionOnModels Md Mv (Slj X j) j) →
    ∃ C R : ℕ, ∀ m, C < m → ∃ K1 : ℕ, ∀ ka, K1 ≤ ka →
    ∃ (wep : List (Idx X.J X.t → ℕ)) (wj : Fin X.J → List (Idx X.J X.t → ℕ)),
      wep ≠ [] ∧ (∀ j, wj j ≠ []) ∧
      (∀ l ∈ wep, ∀ idx, l idx < qq X) ∧ (∀ j, ∀ l ∈ wj j, ∀ idx, l idx < qq X) ∧
      (∀ j, ∀ l ∈ wj j, ∀ j', j' ≠ j → InBackground (qq X) (DigitBackgroundSet.prj j' l)) ∧
      (∀ l ∈ wep, ∀ j, InBackground (qq X) (DigitBackgroundSet.prj j l)) ∧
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

def PadicNormLevelBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 0 < ‖(p : PadicAlgCl p)‖ ∧ ‖(p : PadicAlgCl p)‖ < 1 ∧
    ∀ R' m : ℕ, ∃ K2 : ℕ, ∀ ka, K2 ≤ ka → ∀ r', r' ≤ R' →
      ‖(p : PadicAlgCl p) ^ ka‖ < ‖(r'.factorial : PadicAlgCl p)‖ * ‖(p : PadicAlgCl p) ^ m‖ ^ r'

theorem fixedWordsExistence_of (hT : TargetSumsNearPower) (hW : TargetIdempotentWordExists) (hS : SourceWordBounds) (hN : PadicNormLevelBound) : WittIntegralReciprocalRoots.FixedWordsExistence := by
  intro p _ K _ X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK r
  obtain ⟨C, R, hSR⟩ := hS p K X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK
  obtain ⟨hp0, hp1, hNk⟩ := hN p
  obtain ⟨K1, hK1⟩ := hSR (C + 1) (Nat.lt_succ_self C)
  obtain ⟨K2, hK2⟩ := hNk (max (max r R) 2) (C + 1)
  obtain ⟨wep, wj, s1, s2, s3, s4, s5, s6, s7, s8, hsrc⟩ := hK1 (K1 + K2 + C + 2) (by omega)
  have g1 : ∀ j, (wj j).map (DigitBackgroundSet.prj j) ≠ [] := fun j => by simpa using s2 j
  have g2 : ∀ j, ∀ l ∈ (wj j).map (DigitBackgroundSet.prj j), ∀ w, l w < qq X := by
    intro j l hl w
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact s4 j l' hl' _
  obtain ⟨f1, ga0, t1, t2, t3, t4, t5⟩ := hW p K X hX om hA W0 Mv hW0 h2 h4 h5
    (K1 + K2 + C + 2) (C + 1) (by omega) (by omega) (fun j => (wj j).map (DigitBackgroundSet.prj j)) g1 g2 s7 s8
  have t12 : ∀ l ∈ ga0 ++ f1, ∀ w, l w < qq X := by
    intro l hl w
    rcases List.mem_append.1 hl with h | h
    · exact t2 l h w
    · exact t1 l h w
  refine ⟨K1 + K2 + C + 2, wep, wj, f1, ga0 ++ f1, s1, s2, s3, s4, t1, t12, s5, ?_⟩
  intro N i d ta c hN1 hpat
  obtain ⟨μ, hμ, hq, htg⟩ := hT p K X hX om hA W0 Mv hW0 h2 h4 h5 (K1 + K2 + C + 2) (C + 1)
    (by omega) (by omega) wep wj f1 (ga0 ++ f1) (K1 + K2 + C + 2) le_rfl s3 s4 t1 t12 s6 t4 t5
    N i d ta c hN1 hpat
  obtain ⟨s, b, hsR, hb1, hbC, hsr⟩ := hsrc f1 ga0 t1 t2 t3 t4 t5 (K1 + K2 + C + 2) le_rfl
    N i d ta c hN1 hpat
  refine ⟨K1 + K2 + C + 2, s, b, μ, ‖μ‖, ‖(p : PadicAlgCl p) ^ C‖, hq, ?_, ?_, hb1, hbC, rfl,
    ?_, htg, fun m' hm' _ => hsr m' hm'⟩
  · rw [hμ, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hp1 (by omega)
  · rw [hμ, norm_pow, norm_pow]
    exact pow_lt_pow_right_of_lt_one₀ hp0 hp1 (by omega)
  · rw [hμ]
    exact hK2 _ (by omega) _ (by omega)

end WordOperatorStatements
end G
end PadicSections
