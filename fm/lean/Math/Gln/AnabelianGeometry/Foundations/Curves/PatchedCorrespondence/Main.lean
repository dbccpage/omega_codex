import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PatchedCorrespondence.AlmostAdditiveMaps
import Gln.AnabelianGeometry.Foundations.Curves.PatchedCorrespondence.Part04
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Reduction
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D
variable {l f r r' : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem norm_discEval_termCoordinates_le (T : Tm E S S') (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    IsAwayFromConstantTerms S' T.x T.e (S.C.ev (T.p 1).1 j 0) ∧ ‖S.C.ev (T.p 1).2 j 0‖ = 1 ∧
      ‖S.C.ev (T.p 1).1 j z - S.C.ev (T.p 1).1 j 0‖ < 1 ∧ ‖S.C.ev (T.p 1).2 j z - S.C.ev (T.p 1).2 j 0‖ < 1 ∧
      ‖S.C.ev (T.p 1).1 j 0‖ ≤ 1 := by
  have : IsUltrametricDist S.K := S.C.um.1
  have hR1 : ‖(T.p 1).1‖ ≤ 1 := (T.on 1).1.1
  have hR2 : ‖(T.p 1).2‖ ≤ 1 := (T.on 1).2.1.1
  have hx0 : ‖S.C.ev (T.p 1).1 j 0‖ ≤ 1 := by rw [discEval_centre_eq_constCoeff]; exact (norm_coeff_le_norm_laurent S.C _ j 0).trans hR1
  refine ⟨⟨hx0, fun j' hj' => ?_⟩, ?_, norm_discEval_sub_discEval_zero_lt_one S.C _ hR1 j hz, norm_discEval_sub_discEval_zero_lt_one S.C _ hR2 j hz, hx0⟩
  · have hU := (T.on 1).2.2.2.2 j' hj'
    rw [if_neg (by decide)] at hU
    have hB : (T.p 1).1 - S.C.c (S'.C.co T.x j' 0) ∈ S.C.B := sub_mem T.sh.2.2.2.1 (laurentConst_mem_B S.C _)
    have hn : ‖(T.p 1).1 - S.C.c (S'.C.co T.x j' 0)‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hR1 ?_)
      rw [norm_neg]
      exact (norm_laurentConst_le S.C _).trans ((norm_coeff_le_norm_laurent S'.C _ j' 0).trans T.sh.1.2.2.1)
    have h := norm_constCoeff_eq_one_of_unit S.C _ hB hn hU j
    rw [discEval_centre_eq_constCoeff]
    simpa [S.C.cs] using h
  · rw [discEval_centre_eq_constCoeff]
    exact norm_constCoeff_eq_one_of_unit S.C _ T.sh.2.2.2.2.2.1 hR2 T.sh.2.2.2.2.1 j

end D

theorem termOnPointDivisorFormula_holds : TermOnPointDivisorFormula := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' T J J' hIs
  obtain ⟨hUp, p, ⟨δR, hδR1, hR⟩, hC⟩ := hIs
  obtain ⟨δ', hδ'1, φU, hφ1, hφ2, hφ3⟩ := hUp (max δR 0) (max_lt hδR1 one_pos)
  refine ⟨δ', hδ'1, fun z n s hs hzs => ?_⟩
  have h2 := padicComplex_norm_two_eq_one₂ E.ok.1
  have hla : ‖(E.la : ℂ_[l])‖ ≤ 1 := norm_le_one_of_mem_integerSubring₂ k _ E.la.2
  let d : Fin (r + 1) × ℂ_[l] → Pt E.la.1 := fun q => if ‖q.2‖ < 1 then p q.1 q.2 - p q.1 0 else 0
  have hd : ∀ q, d q ∈ NearOriginSubgroup E.la.1 1 := by
    intro q
    by_cases hq : ‖q.2‖ < 1
    · simp only [d, if_pos hq]
      obtain ⟨hOf, hy0, hx, hy, hx0⟩ := norm_discEval_termCoordinates_le T q.1 hq
      exact sub_mem_nearOriginSubgroup_of_close h2 hla (hC q.1 0 (by simp)) (hC q.1 q.2 hq) hx0 hy0 hx hy
    · simp only [d, if_neg hq]; exact zero_mem _
  have hsum : (s.sum fun q m => m • (p q.1 q.2 - p q.1 0)) = s.sum fun q m => m • d q :=
    Finsupp.sum_congr fun q hq => by simp only [d, if_pos (hs q hq)]
  obtain ⟨hSg, h7⟩ := almostAdditive_finsupp_sum (NearOriginSubgroup E.la.1 1) (S'.C.toCe.G δ') φU (fun p hp p' hp' => (hφ1 p hp).2.2 p' hp') d hd s
  have hγ : E.γ (E.toSv.at (J z) n) - (s.sum fun q m => m • d q) ∈ NearOriginSubgroup E.la.1 (max δR 0) := by
    have h := hR z n s hs (by rw [hzs, sub_self]; exact zero_mem _)
    rw [hsum] at h
    exact nearOriginSubgroup_mono₃ _ (le_max_left _ _) h
  have hγ1 := nearOriginSubgroup_mono₃ _ (max_le hδR1.le zero_le_one) hγ
  have h1 := hφ2 (J z) n
  have h5 := (hφ1 _ hγ1).2.2 _ hSg
  rw [sub_add_cancel] at h5
  have h6 := (hφ1 _ hγ1).2.1 hγ
  have h8 : (s.sum fun q m => m • (φU (d q) + T.ep q.1 q.2)) ∈ S'.C.toCe.G δ' := by
    refine AddSubgroup.sum_mem _ fun q hq => AddSubgroup.zsmul_mem _ ?_ _
    have hq' := hs q hq
    simp only [d, if_pos hq']
    obtain ⟨hOf, hy0, hx, hy, hx0⟩ := norm_discEval_termCoordinates_le T q.1 hq'
    exact hφ3 _ _ _ _ _ _ (hC q.1 0 (by simp)) (hC q.1 q.2 hq') hOf hy0 hx hy
  have key : S'.at (J' (J z)) n + (s.sum fun q m => m • T.ep q.1 q.2) =
      (S'.at (J' (J z)) n - φU (E.γ (E.toSv.at (J z) n))) +
      (φU (E.γ (E.toSv.at (J z) n)) - φU (E.γ (E.toSv.at (J z) n) - s.sum fun q m => m • d q) - φU (s.sum fun q m => m • d q)) +
      φU (E.γ (E.toSv.at (J z) n) - s.sum fun q m => m • d q) +
      (φU (s.sum fun q m => m • d q) - s.sum fun q m => m • φU (d q)) +
      (s.sum fun q m => m • (φU (d q) + T.ep q.1 q.2)) := by
    simp only [smul_add, Finsupp.sum_add]
    abel
  rw [key]
  exact add_mem (add_mem (add_mem (add_mem h1 h5) h6) h7) h8

theorem LtL_OPb_holds (hPT : Patching₃) (hBS : CorrespondenceStatementB) (hD2 : D2) (hN2 : N2) : PatchingGivesCorrespondence :=
  LtL_OPb_of termOnPointDivisorFormula_holds hPT hBS hD2 hN2

end PadicSections.G.LocalCurveModels
