import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.SectionsAtPoint
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section G
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {Ω κ : Type} [Field Ω] [Field κ]
  {b : ConstantFieldWithResidueMap l Ω κ} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} {S : Sv P r} {S' : Sv P r'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)

theorem section_at_point_iff_evaluated_rows_eq_zero (hL1 : L1) (hL3 : L3) (W : DoubleSeries S S') (T : Set S.K) (hT : T ⊆ RationalOnDiscSubring S) {d : ℕ} (t : Fin (d + 1) → W.K) (u : W.K)
    (ν : Fin (r' + 1) → ℤ) (hL : IsLineDatum W.C T ρ t u ν) (n q G0 : ℕ) (hG : ∀ p ∈ S'.D.Γ, p.2 < G0) (hq : ∀ j', (n : ℤ) + ν j' + G0 ≤ q)
    (j : Fin (r + 1)) (z : Ω) (hz : ‖b.j z‖ < 1) (s : F') :
    IsTwistedSectionAtLevel S'.C (fun i => PT_ev W (t i) j (b.j z)) (PT_ev W u j (b.j z)) n (X'.ex s) ↔
      ∃ v : PoleGeneratorIndex S'.D q → Ω, s = GeneratorCombination X' q v ∧ ∀ e ∈ CoeffAndPolarRows X' W q t u n, ∑ p, S.C.ev (e p) j (b.j z) * b.j (v p) = 0 := by
  have hKB : ∀ x, (∀ j n, W.C.co x j n ∈ T) → x ∈ CoeffSubringSeries W.C S.C.B S.C.um.2.2.2 :=
    fun x hx => (mem_coeffSubringSeries _ _ _).mpr (fun j n => (Subring.mem_inf.mp (hT (hx j n))).1)
  obtain ⟨-, vl, yl, -, -, -, -, -, hc⟩ := id hL
  have htB : ∀ i, t i ∈ CoeffSubringSeries W.C S.C.B S.C.um.2.2.2 := fun i => hKB _ (fun j n => (hc j n).2.2.2 i)
  have huB := hKB u (fun j n => (hc j n).1)
  have hrows : ∀ v : PoleGeneratorIndex S'.D q → Ω,
      ((∀ i j' m, S'.C.co (X'.ex (GeneratorCombination X' q v) * PT_ev W (t i) j (b.j z) - S'.C.a (X'.ex (GeneratorCombination X' q v) * PT_ev W (t i) j (b.j z))) j' m = 0) ∧
        ∀ j' (m : ℕ), po (S'.C.co (X'.ex (GeneratorCombination X' q v) * PT_ev W u j (b.j z) * mo S'.C (fun _ => (n : ℤ)))) (j', m) = 0) ↔
      ∀ e ∈ CoeffAndPolarRows X' W q t u n, ∑ p, S.C.ev (e p) j (b.j z) * b.j (v p) = 0 := by
    intro v
    constructor
    · rintro ⟨h1, h2⟩ e (⟨i, j', m, rfl⟩ | ⟨j', m, rfl⟩)
      · simp only [eval_coeff_row X' hL1 hL3 W q _ _ (htB i) j hz]
        rw [← h1 i j' m, coeff_ex_sv_mul_sub_a_eq_sum X' hL3]
        exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)
      · simp only [eval_polar_row X' hL1 hL3 W q _ _ huB n j hz]
        rw [← h2 j' m]
        simp only [po, mul_assoc, coeff_ex_sv_mul_eq_sum]
        exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)
    · intro h
      refine ⟨fun i j' m => ?_, fun j' m => ?_⟩
      · have := h _ (Or.inl ⟨i, j', m, rfl⟩)
        simp only [eval_coeff_row X' hL1 hL3 W q _ _ (htB i) j hz] at this
        rw [coeff_ex_sv_mul_sub_a_eq_sum X' hL3, ← this]
        exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)
      · have := h _ (Or.inr ⟨j', m, rfl⟩)
        simp only [eval_polar_row X' hL1 hL3 W q _ _ huB n j hz] at this
        rw [← this]
        simp only [po, mul_assoc, coeff_ex_sv_mul_eq_sum]
        exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)
  have hSg : ∀ v : PoleGeneratorIndex S'.D q → Ω, IsTwistedSectionAtLevel S'.C (fun i => PT_ev W (t i) j (b.j z)) (PT_ev W u j (b.j z)) n (X'.ex (GeneratorCombination X' q v)) ↔
      ((∀ i j' m, S'.C.co (X'.ex (GeneratorCombination X' q v) * PT_ev W (t i) j (b.j z) - S'.C.a (X'.ex (GeneratorCombination X' q v) * PT_ev W (t i) j (b.j z))) j' m = 0) ∧
        ∀ j' (m : ℕ), po (S'.C.co (X'.ex (GeneratorCombination X' q v) * PT_ev W u j (b.j z) * mo S'.C (fun _ => (n : ℤ)))) (j', m) = 0) := by
    intro v
    simp only [IsTwistedSectionAtLevel, mem_A_iff_coeff_sub_eq_zero, (S'.C.ft _).2.1]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j' m => congrFun h2 (j', m)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, funext fun pp => h2 pp.1 pp.2⟩
  constructor
  · intro hS
    obtain ⟨v, rfl⟩ := exists_generatorCombination_of_poleBounded X' q q le_rfl s (poleBounded_of_section_at_point X' hL1 hL3 W T hT t u ν hL n q G0 hG hq j hz s hS)
    exact ⟨v, rfl, (hrows v).mp ((hSg v).mp hS)⟩
  · rintro ⟨v, rfl, hv⟩
    exact (hSg v).mpr ((hrows v).mpr hv)

theorem evaluatedRowsCutOutSections_holds (hL1 : L1) (hL3 : L3) : EvaluatedRowsCutOutSections := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X r' S' F' _ _ M' τ' X' W U T _ hT d t u ν hL n q G0 hG hq hU2 j z hz s
  subst hU2
  exact section_at_point_iff_evaluated_rows_eq_zero X' hL1 hL3 W T hT t u ν hL n q G0 hG hq j z hz s
end G
end PadicSections.G.LocalCurveModels.Q
