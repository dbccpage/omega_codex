import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Sorting.SwapChains

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetExponentSorting
open GeneralLinearForms.Proofs₂.JacquetSwapChain GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

def Bd (L : List CharacterEntry) : ℝ := (((L : Multiset CharacterEntry).map (rA ℂ)).map fun z => 2 * ‖z‖ ^ 2).sum + (((L : Multiset CharacterEntry).map (rB ℂ)).map fun z => 2 * ‖z‖ ^ 2).sum
def IntegerParameterSqSum (L : List CharacterEntry) : ℤ := (L.map fun x => x.1 ^ 2).sum

lemma dd2 : (dd ℂ : ℂ) = 2 := by
  have : dd ℂ = 2 := Complex.finrank_real_complex
  rw [this]; norm_num

lemma sq_le (L : List CharacterEntry) : (IntegerParameterSqSum L : ℝ) ≤ Bd L := by
  unfold IntegerParameterSqSum Bd
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, ← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    have h1 : ((x.1 : ℤ) : ℂ) = rA ℂ x - rB ℂ x := by unfold rA rB; rw [dd2]; ring
    have h2 : ((x.1 : ℝ)) ^ 2 ≤ 2 * ‖rA ℂ x‖ ^ 2 + 2 * ‖rB ℂ x‖ ^ 2 := by
      have h3 : |(x.1 : ℝ)| = ‖rA ℂ x - rB ℂ x‖ := by rw [← h1]; simp
      have h4 := norm_sub_le (rA ℂ x) (rB ℂ x)
      rw [← sq_abs, h3]
      nlinarith [sq_nonneg (‖rA ℂ x‖ - ‖rB ℂ x‖), norm_nonneg (rA ℂ x - rB ℂ x), norm_nonneg (rA ℂ x), norm_nonneg (rB ℂ x)]
    rw [Int.cast_add, Int.cast_pow]
    linarith

theorem main : WhittakerPermutationUnlinked → ExponentSortingStep → ArchimedeanWhittaker.St_sort := by
  intro hsfr hsst μ c hSD hc L
  induction' hk : (⌊Bd L⌋ - IntegerParameterSqSum L).toNat using Nat.strong_induction_on with k ih generalizing L
  by_cases hl : ∃ x ∈ L, ∃ y ∈ L, IsLinkedBelow ℂ x y
  · obtain ⟨L₃, h1, h2, h3, h4, h5⟩ := hsst μ c hSD hc L hl
    have hB : Bd L₃ = Bd L := by unfold Bd; rw [h3, h4]
    have hlt : (⌊Bd L₃⌋ - IntegerParameterSqSum L₃).toNat < k := by
      rw [← hk, hB]
      have a1 : IntegerParameterSqSum L₃ ≤ ⌊Bd L⌋ := by rw [← hB]; exact Int.le_floor.mpr (sq_le L₃)
      have a2 : IntegerParameterSqSum L < IntegerParameterSqSum L₃ := h5
      omega
    obtain ⟨Φ, ⟨s1, s2, s3⟩, hΦ⟩ := ih _ hlt L₃ rfl
    refine ⟨Φ, ⟨s1.trans h3, s2.trans h4, s3⟩, fun L' hL' => ?_⟩
    have := hΦ L' hL'
    rw [h1] at this
    exact sub_trans this h2
  · push Not at hl
    refine ⟨(L : Multiset CharacterEntry), ⟨rfl, rfl, fun x hx y hy => hl x (by simpa using hx) y (by simpa using hy)⟩, fun L' hL' => ?_⟩
    exact hsfr μ c hSD hc L L' (Multiset.coe_eq_coe.mp hL') hl

end GeneralLinearForms.Proofs₂.JacquetExponentSorting
