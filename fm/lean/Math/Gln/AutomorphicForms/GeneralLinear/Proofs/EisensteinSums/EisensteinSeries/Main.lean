import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.LeftVerticalLine
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FiniteSeries.CharacterTriviality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSumOfSystems
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinCutoff (near_mono)
open GeneralLinearForms.Proofs₂.FiniteSeriesCharacterTriviality (modulus_mul₉)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem line_mono (ht : St_ht) {c : k} {S : Finset (Pl k)} {a b : Sys k} {l : ℕ} {ω ω' : (Ad k)ˣ → ℂ} {M M' : (Ad k)ˣ} {ε ε' : ℝ} {Wf : ℂ → GL (Fin n) (EE k) → ℂ} {R C C' : ℝ} {r r' : ℕ} {E : ℂ → G k n → ℂ} {cc : ℂ → ℂ}
    (L : VerticalLineFamilyData c S a b l ω ω' M ε Wf R C r E cc) (hM : ∀ v, ‖pv v M'.val‖ ≤ ‖pv v M.val‖) (hε : ε' ≤ ε) (hC : |C| ≤ C') (hr : r ≤ r') : VerticalLineFamilyData c S a b l ω ω' M' ε' Wf R C' r' E cc :=
  ⟨L.cont, fun z hz g => by
    have g1 := ((ht k n).one g).1
    calc _ ≤ C * hh g ^ r := L.le z hz g
      _ ≤ C' * hh g ^ r' := mul_le_mul ((le_abs_self _).trans hC) (pow_le_pow_right₀ g1 hr) (pow_nonneg (zero_le_one.trans g1) _) ((abs_nonneg _).trans hC),
    L.inv, fun z hz y g hy => L.lev z hz y g (near_mono hy hM), L.sat, L.cen, L.cge, fun z hz t ht' => L.wh z hz t (ht'.trans hε)⟩
theorem wf_mono {ε ε' : ℝ} {Wf : ℂ → GL (Fin n) (EE k) → ℂ} (h : WhittakerFamilyData ε Wf) (h0 : 0 < ε') (hε : ε' ≤ ε) : WhittakerFamilyData ε' Wf :=
  ⟨h0, fun t ht => h.ent t (ht.trans hε), fun R => by
    obtain ⟨B, hB⟩ := h.bd R
    exact ⟨B, fun z t hz ht => hB z t hz (ht.trans hε)⟩, fun z => (h.cont z).mono fun t ht => le_trans ht hε, h.ne⟩

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → GodementJacquet.St_ht → St_line → LeftVerticalLineFamily → AutomorphicOfTwoVerticalLines → AutomorphicOfThreeLinesData → WhittakerRays.FunctionForSumOfSystems := by
  intro _ _ ht hl hlM hG hT k _ _ _ _ i l c S a b Φ Φ' hne hU hA hA'
  rcases Nat.eq_zero_or_pos (i + l) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ l = 0 := by omega
    refine ⟨Φ, hA.mg, hA.inv, hA.cen, hA.lev, fun u hu => ?_, hA.one⟩
    have : b u = 0 := Multiset.card_eq_zero.1 (hA'.sat u hu).1.1
    show Sat u Φ (a u + b u) ∧ (0 : ℂ) ∉ a u + b u
    rw [this, add_zero]; exact hA.sat u hu
  · obtain ⟨m, hm⟩ : ∃ m, i + l = m + 1 := ⟨i + l - 1, by omega⟩
    choose ω hω using hA.cen
    choose ω' hω' using hA'.cen
    obtain ⟨M₁, ε₁, Wf₁, R₁, m1, w1, H1⟩ := hl k i l (m + 1) c S a b Φ Φ' ω ω' hm.symm hne hU hA hA' hω hω'
    obtain ⟨M₂, ε₂, Wf₂, R₂, m2, w2, H2⟩ := hlM k i l (m + 1) c S a b Φ Φ' ω ω' hm.symm hne hU hA hA' hω hω'
    obtain ⟨C₁, r₁, E₁, cc₁, L1⟩ := H1 (max (max R₁ R₂) 1) (le_trans (le_max_left _ _) (le_max_left _ _))
    obtain ⟨C₂, r₂, E₂, cc₂, L2⟩ := H2 (max (max R₁ R₂) 1) (le_trans (le_max_right _ _) (le_max_left _ _))
    have n1 : ∀ v, ‖pv v (M₁ * M₂).val‖ ≤ ‖pv v M₁.val‖ := fun v => by
      rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (m2.2.1 v)
    have n2 : ∀ v, ‖pv v (M₁ * M₂).val‖ ≤ ‖pv v M₂.val‖ := fun v => by
      rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (m1.2.1 v)
    have e0 : 0 < min ε₁ ε₂ := lt_min w1.pos w2.pos
    have R0 : 0 < max (max R₁ R₂) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨Gl, F, W, D, T⟩ := hG k m l c S a b ω ω' (M₁ * M₂) (min ε₁ ε₂) Wf₁ Wf₂ (max (max R₁ R₂) 1) (max |C₁| |C₂|) (max r₁ r₂) E₁ E₂ cc₁ cc₂ hne hU R0 (modulus_mul₉ m1 m2)
      (fun u hu => ⟨by rw [Multiset.card_add, (hA.sat u hu).1.1, (hA'.sat u hu).1.1, hm], (hA.sat u hu).2, (hA'.sat u hu).2⟩)
      (wf_mono w1 e0 (min_le_left _ _)) (wf_mono w2 e0 (min_le_right _ _))
      (line_mono ht L1 n1 (min_le_left _ _) (le_max_left _ _) (le_max_left _ _)) (line_mono ht L2 n2 (min_le_right _ _) (le_max_right _ _) (le_max_right _ _))
    rw [hm]
    exact hT k (m + 1) c S a b _ Gl F W D (by exact_mod_cast R0) (fun u hu => ⟨(hA.sat u hu).2, (hA'.sat u hu).2⟩) T

end GeneralLinearForms.Proofs₂.EisensteinSumOfSystems
