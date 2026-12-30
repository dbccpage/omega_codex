import Gln.AutomorphicForms.GeneralLinear.AdditiveExponents.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.LevelFunctionalEquation.PairBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExponentPairFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LevelCuts GeneralLinearForms.LevelFunctionalEquation
open GeneralLinearForms.Proofs₂.LevelPairBounds (levelCondition_pow nle bd)

variable {k : Type} [Field k] [NumberField k]

theorem lt1 (hdif : AdelicAnalysis.St_dif) {S : Finset (Pl k)} {M : (Ad k)ˣ} (dq : IsModulusBelowDifferent S M) : ∀ v ∈ S, ‖pv v M.val‖ < 1 := by
  obtain ⟨D, hD⟩ := hdif k
  have D1 : ∀ v, 1 ≤ ‖pv v D.val‖ := fun v => by
    have := hD.2.1 v
    rw [map_units_inv, norm_inv] at this
    exact (inv_le_one₀ (norm_pos_iff.2 (D.isUnit.map _).ne_zero)).1 this
  exact fun v hv => (le_mul_of_one_le_right (norm_nonneg _) (D1 v)).trans_lt (dq.2.2 D hD v hv)

theorem below {S : Finset (Pl k)} {M M₁ : (Ad k)ˣ} (hM : IsModulus₂ S M) (lt : ∀ v ∈ S, ‖pv v M.val‖ < 1) (h₁ : IsModulus₂ S M₁) :
    ∃ e : ℕ, 0 < e ∧ ∀ v, ‖pv v (M ^ e).val‖ ≤ ‖pv v M₁.val‖ := by
  have ρ0 : ∀ v, 0 < ‖pv v M₁.val‖ := fun v => norm_pos_iff.2 (M₁.isUnit.map _).ne_zero
  have ex : ∀ v : Pl k, ∃ e : ℕ, v ∈ S → ‖pv v M.val‖ ^ e < ‖pv v M₁.val‖ := fun v => by
    by_cases c : v ∈ S
    · obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (ρ0 v) (lt v c)
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h c⟩
  choose e he using ex
  refine ⟨1 + ∑ v ∈ S, e v, by omega, fun v => ?_⟩
  by_cases c : v ∈ S
  · have le : e v ≤ 1 + ∑ v ∈ S, e v := (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) c).trans (Nat.le_add_left _ _)
    have := pow_le_pow_of_le_one (norm_nonneg _) (hM.2.1 v) le
    simpa using this.trans (he v c).le
  · have c' : v ∉ (S : Set (Pl k)) := c
    simp [hM.2.2 v c', h₁.2.2 v c']

theorem lev_mono {n : ℕ} {U U' : Set (Pl k)} {M M' : (Ad k)ˣ} {φ : G k n → ℂ} (h : Lev U M φ) (hU : U' ⊆ U) (le : ∀ v, ‖pv v M'.val‖ ≤ ‖pv v M.val‖) :
    Lev U' M' φ := fun y g hy =>
  h y g ⟨hy.1, fun v hv => hy.2.1 v fun c => hv (hU c), fun v => ⟨(hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans (le v)⟩⟩

theorem main : NumberFieldPlaces.St_q1 → ConverseTheoremPreliminaries.St_base → RankinSelbergIntegrals.St_ok0 → MatrixZetaIntegrals.St_T → LocalZetaFunction.ClassNonemptyWithParameters → LocalZetaFunction.LevelIffLocalLevel → LevelFunctionalEquation.ControlledLevelModelExists → LevelFunctionalEquation.St_tw → LevelFunctionalEquation.PartialRankinSelbergFunctionalEquation → AdditiveExponents.St_pad → AdditiveExponents.FormPairStatement := by
  intro h1 hB ok hT hcl hlj hmd htw hrs hpad k _ _ _ _ A S M hA dq un f g a b N fg pf pg ex hM1 pt
  obtain ⟨m, m0, φ, hφ⟩ := g
  simp only at fg pt ⊢
  have f0 := f.pos
  have lt := lt1 hB.dif dq
  obtain ⟨L, β, Φ, isL, ag, hβ⟩ := hpad k A S M hA dq un f a (m + 1 - f.n) pf
  obtain ⟨M₁, md₁, lv₁⟩ := ag.1.lev
  obtain ⟨e₁, p₁, le₁⟩ := below dq.2.1 lt md₁
  have lv := lev_mono lv₁ subset_rfl le₁
  obtain ⟨φ₂, M₂, cl₂, md₂, -, lv₂, -⟩ := hcl k ⟨m, m0, φ, hφ⟩ S b pg
  obtain ⟨e₂, p₂, le₂⟩ := below dq.2.1 lt md₂
  have lz : HasClassLevelOnPlaces S (M ^ e₂) ⟨m, m0, φ, hφ⟩ := fun v _ => ⟨φ₂, cl₂, (hlj k v _ _ _).1 (lev_mono lv₂ (Set.subset_univ _) le₂)⟩
  obtain ⟨L', κ, mk, isL'⟩ := hmd k A S (M ^ e₂) hA (levelCondition_pow dq p₂) un ⟨m, m0, φ, hφ⟩ b pg lz
  refine ⟨L, L', β, 1 + e₂ * (2 * m) + e₁ * 25 ^ m, isL, isL', fun τ => (hβ τ).2, fun j hj χ hχ => ?_⟩
  obtain ⟨N', a', χ', dp, cha, hN1⟩ := hT k N j S χ ex (by omega) hχ
  have le := fun t (tj : t ≤ j) => nle dq.2.1 dp.md hM1 hN1 tj
  obtain ⟨φ', hφ', κ', mk', eqv⟩ := htw k A S ((M ^ e₂) ^ (2 * m)) hA (levelCondition_pow (levelCondition_pow dq p₂) (by omega)) un m m0 φ hφ b L' κ N' a' χ' (DeepCharacters.dc χ) mk dp cha
    (by rw [← pow_mul]; exact le _ (by omega))
  have hl : ∀ τ, (β τ).length = f.n + (m + 1 - f.n) := fun τ => (hβ τ).1
  clear hβ lv₁
  generalize hp : f.n + (m + 1 - f.n) = p at Φ ag lv hl
  obtain rfl : p = m + 1 := by omega
  exact (hrs k A S (M ^ e₁) hA (levelCondition_pow dq p₁) un m m0 φ' hφ' _ _ β L' κ' Φ _ N' a' χ' hl ag lv
    (bd h1 ok pf _) mk' eqv dp (by rw [← pow_mul]; exact le _ (by omega))
    fun D hD u hu i i0 im => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by simpa using le 1 (by omega) u) (norm_nonneg _)) (pt D hD u hu i i0 im)).2

end GeneralLinearForms.Proofs₂.ExponentPairFunctionalEquation
