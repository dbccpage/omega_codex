import Gln.AutomorphicForms.GeneralLinear.RankinSelbergFunctionalEquation.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.ConverseData.WhittakerCoefficient
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergUnfolding.LogDeterminantNearIdentity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelRankinSelbergEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem leftFactor_sum_eq_prod {ι : Type} (t : Finset ι) (L : ι → Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductLeft ℝ (∑ i ∈ t, L i) s = ∏ i ∈ t, GaussianGammaProductLeft ℝ (L i) s := by
  induction t using Finset.induction_on with
  | empty => simp [GaussianGammaProductLeft]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]; simp [GaussianGammaProductLeft]

theorem rightFactor_sum_eq_prod {ι : Type} (t : Finset ι) (L : ι → Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductRight ℝ (∑ i ∈ t, L i) s = ∏ i ∈ t, GaussianGammaProductRight ℝ (L i) s := by
  induction t using Finset.induction_on with
  | empty => simp [GaussianGammaProductRight]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]; simp [GaussianGammaProductRight]

theorem card_T (β L : (k →+* ℂ) → List CharacterEntry) (hβ : ∀ τ, (β τ).length = m + 1) (hL : ∀ τ, (L τ).length = m) :
    (∑ τ, ArchimedeanWhittaker.entrySums (β τ) (L τ)).card = Module.finrank ℚ k * ((m + 1) * m) := by
  rw [Multiset.card_sum]
  have : ∀ τ ∈ (Finset.univ : Finset (k →+* ℂ)), (ArchimedeanWhittaker.entrySums (β τ) (L τ)).card = (m + 1) * m := fun τ _ => by
    simp only [ArchimedeanWhittaker.entrySums, Multiset.card_map, Multiset.card_product, Multiset.coe_card, hβ τ, hL τ]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, smul_eq_mul]

theorem tensor_map_inv₂ (a b : Multiset ℂ) : (ten a b).map (·⁻¹) = ten (a.map (·⁻¹)) (b.map (·⁻¹)) := by
  unfold ten
  rw [Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun z _ => ?_
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun w _ => ?_
  simp [mul_comm]

theorem characterSignPow_ne_zero₂ (n : ℕ) (X : List CharacterEntry) : ArchimedeanRankinSelberg.characterSignPow ℝ n X ≠ 0 := by
  unfold ArchimedeanRankinSelberg.characterSignPow
  refine pow_ne_zero _ (List.prod_ne_zero fun h => ?_)
  obtain ⟨x, _, hx⟩ := List.mem_map.1 h
  revert hx
  refine mul_ne_zero (zpow_ne_zero _ ?_) (exp_ne_zero _)
  simp [cc]

theorem levelCondition_pow {S : Finset (Pl k)} {M : (Ad k)ˣ} (h : LevelCuts.IsModulusBelowDifferent S M) (e : ℕ) (he : 0 < e) : LevelCuts.IsModulusBelowDifferent S (M ^ e) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hp : ∀ v, ‖pv v (M ^ e).val‖ = ‖pv v M.val‖ ^ e := fun v => by rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]
  refine ⟨h1, ⟨by rw [Units.val_pow_eq_pow_val, map_pow, h2.1, one_pow], fun v => ?_, fun v hv => ?_⟩, fun D hD v hv => ?_⟩
  · rw [hp]; exact pow_le_one₀ (norm_nonneg _) (h2.2.1 v)
  · rw [hp, h2.2.2 v hv, one_pow]
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (h3 D hD v hv)
    rw [hp]
    exact pow_le_of_le_one (norm_nonneg _) (h2.2.1 v) he.ne'

theorem logNormDet_unipotent_mul_eq_zero (B : ConverseTheoremPreliminaries.St_base) {S : Finset (Pl k)} {N : (Ad k)ˣ} {y x : G k m} (hy : Uni y) (hx : Near S 0 N x) : lnd (y * x) = 0 := by
  rw [GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity.log_norm_det_unipotent_mul B.mat B.ln y x hy]
  exact GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity.log_norm_det_eq_zero_of_near (B.bas k) (B.ln k) N x ⟨hx.1, fun w hw => absurd (Set.mem_univ w) hw, hx.2.2⟩

theorem exists_za_eq_const_ne_zero (B : ConverseTheoremPreliminaries.St_base) {S : Finset (Pl k)} {N : (Ad k)ˣ} {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) {a₁ κ : G k m → ℂ} {za : ℂ → ℂ}
    (hZ : LevelCuts.IsNonnegativeFiniteZetaSum S a₁ κ za) (hE : LevelFunctionalEquation.Eqv S N χ κ)
    (hs : ∀ h, IsTrivialOffPlaces S h → a₁ h ≠ 0 → ∃ y x, Uni y ∧ IsTrivialOffPlaces S y ∧ Near S 0 N x ∧ h = y * x ∧
      a₁ h = psi (SymmetricFunctions.sup 0 y) * conj (χ (GeneralLinearGroup.det x)) * a₁ 1) (h1 : a₁ 1 ≠ 0) (hκ : κ 1 ≠ 0) :
    ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∀ s, za s = c₀ := by
  obtain ⟨N', c, y, hc, hz, hne⟩ := hZ
  refine ⟨((∑ j, if a₁ (y j) ≠ 0 then c j else 0 : ℝ) : ℂ) * (a₁ 1 * κ 1), mul_ne_zero ?_ (mul_ne_zero h1 hκ), fun s => ?_⟩
  · obtain ⟨j, hj, hj'⟩ := hne h1
    refine ofReal_ne_zero.2 (ne_of_gt (Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ _, by rw [if_pos hj']; exact hj⟩))
    split_ifs
    · exact (hc i).1
    · exact le_rfl
  · rw [hz, ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : a₁ (y j) = 0
    · rw [h0]; simp
    · rw [if_pos h0]
      obtain ⟨u, x, hu, hu', hx, e, e'⟩ := hs _ (hc j).2 h0
      rw [e', e, hE u x hu hu' hx, logNormDet_unipotent_mul_eq_zero B hu hx]
      have p1 : psi (SymmetricFunctions.sup 0 u) * conj (psi (SymmetricFunctions.sup 0 u)) = 1 := by
        rw [mul_conj, normSq_eq_norm_sq, (B.psi k).2.1]; simp
      have p2 : conj (χ (GeneralLinearGroup.det x)) * χ (GeneralLinearGroup.det x) = 1 := by
        rw [mul_comm, mul_conj, normSq_eq_norm_sq, hχ.abs]; simp
      simp only [ofReal_zero, mul_zero, exp_zero, mul_one]
      linear_combination (c j : ℂ) * a₁ 1 * κ 1 * (conj (χ (GeneralLinearGroup.det x)) * χ (GeneralLinearGroup.det x)) * p1 + (c j : ℂ) * a₁ 1 * κ 1 * p2

end GeneralLinearForms.Proofs₂.LevelRankinSelbergEquation
