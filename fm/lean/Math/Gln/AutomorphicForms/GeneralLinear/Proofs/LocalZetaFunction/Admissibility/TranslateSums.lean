import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Admissibility.SatakeOfTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaSatakeTranslateSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.LocalZetaLinearCombination GeneralLinearForms.Proofs₂.LocalModelTranslateLevel GeneralLinearForms.Proofs₂.ClassClosureUnderAction

theorem mul_pow_le_abs_mul_pow_mul_pow (C : ℝ) (r : ℕ) (A B D : ℝ) (hD : 1 ≤ D) (h : D ≤ A * B) : C * D ^ r ≤ |C| * B ^ r * A ^ r := by
  calc C * D ^ r ≤ |C| * D ^ r := mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (by linarith) r)
    _ ≤ |C| * (A * B) ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h r) (abs_nonneg C)
    _ = |C| * B ^ r * A ^ r := by rw [mul_pow]; ring

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → GodementJacquet.St_ht → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → RecurrencesAndSeparation.CoefficientTranslationLinearity → TranslateSumStaysAutomorphic := by
  intro _ hcmp hht _ _ _ _ _ _ hmodv _ hkcj _ _ k _ _ _ v n c S a Φ m hvS hAA hone
  obtain ⟨r, hΦc, C, hC⟩ := hAA.mg
  refine ⟨⟨r, ?_, ∑ x ∈ m.support, ‖m x‖ * (|C| * hh (finitePlaceEmbedding v x) ^ r), fun g => ?_⟩, fun γ g hγ => ?_, fun z => ?_, ?_, fun u hu => ⟨satake_localMeasureAction hcmp v u (fun h => hu (h ▸ hvS)) m Φ _ (hAA.sat u hu).1, (hAA.sat u hu).2⟩, hone⟩
  · have : aJ v m Φ = fun a => ∑ i ∈ m.support, (m i • Φ ∘ fun x => x * finitePlaceEmbedding v i) a := by
      funext g; rw [aJE]; rfl
    rw [this]
    exact continuous_finset_sum _ fun x _ => (hΦc.comp (continuous_mul_const (finitePlaceEmbedding v x))).const_smul (m x)
  · rw [aJE, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 : 1 ≤ hh g := ((hht k n).one g).1
    have h2 : 1 ≤ hh (finitePlaceEmbedding v x : G k n) := ((hht k n).one _).1
    have h3 : 1 ≤ hh (g * finitePlaceEmbedding v x) := ((hht k n).one _).1
    have h4 := ((hht k n).one g).2.2.2 (finitePlaceEmbedding v x)
    exact (hC _).trans (mul_pow_le_abs_mul_pow_mul_pow C r _ _ _ h3 h4)
  · rw [aJE, aJE]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc, hAA.inv γ _ hγ]
  · obtain ⟨w, hw⟩ := hAA.cen z
    refine ⟨w, fun g => ?_⟩
    rw [aJE, aJE, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc, hw]; ring
  · obtain ⟨M, hMd, hLev⟩ := hAA.lev
    have ht : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
    have ht1 : ‖pv v M.val‖ ≤ 1 := hMd.2.1 v
    choose tx htx0 _ htx using fun x : GL (Fin n) (v.adicCompletion k) => hkcj k v n (pv v M.val) x⁻¹ ht
    obtain ⟨t₂, ht₂, hle₂⟩ := exists_ne_zero_norm_le_finset m.support tx fun x _ => htx0 x
    obtain ⟨t₃, ht₃, h32, h31⟩ : ∃ t₃ : v.adicCompletion k, t₃ ≠ 0 ∧ ‖t₃‖ ≤ ‖t₂‖ ∧ ‖t₃‖ ≤ 1 := by
      rcases le_total ‖t₂‖ ‖pv v M.val‖ with h | h
      · exact ⟨t₂, ht₂, le_rfl, h.trans ht1⟩
      · exact ⟨_, ht, h, ht1⟩
    obtain ⟨Mt, hMt, hMtv⟩ := hmodv k v t₃ ht₃ h31
    have hnm : ∀ w, ‖pv w (M * Mt).val‖ = ‖pv w M.val‖ * ‖pv w Mt.val‖ := fun w => by rw [Units.val_mul, map_mul, norm_mul]
    have hoff : ∀ w, w ≠ v → ‖pv w Mt.val‖ = 1 := fun w hw => hMt.2.2 w (by simpa using hw)
    refine ⟨M * Mt, ⟨by rw [Units.val_mul, map_mul, hMd.1, hMt.1, one_mul], fun w => by rw [hnm]; exact mul_le_one₀ (hMd.2.1 w) (norm_nonneg _) (hMt.2.1 w), fun w hw => by
      rw [hnm, hMd.2.2 w hw, hoff w (fun h => hw (h ▸ Finset.mem_coe.2 hvS)), one_mul]⟩, fun y g hy => ?_⟩
    rw [aJE, aJE]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨j1, j2, j3⟩ := (hcmp k n).jF v x
    have e1 : g * y * finitePlaceEmbedding v x = g * finitePlaceEmbedding v x * ((finitePlaceEmbedding v x)⁻¹ * y * finitePlaceEmbedding v x) := by group
    rw [e1]
    congr 1
    refine hLev _ _ ⟨?_, fun w hw => absurd (Set.mem_univ w) hw, fun w => ?_⟩
    · rw [map_mul, map_mul, map_inv, j1, inv_one, one_mul, mul_one]; exact hy.1
    · rw [map_mul, map_mul, map_inv]
      by_cases hw : w = v
      · subst hw
        rw [j2]
        have hκ : gv w y ∈ PrincipalCongruenceSubgroup₉ w n (tx x) := ⟨(hy.2.2 w).1, fun a b => ((hy.2.2 w).2 a b).trans (by
          rw [hnm, hMtv]
          calc ‖pv w M.val‖ * ‖t₃‖ ≤ 1 * ‖t₃‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
            _ = ‖t₃‖ := one_mul _
            _ ≤ ‖tx x‖ := h32.trans (hle₂ x hx))⟩
        have := htx x _ hκ
        rw [inv_inv] at this
        exact this
      · rw [j3 w hw, inv_one, one_mul, mul_one]
        refine ⟨(hy.2.2 w).1, fun a b => ((hy.2.2 w).2 a b).trans ?_⟩
        rw [hnm, hoff w hw, mul_one]

end GeneralLinearForms.Proofs₂.LocalZetaSatakeTranslateSums
