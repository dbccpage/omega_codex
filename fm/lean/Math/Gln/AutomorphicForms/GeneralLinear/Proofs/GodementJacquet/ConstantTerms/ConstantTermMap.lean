import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ConstantTerms.BlockCuspidality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {i l : ℕ}

theorem constantTerm_zero₃ {n : ℕ} (i : ℕ) : ct i (0 : G k n → ℂ) = 0 := by
  funext g; simp [ct, avg]

theorem ct_right_translate {n : ℕ} (i : ℕ) (Φ : G k n → ℂ) (κ g : G k n) : ct i Φ (g * κ) = ct i (fun h => Φ (h * κ)) g := by
  simp [ct, mul_assoc]

theorem ct_sum_smul (hct : ConstantTermModerateGrowth) {ι : Type} (s : Finset ι) (b : ι → ℂ) (X : ι → G k (i + l) → ℂ)
    (hX : ∀ r, (∃ R, HasModerateGrowthOfOrder R (X r)) ∧ IsInvariantRationalUnipotentFromRow (i + l) (X r)) :
    ct i (∑ r ∈ s, b r • X r) = ∑ r ∈ s, b r • ct i (X r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [constantTerm_zero₃]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    obtain ⟨⟨R, hR⟩, hq⟩ := hX a
    exact (hct k i l R (X a) hR hq).2.2.2 _ (b a)
      (by rw [Finset.sum_fn]; exact continuous_finsetSum _ fun r _ => ((hX r).1.choose_spec.1).const_smul (b r))

def PolynomialConstantTermMap (hct : ConstantTermModerateGrowth) (𝒜 : Submodule ℂ (G k (i + l) → ℂ)) (hmg : ∀ Φ ∈ 𝒜, ∃ r, HasModerateGrowthOfOrder r Φ) (hq : ∀ Φ ∈ 𝒜, IsInvariantRationalUnipotentFromRow (i + l) Φ)
    (T : Module.End ℂ (G k (i + l) → ℂ)) (Q : Polynomial ℂ) : 𝒜 →ₗ[ℂ] (G k (i + l) → ℂ) where
  toFun Φ := Polynomial.aeval T Q (ct i Φ.1)
  map_add' Φ Φ' := by
    obtain ⟨r, hr⟩ := hmg Φ Φ.2
    have := (hct k i l r Φ hr (hq Φ Φ.2)).2.2.2 Φ' 1 (hmg Φ' Φ'.2).choose_spec.1
    rw [one_smul, one_smul] at this
    rw [Submodule.coe_add, this, map_add]
  map_smul' c Φ := by
    obtain ⟨r, hr⟩ := hmg Φ Φ.2
    have := (hct k i l r Φ hr (hq Φ Φ.2)).2.2.2 0 c continuous_const
    rw [add_zero, constantTerm_zero₃, add_zero] at this
    rw [Submodule.coe_smul, this, map_smul, RingHom.id_apply]

theorem ct_mem_ppS (hct : ConstantTermModerateGrowth) {r : ℕ} {Φ : G k (i + l) → ℂ} (hr : HasModerateGrowthOfOrder r Φ) (hq : IsInvariantRationalUnipotentFromRow (i + l) Φ) : ct i Φ ∈ ppS :=
  ⟨(hct k i l r Φ hr hq).2.1.1, (hct k i l r Φ hr hq).2.1.2.1⟩

theorem ct_mem_cuS_of_lower_eq_zero (hA : St_avg) (hct : ConstantTermModerateGrowth) (hctc : ConstantTermTransitivity) (hb : BlockMatrixIdentities (Ad k) i l) {r : ℕ} {Φ : G k (i + l) → ℂ}
    (hr : HasModerateGrowthOfOrder r Φ) (hq : IsInvariantRationalUnipotentFromRow (i + l) Φ) (hlow : ∀ i', 0 < i' → i' < i → ct i' Φ = 0) : ct i Φ ∈ cuS hA := by
  have hP := (hct k i l r Φ hr hq).2.1
  have e : ∀ (a : G k i) (d : G k l), (bl a d : G k (i + l)) = bl a 1 * bl 1 d := fun a d => by
    rw [← hb.mul.2, mul_one, one_mul]
  refine ⟨(hct k i l r Φ hr hq).1.1, fun d => ⟨fun γ g _ => ?_, fun i' h1 h2 g => ?_⟩⟩
  · show ct i Φ (bl (rat γ * g) d) = ct i Φ (bl g d)
    have := hP.2.1 γ 1 (bl g d)
    rwa [map_one, ← hb.mul.2, one_mul] at this
  · show avg (fun y : Blk i i' → Ad k => ct i Φ (bl (uni y * g) d)) = 0
    have := hctc k i l i' Φ h2 hr.1 hq (hlow i' h1 h2) (bl g d)
    simpa only [← hb.mul.2, one_mul] using this

end
end GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
