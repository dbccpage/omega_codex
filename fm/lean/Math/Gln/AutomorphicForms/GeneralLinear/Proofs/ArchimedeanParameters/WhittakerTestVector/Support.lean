import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.WhittakerTestVector.Equivariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.Units

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTestVectorSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.NearIdentityTestVectors (near_inv infinite_component_eq_one_of_near_zero near_mul)
open GeneralLinearForms.Proofs₂.L_c69 (placesOver_self₂ unitsMap_eq_id)
open GeneralLinearForms.Proofs₂.TestFunctionUnits (coeff_mul_eq_of_level exists_near_lastRow_mul_eq_lastRow_one mirabolic_of_local_lastRow_eq near_one comm)
open GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart (n2 j_eq near_up kf')

theorem main : NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → RankinSelbergIntegrals.TranslateMeanProperties → St_wSu := by
  intro _ hbas hcmp hmat hco _ hext _ k _ _ _ m n h X S M₁ M e l T P st φ hφ hL g hg1 hgS hP
  have hX := hext k k X.toExt m n h
  have hm := st.pos
  obtain ⟨lev, -⟩ := kf' st φ hφ hL
  have K := (st.kf.2 φ hφ (by rw [placesOver_self₂, unitsMap_eq_id _ st.id]; exact hL)).2.2
  simp only [Off, placesOver_self₂, st.c1, j_eq st] at K
  have hκ : ∃ κ, Near (S : Set (Pl k)) 0 (M ^ e) κ ∧ IsUnipotentFromRow l (g * κ) := by
    rcases st.cs with ⟨-, hl, hPc, -⟩ | ⟨-, hl, -⟩
    · have hl' : l = m - 1 := by omega
      rw [hPc] at hP
      have hlt : ∀ v ∈ S, ‖pv v (M ^ e).val‖ < 1 := fun v hv => (n2 st v).trans_lt (st.lt v hv)
      obtain ⟨κ, k1, k2⟩ := exists_near_lastRow_mul_eq_lastRow_one (hbas k) (hcmp k m) (hmat _ m) hm S (M ^ e) hlt g hP
      refine ⟨κ, k1, ?_⟩
      rw [hl']
      refine mirabolic_of_local_lastRow_eq (hbas k) (hmat _ m) hm _ (by rw [map_mul, hg1, infinite_component_eq_one_of_near_zero k1, one_mul]) fun w => ?_
      rw [map_mul]
      by_cases hw : w ∈ S
      · exact k2 w hw
      · rw [hgS w (by simpa using hw), k1.2.1 w (by simpa using hw), one_mul]
    · refine ⟨1, near_one _ _, ?_⟩
      rw [hl]
      exact ((hmat _ m).z0 _).2.2.2.2.1
  obtain ⟨κ, k1, k2⟩ := hκ
  have kn := near_up hX st k1
  have ki := near_inv (hcmp k m) k1
  have kn' := near_up hX st ki
  have kM : Near (S : Set (Pl k)) 0 M κ⁻¹ :=
    ⟨ki.1, ki.2.1, fun v => ⟨(ki.2.2 v).1, fun a b => ((ki.2.2 v).2 a b).trans (n2 st v)⟩⟩
  have hat : IsTrivialOff (S : Set (Pl k)) (g * κ) := fun w hw => by rw [map_mul, hgS w hw, k1.2.1 w hw, one_mul]
  rcases K (g * κ) (by rw [map_mul, hg1, infinite_component_eq_one_of_near_zero k1, one_mul]) hat k2 with h0 | ⟨u, σ, hU, hN, hgk, hE⟩
  · refine Or.inl fun x hx => ?_
    have hx' : ∀ w ∈ (S : Set (Pl k)), gv w x = 1 := fun u hu => hx u (by simpa using hu)
    have := h0 x hx'
    rwa [map_mul, mul_assoc, ← comm (hcmp k n) kn hx', ← mul_assoc, coeff_mul_eq_of_level (hco k n 1) 0 lev kn] at this
  · refine Or.inr ⟨u, σ * κ⁻¹, hU, near_mul (hcmp k m) hN kM, by rw [← mul_assoc, ← hgk]; group, fun x hx => ?_⟩
    have hx' : ∀ w ∈ (S : Set (Pl k)), gv w x = 1 := fun u hu => hx u (by simpa using hu)
    refine Eq.trans ?_ (hE x hx')
    rw [map_mul, mul_assoc, ← comm (hcmp k n) kn' hx', ← mul_assoc, coeff_mul_eq_of_level (hco k n 1) 0 lev kn']

end GeneralLinearForms.Proofs₂.WhittakerTestVectorSupport
