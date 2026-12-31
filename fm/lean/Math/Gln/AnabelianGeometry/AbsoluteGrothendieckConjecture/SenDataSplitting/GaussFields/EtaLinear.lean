import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.EtaAdditive

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFieldEmbeddings

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g)

theorem linearMap_apply_eq_sum_single {h h' : ℕ} (π : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h' → ℤ_[p])) (a : Fin h → ℤ_[p])
    (i : Fin h') : π a i = ∑ i', a i' * π (Pi.single i' 1) i := by
  conv_lhs => rw [← Finset.univ_sum_single a]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [show Pi.single i' (a i') = a i' • (Pi.single i' 1 : Fin h → ℤ_[p]) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul]

theorem De_fixes_zp (σ : G.De) (a : ℤ_[p]) : σ.1 (G.zp a) = G.zp a :=
  σ.2.2 _ (constants_le_FF G ((G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩))

variable (hE : GaussFieldAbelConverse.ExtensionStatement) (hD : GaussFieldAbelConverse.IntegralGeneratorDifferentBound) (hEta : GaussFieldAbelConverse.EtaFormProperties)
include hE hD hEta

theorem gHom_linearMap_comp_and_hy_eq_sum {h : ℕ} (P : G.De → Fin h → ℤ_[p]) (hP : G.IsContinuousHomOnOpenSubgroup P) (h' : ℕ)
    (π : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h' → ℤ_[p])) : G.IsContinuousHomOnOpenSubgroup (fun σ => π (P σ)) ∧
      ∀ i k, G.hy (fun σ => π (P σ)) i k = ∑ i', G.zp (π (Pi.single i' 1) i) * G.hy P i' k := by
  set c : Fin h' → Fin h → G.CC := fun i i' => G.zp (π (Pi.single i' 1) i)
  have hG : G.IsContinuousHomOnOpenSubgroup fun σ => π (P σ) := by
    obtain ⟨T, hT, hadd, hcont⟩ := hP
    refine ⟨T, hT, fun σ τ hσ hτ => by
      show π (P (σ * τ)) = π (P σ) + π (P τ); rw [hadd σ τ hσ hτ, map_add], fun k => ?_⟩
    exact gaussField_ev_mono₂ G (hcont k) fun σ h1 i => by
      show _ ∣ π (P σ) i
      rw [linearMap_apply_eq_sum_single]; exact Finset.dvd_sum fun i' _ => dvd_mul_of_dvd_left (h1 i') _
  have key := hy_eq_of_isEtaFormOf G hE hD hEta (fun σ => π (P σ)) (fun i k => ∑ i', c i i' * G.hy P i' k) ?_
  · exact ⟨hG, fun i k => by rw [key]⟩
  obtain ⟨u, hu⟩ := isEtaFormOf_hy_of_gHom G hE hD hEta P hP
  refine ⟨fun i => ∑ i', c i i' * u i', gaussField_ev_mono₂ G hu fun σ h1 => ⟨fun i k => ?_, fun i => ?_⟩⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i' _ => by rw [map_mul, De_fixes_zp, h1.1 i' k]
  · have A : G.zp (π (P σ) i) = ∑ i', c i i' * G.zp (P σ i') := by
      rw [linearMap_apply_eq_sum_single, map_sum]
      exact Finset.sum_congr rfl fun i' _ => by rw [map_mul, mul_comm]
    have B : ∑ k, (∑ i', c i i' * G.hy P i' k) * G.θ k * G.zp (G.κ k σ) =
        ∑ i', c i i' * ∑ k, G.hy P i' k * G.θ k * G.zp (G.κ k σ) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [A, B, ← Finset.sum_sub_distrib, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [← mul_sub, h1.2 i', map_mul, De_fixes_zp, mul_sub]

theorem etaExistsUnique_holds : EtaExistsUnique p := by
  intro g h G
  refine ⟨fun P ζ ζ' h1 h2 => isEtaFormOf_unique G hE hD P ζ ζ' h1 h2, fun P hP => ⟨isEtaFormOf_hy_of_gHom G hE hD hEta P hP,
    fun P' he => gHom_and_hy_eq_of_ev_eq G hE hD hEta P P' hP he, fun P' hP' => gHom_add_and_hy_add G hE hD hEta P P' hP hP',
    fun h' π => gHom_linearMap_comp_and_hy_eq_sum G hE hD hEta P hP h' π, ?_⟩, fun L x F hL => ?_⟩
  · obtain ⟨L, x, F, hL, -, -, -, hPL⟩ := exists_finiteExtension_hom_of_gHom G hE hD P hP
    exact ⟨L, x, F, hL, isometricAutFixingInclusion G (FF_le_of_genOver G hL), fun σ => rfl, hPL⟩
  · refine ⟨AbsoluteGrothendieck.GaussFields.LogDerivativeLimits.logDerivationsExist_thm p G.CC (G.ext hL), fun j P hj hP => ⟨gHom_of_hom_finiteExtension G hL P j hj hP,
      fun D hDD i k => ?_⟩⟩
    have hxT : finsetAlgebraicOver G.FF {x} := fun s hs => by
      rw [Finset.mem_singleton.1 hs]; exact isAlgebraicOverSubfield_FF_of_genOver G hL
    have e := hy_eq_of_isEtaFormOf G hE hD hEta P _ (isEtaFormOf_eta_div_theta G hEta hL {x} hxT
      (fun σ hσ => fixes_genOver_of_fixes_generator G hL σ (hσ x (Finset.mem_singleton_self x))) P j hj hP D hDD)
    rw [e, div_mul_cancel₀ _ (gaussField_theta_ne_zero₃ G k)]

end AbsoluteGrothendieck.W71.GaussFieldEmbeddings
