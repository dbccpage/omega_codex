import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.MellinTranslation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PeelingTorusAction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.BlockInducedRestriction (unipotent_blockDiag_one_left gl1)

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → LeadingCoefficientLinearRelations → LeadingFunctionalVanishing → LeadingFunctionalTorusEquivariance := by
  intro hch hhu htop hpk 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' kL kR σ₀ H i₀ s₀ ℓ' hμ hS hH hL
  obtain ⟨ν, ℓ₀, hT, he⟩ := hL.top
  obtain ⟨-, -, -, hx, hadd, -⟩ := hch 𝕜
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hn
    push Not at hn
    exact hT.2.2 (LinearMap.ext fun v => by rw [← he v, hn v.val v.2]; rfl)
  · obtain ⟨N, C, hC⟩ := hH.ct i₀ (‖s₀‖ + 1)
    refine ⟨N, ν.factorial * C, fun v hv B hB => ?_⟩
    rw [he ⟨v, hv⟩, hT.2.1]
    have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := s₀) (R := 1) (C := C * B) (f := H i₀ ⟨v, hv⟩) ν one_pos
      (hH.en i₀ ⟨v, hv⟩).diffContOnCl (fun s hs => hC ⟨v, hv⟩ B hB s (by
        have h1 : ‖s - s₀‖ = 1 := by simpa [dist_eq_norm] using hs
        calc ‖s‖ = ‖s₀ + (s - s₀)‖ := by congr 1; ring
          _ ≤ ‖s₀‖ + ‖s - s₀‖ := norm_add_le _ _
          _ = ‖s₀‖ + 1 := by rw [h1]))
    rw [one_pow, div_one, ← mul_assoc] at this
    exact this
  · have key : ∀ v ∈ 𝒱, ∀ u : 𝕜ˣ, ℓ' (R (a1 u) v) = ArchimedeanWhittaker.ch (-(i₀, s₀)) u * (mp u.val z)⁻¹ * ℓ' v := by
      intro v hv u
      have hφ : Differentiable ℂ fun s : ℂ => ArchimedeanWhittaker.ch (-(i₀, s)) u * (mp u.val z)⁻¹ := by
        have : (fun s : ℂ => ArchimedeanWhittaker.ch (-(i₀, s)) u * (mp u.val z)⁻¹) = fun s : ℂ => ArchimedeanWhittaker.ch (-i₀, 0) u * cexp (-s * Real.log (md u.val)) * (mp u.val z)⁻¹ := by
          funext s
          rw [((hx (-(i₀, s))).2.2 u u).2.2.2.2.2]; rfl
        rw [this]; fun_prop
      have hrel := ParameterGodementJacquet.id_right (f := H i₀ ⟨R (a1 u) v, hS.tr v hv _⟩) (g := fun s => ArchimedeanWhittaker.ch (-(i₀, s)) u * (mp u.val z)⁻¹ * H i₀ ⟨v, hv⟩ s)
        (hH.en _ _) (hφ.mul (hH.en _ _)) σ₀ (fun s hs => by
          show _ = ArchimedeanWhittaker.ch (-(i₀, s)) u * (mp u.val z)⁻¹ * H i₀ ⟨v, hv⟩ s
          rw [(hH.eq i₀ _ s hs).2, (hH.eq i₀ _ s hs).2, Me_translate_a1 hch hhu μ hμ]; ring)
      have := htop _ (H i₀) s₀ ν ℓ₀ (hH.en i₀) hT Unit {()} (fun _ s => ArchimedeanWhittaker.ch (-(i₀, s)) u * (mp u.val z)⁻¹) (fun _ => ⟨v, hv⟩)
        ⟨R (a1 u) v, hS.tr v hv _⟩ (fun _ _ => hφ) (fun s => by rw [hrel]; simp)
      rw [he ⟨_, hS.tr v hv _⟩, this, he ⟨v, hv⟩]; simp
    intro v hv t
    have e : bl t (1 : GL (Fin l) 𝕜) = a1 (dt t) := by unfold a1; rw [← gl1 t]
    have e2 : t.val.det = (dt t).val := rfl
    rw [e2, e, TwistedWhittakerCoefficient, key v hv, a1_det, sub_eq_add_neg, hadd, ((hx ((0 : ℤ), (l : ℂ) / 2)).2.2 (dt t) (dt t)).2.2.2.1, ch0]
    have h1 := mp_ne (dt t).val z
    have h2 := mp_ne (dt t).val ((l : ℂ) / 2)
    field_simp
  · intro v hv y hy
    have hv1 := hS.tr v hv (bl 1 y)
    have h := hpk 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' σ₀ H i₀ s₀ ℓ' hH hL (R (bl 1 y) v - ek (sup 0 y) • v)
      (𝒱.sub_mem hv1 (𝒱.smul_mem _ hv)) (fun t => by
        have c : R (a1 t) (R (bl 1 y) v) = R (bl 1 y) (R (a1 t) v) := by
          have := congrArg (fun g => R g v) (a1_comm t y)
          simp only [map_mul] at this
          exact this
        rw [map_sub, map_sub, map_smul, map_smul, c, hS.ty _ (hS.tr v hv _) _ (unipotent_blockDiag_one_left y hy), superdiagonal_block_one, smul_eq_mul, sub_self])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
    exact h

end GeneralLinearForms.Proofs₂.PeelingTorusAction
