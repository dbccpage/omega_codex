import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliOperator.ZetaIntegralShift

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.CapelliZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.MellinTransformRecursion (cc_ne character_basicParameter_eq conj_character_eq cj conj_holExponent_conjParameter)
open GeneralLinearForms.Proofs₂.InfinitesimalCharacterTransport (cap_tr smoothAt_translate₂ groupIntegral_conj₂)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem cpt_conj {κ : Mx n 𝕜 → ℂ} (h : Cpt κ) : Cpt fun x => conj (κ x) := by
  have e : tsupport (fun x => conj (κ x)) = tsupport κ := by
    unfold tsupport; congr 1; ext x; simp
  exact ⟨Complex.continuous_conj.comp h.1, by unfold HasCompactSupport; rw [e]; exact h.2.1, by rw [e]; exact h.2.2⟩

theorem cj_add_e1b (x : CharacterEntry) : cj (x + e1b 𝕜) = cj x + e1 𝕜 := by
  unfold MellinTransformRecursion.cj e1b e1
  ext
  · simp; ring
  · simp

theorem conj_prod_map_add (x : CharacterEntry) (l : Multiset ℂ) : conj ((l.map (rB 𝕜 x + ·)).prod) = ((l.map conj).map (rA 𝕜 (cj x) + ·)).prod := by
  rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp, map_add]
  rw [← conj_holExponent_conjParameter x, Complex.conj_conj]

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → PartialDerivativeRulesOnGroup → DetCharacterShiftsDiagonalOperators → TwistedCapelliIdentityOnGroup → ArchimedeanModels.DetDerivIntegrationByParts → CapelliZetaIntegralRecursion := by
  intro hch hpd hchd hcapA hibp 𝕜 _ _ _ μ n H _ j w l β β' x g hμ hβ hβs _
  refine ⟨fun hI hb => ?_, fun hI hb => ?_⟩
  · exact core hch hpd hchd hcapA hibp μ (fun y => w (g * j y)) (smoothAt_translate₂ j w hI.2.1 g) l (fun u y => by rw [← cap_tr, hI.2.2]) β β' x hμ hβ hβs hb
  · have h := core hch hpd hchd hcapA hibp μ (fun y => conj (w (g * j y))) (smoothAt_translate₂ j _ hI.2.1 g) (l.map conj)
      (fun u y => by rw [← cap_tr j u (fun g => conj (w g)), hI.2.2]) (fun m => conj (β m)) (fun m => conj (β' m)) (cj x) hμ (cpt_conj hβ)
      (Complex.conjCLE.contDiff.comp hβs) (fun y => by rw [hb]; simp [conjDerivDet])
    apply (starRingEnd ℂ).injective
    unfold GodementJacquetIntegralLeft
    rw [map_mul, map_mul, ← groupIntegral_conj₂, ← groupIntegral_conj₂, conj_prod_map_add, map_pow, map_neg, map_one]
    simp only [map_mul, conj_character_eq, cj_add_e1b, Complex.conj_ofReal]
    exact h

end GeneralLinearForms.Proofs₂.CapelliZetaIntegral
