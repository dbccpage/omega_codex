import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.TranslationLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergTranslation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → ClassAdmissibility.ClassRightTranslate → ZetaIntegralInsertPlaceReduction := by
  intro K hC hX k _ _ _ _ J c S a l F Θ aw φ₀ h Sg u ws hSS hu g hg φ hφ
  have huS : u ∉ S := fun e => hu (hSS e)
  have C := K.cmp k (J + 1 + 1)
  obtain ⟨g0, e1, e2, cm, e3, e4⟩ := split K u g
  obtain ⟨z, x, a', κ, hκ, e5⟩ := loc_dec K u (gv u g)
  obtain ⟨Z, hZ⟩ := exists_idele_dia_eq_jFin_dia (n := J + 1 + 1) K u z
  obtain ⟨w0, hw0⟩ := ws.cen Z
  have hg0 : g0 ∈ Y1 S := ⟨by rw [e3]; exact hg.1, fun w hw => by rw [e4 w (fun e => huS (e ▸ hw))]; exact hg.2 w hw⟩
  obtain ⟨M, hM, hLev⟩ := ws.levF
  have hκF : ∀ X, co c 0 F (X * finitePlaceEmbedding u κ) = co c 0 F X := by
    intro X
    rw [← (K.co1 k _ c).rt 0 F (finitePlaceEmbedding u κ)]
    congr 1
    funext y
    refine hLev _ y (GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk.near_k K.bas K.cmp S M hM (finitePlaceEmbedding u κ) (C.jF u κ).1 (fun v => ?_)
      (fun v hv => (C.jF u κ).2.2 v (fun e => huS (e ▸ hv))))
    by_cases hv : v = u
    · subst hv; rw [(C.jF v κ).2.1]; exact hκ
    · rw [(C.jF u κ).2.2 v hv]; exact one_mem _
  have key : ∀ hh, RestrictedWhittakerTranslate c F g hh = w0 * RestrictedWhittakerTranslate c F (g0 * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) (a'⁻¹.val *ᵥ x))) (hh * finitePlaceEmbedding u a') := by
    intro hh
    unfold RestrictedWhittakerTranslate
    rw [alg K u g g0 z x a' κ Z e2 cm e5 hZ hh, hκF, (K.co1 k _ c).cen 0 F Z w0 hw0]
  have hφ' := hX k ⟨J + 1, J.succ_pos, φ₀, h⟩ φ (finitePlaceEmbedding u a')⁻¹ hφ
  have hcu : IsCuspForm (fun y : G k (J + 1) => φ (y * (finitePlaceEmbedding u a')⁻¹)) := hφ'.choose
  exact ⟨g0, hg0, a'⁻¹.val *ᵥ x, fun y => φ (y * (finitePlaceEmbedding u a')⁻¹), w0 * exp (-((-lnd (finitePlaceEmbedding u a' : G k (J + 1)) : ℝ) : ℂ) / 2),
    -lnd (finitePlaceEmbedding u a' : G k (J + 1)), e1, hφ', fun s => translation_aux_identity K hC c (insert u Sg) u (Finset.mem_insert_self _ _) a' _ _ φ w0 key
      (continuous_whittakerRestriction hC c F ws.cont ws.inv _) (unipotent_equivariant_whittakerRestriction K hC c F ws.cont ws.inv _) hcu.cont (fun γ g _ => hcu.inv γ g) s⟩

end GeneralLinearForms.Proofs₂.RankinSelbergTranslation
