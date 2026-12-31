import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.Addition.Lemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_hlG
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.ExactTransfers GeneralLinearForms.Proofs₂.ExactTransfers_add
theorem main : ProductsFromTransfers.MultisetSeparationByShifts → ExactTransfers.IsobaricParameterRules → ExactTransfers.UnramifiedCharactersWithExponents → ExactTransfers.InductionInfinitesimalCharacters → ExactTransfers.BaseChangeInfinitesimalCharacters → ExactTransfers.St_mk → ExactTransfers.GaloisLiftInfinitesimalCharacters := by
  intro sep hl hk hI hR mk F K M _ _ _ _ _ _ _ _ _ wp ad wK wM wl wg g γ L h
  have ex := fun g : K →ₐ[F] M => @hR K M _ _ _ _ g.toRingHom.toAlgebra (wg g) γ L h
  choose L' l1 _ using ex
  obtain ⟨σ, hσ, hκ⟩ := hk K M
  have : L' g = fun τ => L (τ.comp g.toRingHom) := by
    ext1 τ
    refine congrFun (sep _ (fun g : K →ₐ[F] M => σ (τ.comp g.toRingHom)) (fun g => L' g τ) (fun g => L (τ.comp g.toRingHom)) (hσ.comp (emb_inj τ)) fun N => ?_) g
    obtain ⟨κ, k1, k2⟩ := hκ N
    obtain ⟨L₁, a1, a2⟩ := hR F M wl _ _ (hI F K wK _ _ ((hl K).2.2.2.2.2 γ L κ _ h k1))
    have b := isobaric_condition_sum hl _ _ fun g : K →ₐ[F] M => (hl M).2.2.2.2.2 _ _ _ _ (l1 g) (k2 g.toRingHom)
    have e := (hl M).1 _ _ _ _ a1 b ((mk F K M ⟨g⟩).mono fun P hP => (hP _).trans (Finset.sum_congr rfl fun g _ =>
      congrFun (@res_tw K M _ _ _ _ g.toRingHom.toAlgebra γ κ) P))
    rw [← congrFun e τ, a2 wp ad wM τ, emb_sum g τ]
  exact this ▸ l1 g

end GeneralLinearForms.Proofs₂.ExactTransfers_hlG
