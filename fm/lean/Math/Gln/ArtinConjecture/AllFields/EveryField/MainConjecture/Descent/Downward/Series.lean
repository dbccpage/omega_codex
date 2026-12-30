import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FullPrincipalSeries
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.UnlinkedIrreducible
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.DegreeZero
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.EF.MC.TupleDescent.DownwardDescent
open LocalHarmonicAnalysis.LinkedSegments (cl supp)
open AutomorphicComparison (Rp GLv)
variable {n : ℕ} {x : WeilDeligneTheory.Pt} {χ : Fin n → x.Kˣ →* ℂˣ}

theorem paramCharacter_eq_sum_of_deg_ne_zero {φ : WeilDeligneTheory.Par x} (h : ∀ w : x.W, WeilDeligneTheory.deg x.k x.P w ≠ 0 → WeilDeligneTheory.chP x φ w = ∑ i, (χ i (WeilDeligneTheory.weilReciprocityMap x w)).1) : WeilDeligneTheory.chP x φ = ∑ i, WeilDeligneTheory.chQ x (χ i) := by
  obtain ⟨R, -, e⟩ := LocalLanglandsCorrespondence.recs.isWeilChar_paramChar φ
  obtain ⟨D, hD⟩ : ∃ D : x.W →* Matrix (Fin n) (Fin n) ℂ, ∀ w, (D w).trace = ∑ i, (χ i (WeilDeligneTheory.weilReciprocityMap x w)).1 :=
    ⟨(Matrix.diagonalRingHom _ _).toMonoidHom.comp (MonoidHom.pi fun i => (Units.coeHom ℂ).comp ((χ i).comp (WeilDeligneTheory.weilReciprocityMap x))), fun _ => Matrix.trace_diagonal _⟩
  obtain ⟨d, su, hd⟩ : ∃ d : x.W →* Multiplicative ℤ, Function.Surjective d ∧ ∀ w, (d w).toAdd = WeilDeligneTheory.deg x.k x.P w := by
    refine ⟨WeilDeligneTheory.dg WeilDeligneTheory.weil x, fun k => ⟨⟨_, zpow_mem (WeilDeligneTheory.weil.phi x).1 (-k.toAdd)⟩, Multiplicative.toAdd.injective ?_⟩, fun _ => rfl⟩
    exact (WeilDeligneTheory.weil_deg_zpow₃ WeilDeligneTheory.weil x (WeilDeligneTheory.weil.phi x).1 _).trans (by rw [(WeilDeligneTheory.weil.phi x).2.1]; ring)
  have all := ThetaMeasures.Desc.degZero_holds d R D su fun w ne => by rw [hD, ← h w (hd w ▸ ne), e, WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero_coe]
  funext g
  rw [e, Finset.sum_apply]
  by_cases m : g ∈ x.W
  · exact (WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ m).trans (((all _).trans (hD _)).trans (Finset.sum_congr rfl fun i _ => by rw [WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ m]))
  · exact (dif_neg m).trans (Finset.sum_eq_zero fun i _ => dif_neg m).symm

variable (c : ∀ i, Continuous (χ i)) (un : ArtinGaloisProofs.GenericPrincipalSeriesReduction.ModelPointCharacters.IsUnlinked₂ χ) {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) {ψ : AddChar x.K Circle} (G : WeilDeligneTheory.GoodPsi x ψ) (gp : LocalHarmonicAnalysis.LinkedSegments.IsGenericClass ψ (cl ρ))
  (tr : WeilDeligneTheory.chP x (AutomorphicRepresentationsGL.rec' x _ ρ) = ∑ i, WeilDeligneTheory.chQ x (χ i))
include c un g G gp tr

theorem repIso_principalSeries : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.parabolicProduct (AutomorphicRepresentationsGL.borel n) (LocalCoefficients.borelBlockCharacter x χ)) ρ := by
  have : Fact AutomorphicRepresentationsGL.WeilGroupTheorems := ⟨LocalCoefficients.wlf⟩
  have Z := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  let l := List.ofFn fun i => (BaseChangeAndInduction.ch (χ i), 0)
  have cu : AutomorphicTensorProduct.CuspidalMultisegment (.ofList l) := List.forall_mem_ofFn_iff.2 fun i => BaseChangeAndInduction.cuspidal_charClass (c i)
  have d : LocalHarmonicAnalysis.LinkedSegments.Dat (AutomorphicRepresentationsGL.borel n) (LocalCoefficients.borelBlockCharacter x χ) (l.map AutomorphicTensorProduct.qs) := by
    refine ⟨fun j => AutomorphicRepresentationsGL.ZelevinskyClassification.good_charTwist (x := x) (AutomorphicRepresentationsGL.Lc.good_triv (x := x)) (c j), (congrArg List.ofFn (funext fun j => ?_)).trans List.map_ofFn.symm⟩
    exact ((AutomorphicTensorProduct.segmentClass_zero (BaseChangeAndInduction.cuspidal_charClass (c j))).trans
      (LocalHarmonicAnalysis.LinkedSegments.cl_eq.2 ⟨Fintype.equivFinOfCardEq (AutomorphicRepresentationsGL.Lc.card_borel j), AutomorphicRepresentationsGL.ZelevinskyClassification.reidx_charTwist_iso (x := x) _ (AutomorphicRepresentationsGL.triv _) (χ j)⟩)).symm
  have su : supp (cl ρ) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (χ i) := by
    refine CMBaseChange.cuspidal_support_eq_of_Wc_eq LocalLanglandsCorrespondence.galA (LocalLanglandsCorrespondence.galB LocalLanglandsCorrespondence.galA) Z ?_ (Multiset.forall_mem_map_iff.2 fun i _ => BaseChangeAndInduction.cuspidal_charClass (c i)) ?_
    · unfold supp; split_ifs with h
      exacts [h.choose_spec.1, nofun]
    · obtain ⟨s, h⟩ := Z x
      rw [LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum, ← LocalLanglandsCorrespondence.recs.paramChar_rec_eq_sum_support Z g, tr, LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum, Multiset.map_map]
      exact Finset.sum_congr rfl fun i _ => (LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_ch_eq_chQ Z h (c i)).symm
  refine LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sq_iso ⟨AutomorphicRepresentationsGL.Red.smooth_induced_rep, LocalHarmonicAnalysis.BernsteinZelevinskyTheory.irr_fn.1 (ArtinGaloisProofs.GenericPrincipalSeriesReduction.ModelPointCharacters.irr c un)⟩ g
    ((AutomorphicRepresentationsGL.Red.sq_iff (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 (LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct.any g d (AutomorphicTensorProduct.sq_of_supp G gp cu ?_)))
  rw [su, ← Fin.univ_val_map, Multiset.bind_map, ← Multiset.bind_singleton]
  exact Multiset.bind_congr fun i _ => by simp [AutomorphicTensorProduct.str, AutomorphicTensorProduct.tw_nu_zero]

theorem full : ∃ T : ρ.Y →ₗ[ℂ] GL (Fin n) x.K → ℂ, Function.Injective T ∧ (∀ g y z, T (ρ.π g y) z = T y (z * g)) ∧ ∀ f, ArtinSoluble.Z.Form.InSeries χ f → ∃ y, T y = f := by
  obtain ⟨e, he⟩ := AutomorphicRepresentationsGL.ZelevinskyClassification.sy (repIso_principalSeries c un g G gp tr)
  obtain ⟨E⟩ : Nonempty (PiTensorProduct ℂ (fun i => (LocalCoefficients.borelBlockCharacter x χ i).Y) ≃ₗ[ℂ] ℂ) := ⟨(PiTensorProduct.constantBaseRingEquiv (Fin n) ℂ).toLinearEquiv⟩
  refine ⟨E.toLinearMap.compLeft _ ∘ₗ Submodule.subtype _ ∘ₗ e.toLinearMap, E.injective.comp_left.comp (Subtype.val_injective.comp e.injective),
    fun g y z => congrArg (fun f => E (f.1 z)) (he g y), fun f k => ?_⟩
  obtain ⟨y, hy⟩ := e.surjective ⟨fun g => E.symm (f g), (ArtinSoluble.Z.Form.FullPrincipalSeries.mem_ind E _).2 (by simp only [E.apply_symm_apply]; exact k)⟩
  exact ⟨y, funext fun z => (congrArg (fun f => E (f.1 z)) hy).trans (E.apply_symm_apply _)⟩

end ArtinAllFields.EF.MC.TupleDescent.DownwardDescent
