import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ProjectionFormula.FinitePlaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ProjectionFormula.ArchimedeanInduction

set_option autoImplicit false
open NumberField LocalCorrespondence LocalCorrespondence.LF
open ArtinGalois.Par
open scoped Classical

noncomputable section

theorem ArtinGalois.EN.nOpsProj_holds : ArtinGalois.EN.NOpsProj := by
  intro hL F K _ _ _ _ _
  have hS : LocalCorrespondence.LocalDataNonempty := hL.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro φ η φ' ψ' η' θ hR hT hI hU
    refine ⟨fun v ι _ w e he => ?_, ArtinGaloisProofs.WeilDeligneProjectionFormula.proj_re hR hT hI hU, ArtinGaloisProofs.WeilDeligneProjectionFormula.proj_co hR hT hI hU⟩
    exact ArtinGaloisProofs.WeilDeligneProjectionFormula.proj hR.1 (fun i => ArtinGaloisProofs.WeilDeligneProjectionFormula.res_at hR _ v (w i).2 (e i) (he i))
      (fun i => hT.1 (w i).1) (hI.1 v ι w e he) (hU.1 v)
  · intro φ ψ η φ' ψ' η' hA hB hC
    refine ⟨fun hT => ⟨fun u => ?_, fun u hu => ?_, fun u hu => ?_⟩, fun hT => ⟨fun u => ?_, fun u hu => ?_, fun u hu => ?_⟩⟩
    · obtain ⟨e, he⟩ := hS.2.2 F K u
      refine ArtinGaloisProofs.WeilDeligneProjectionFormula.isTen_of_restriction (ArtinGaloisProofs.WeilDeligneProjectionFormula.im_ex hS _ _ e) ?_ (hT.1 _) (ArtinGaloisProofs.WeilDeligneProjectionFormula.res_at hA u _ rfl e he)
        (ArtinGaloisProofs.WeilDeligneProjectionFormula.res_at hB u _ rfl e he) (ArtinGaloisProofs.WeilDeligneProjectionFormula.res_at hC u _ rfl e he)
      rw [← hA.1, ← hB.1, ← hC.1]
      exact (hT.1 (u.under (𝓞 F))).1
    · obtain ⟨-, -, a1, -, -⟩ := hA
      obtain ⟨-, -, b1, -, -⟩ := hB
      obtain ⟨-, -, c1, -, -⟩ := hC
      have hv := hu.comap (algebraMap F K)
      rw [a1 u hu hv, b1 u hu hv, c1 u hu hv, hT.2.1 _ hv]
    · obtain ⟨-, -, -, a2, a3⟩ := hA
      obtain ⟨-, -, -, b2, b3⟩ := hB
      obtain ⟨-, -, -, c2, c3⟩ := hC
      rcases InfinitePlace.isReal_or_isComplex (u.comap (algebraMap F K)) with hv | hv
      · rw [a2 u hu hv, b2 u hu hv, c2 u hu hv, hT.2.1 _ hv, ArtinGaloisProofs.WeilDeligneProjectionFormula.restriction_tensor₂]
      · rw [a3 u hu hv, b3 u hu hv, c3 u hu hv, hT.2.2 _ hv, ArtinGaloisProofs.WeilDeligneProjectionFormula.orient_complex_tensor_parameter]
    · obtain ⟨e, he⟩ := hS.2.2 F K u
      refine ArtinGaloisProofs.WeilDeligneProjectionFormula.isSum_restriction (ArtinGaloisProofs.WeilDeligneProjectionFormula.im_ex hS _ _ e) ?_ (hT.1 _) (fun b => ?_) (ArtinGaloisProofs.WeilDeligneProjectionFormula.res_at hC u _ rfl e he)
      · have h := (hT.1 (u.under (𝓞 F))).1
        simp only [Fintype.sum_bool, cond_true, cond_false] at h ⊢
        rw [← hA.1, ← hB.1, ← hC.1]
        exact h
      · cases b
        · exact ArtinGaloisProofs.WeilDeligneProjectionFormula.res_at hB u _ rfl e he
        · exact ArtinGaloisProofs.WeilDeligneProjectionFormula.res_at hA u _ rfl e he
    · obtain ⟨-, -, a1, -, -⟩ := hA
      obtain ⟨-, -, b1, -, -⟩ := hB
      obtain ⟨-, -, c1, -, -⟩ := hC
      have hv := hu.comap (algebraMap F K)
      rw [a1 u hu hv, b1 u hu hv, c1 u hu hv, hT.2.1 _ hv]
    · obtain ⟨-, -, -, a2, a3⟩ := hA
      obtain ⟨-, -, -, b2, b3⟩ := hB
      obtain ⟨-, -, -, c2, c3⟩ := hC
      rcases InfinitePlace.isReal_or_isComplex (u.comap (algebraMap F K)) with hv | hv
      · rw [a2 u hu hv, b2 u hu hv, c2 u hu hv, hT.2.1 _ hv, ArtinGaloisProofs.WeilDeligneProjectionFormula.restrict_real_complex_add]
      · rw [a3 u hu hv, b3 u hu hv, c3 u hu hv, hT.2.2 _ hv, ArtinGaloisProofs.WeilDeligneProjectionFormula.or_add]
  · intro φ ψ χ η θ ζ h1 h2 h3
    refine ⟨fun v => ArtinGaloisProofs.WeilDeligneProjectionFormula.assoc (h1.1 v) (h2.1 v) (h3.1 v), fun v hv => ?_, fun v hv => ?_⟩
    · rw [h3.2.1 v hv, h1.2.1 v hv, h2.2.1 v hv, ArtinGaloisProofs.WeilDeligneProjectionFormula.real_tensor_parameter_assoc]
    · rw [h3.2.2 v hv, h1.2.2 v hv, h2.2.2 v hv, ArtinGaloisProofs.WeilDeligneProjectionFormula.tensor_complex_assoc]
  · intro φ ψ η χ φ₁ ψ₁ η₁ hA h1 h2 h3
    refine ⟨fun v => ArtinGaloisProofs.WeilDeligneProjectionFormula.dist (hA.1 v) (fun b => ?_) (h3.1 v), fun v hv => ?_, fun v hv => ?_⟩
    · cases b
      · exact h2.1 v
      · exact h1.1 v
    · rw [h1.2.1 v hv, h2.2.1 v hv, h3.2.1 v hv, hA.2.1 v hv, ArtinGaloisProofs.WeilDeligneProjectionFormula.real_tensor_parameter_add_left]
    · rw [h1.2.2 v hv, h2.2.2 v hv, h3.2.2 v hv, hA.2.2 v hv, ArtinGaloisProofs.WeilDeligneProjectionFormula.complex_tensor_parameter_add_left]
  · intro M _ _ _ _ _ φ ψ η
    refine ⟨fun h0 h1 => ?_, fun h1 h0 => ?_⟩
    · exact ⟨h0.1.trans h1.1, fun x e he => ArtinGaloisProofs.WeilDeligneProjectionFormula.isRes_of_restriction_matrices _ (ArtinGaloisProofs.WeilDeligneProjectionFormula.res_fin hS h0 h1 x e he),
        ArtinGaloisProofs.WeilDeligneProjectionFormula.res_re h0 h1, ArtinGaloisProofs.WeilDeligneProjectionFormula.res_rc h0 h1, ArtinGaloisProofs.WeilDeligneProjectionFormula.res_cc h0 h1⟩
    · exact ⟨fun v ι _ w e he => ArtinGaloisProofs.WeilDeligneProjectionFormula.ind_fin hS h1 h0 v w e he, ArtinGaloisProofs.WeilDeligneProjectionFormula.ind_re h1 h0, ArtinGaloisProofs.WeilDeligneProjectionFormula.ind_co h1 h0⟩

end
