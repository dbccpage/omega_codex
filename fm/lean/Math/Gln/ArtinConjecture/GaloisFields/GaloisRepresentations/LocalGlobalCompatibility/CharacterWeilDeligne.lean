import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.AbovePStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.RankOneIsomorphism
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.DualAndTensor
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.SpectralNorm

set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section

namespace ArtinGaloisProofs.CharacterWeilDeligne

theorem isWeilDeligne_mono₃ {p n : ℕ} [Fact p.Prime] {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n}
    {r : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} {N : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)}
    (h : PadicHodge.IsWeilDeligneRepOf H ρ r N) (hle : H' ≤ H) (ho : IsOpen (H' : Set (PadicHodge.Γ p))) : PadicHodge.IsWeilDeligneRepOf H' ρ r N := by
  obtain ⟨⟨_, hm, hc⟩, K, W, hK, -, ha, hN, hr⟩ := h
  refine ⟨⟨ho, fun a ha' b hb => hm a (hle ha') b (hle hb), hc.mono hle⟩, K ⊓ H', W, ?_, inf_le_right,
    fun g hg => ha g (Subgroup.mem_inf.1 hg).1, hN, fun g hg => hr g (hle hg)⟩
  rw [Subgroup.coe_inf]
  exact hK.inter ho

end ArtinGaloisProofs.CharacterWeilDeligne

theorem ArtinGalois.Fam.CompatibilityAboveP.weilDeligneOfCharacter_holds : ArtinGalois.Fam.CompatibilityAboveP.CharacterWeilDeligneAboveP := by
  unfold ArtinGalois.Fam.CompatibilityAboveP.CharacterWeilDeligneAboveP
  intro p _ ι K L _ _ ψ χ hχ hLLC hSMO hB ar ε r hL v w e he1 hp Pw hPw i s hi j P hInd hP hopen hsub
  obtain ⟨σ, hσ, hiso⟩ := hPw
  have hW := (hB.2.2.2 ar ε r hL w σ _ hσ hi).2 hp
  have hSP : RegularReciprocity.St.InduceSamePrime (e.b.toRingHom.comp (i.comp (s : DworkFamily.St.Qb →+* DworkFamily.St.Qb)))
      (j.comp (s : DworkFamily.St.Qb →+* DworkFamily.St.Qb)) (s⁻¹ • P) := by
    refine ⟨ArtinGaloisProofs.CharacterHodgeTateWeights.ind_comp hInd s, fun z => ?_⟩
    rw [Ideal.mem_inv_pointwise_smul_iff, hP]
    have hX := ArtinGalois.Fam.HeckeWeakInduction.spectralNormLtOneExtension_holds _ _ e (e.b (i (s (z : DworkFamily.St.Qb))))
    rw [RingEquiv.symm_apply_apply] at hX
    exact hX
  obtain ⟨rr, N, hWD, htr, hfull⟩ := hW _ _ hSP
  obtain ⟨u, X, -, -, -, hN, -⟩ := hfull trivial
  have hN0 : N = 0 := by
    rw [ArtinGaloisProofs.RankOneHeckeRestriction.N1] at hN
    have h1 : N.map ι = 0 := by
      have := congrArg (· * (X⁻¹ : GL (Fin 1) ℂ).val) hN
      simp only [mul_assoc, Units.mul_inv, mul_one, mul_zero, zero_mul] at this
      exact this
    ext a b
    have := congrFun (congrFun h1 a) b
    simpa using this
  subst hN0
  have hle : DworkFamily.St.localGaloisSubgroup j K P ≤ DworkFamily.St.localGaloisSubgroup (j.comp (s : DworkFamily.St.Qb →+* DworkFamily.St.Qb)) L (s⁻¹ • P) := by
    intro γ hγ
    refine ArtinGaloisProofs.CharacterHodgeTateWeights.mem_locR_iff.2 ?_
    rw [ArtinGaloisProofs.CharacterHodgeTateWeights.res_comp]
    exact ⟨ArtinGaloisProofs.CharacterHodgeTateWeights.dec_conj s (ArtinGaloisProofs.CharacterHodgeTateWeights.mem_locR_iff.1 hγ).1, hsub γ hγ⟩
  refine ⟨rr, ?_, ?_⟩
  · have h := ArtinGaloisProofs.CharacterWeilDeligne.isWeilDeligne_mono₃ hWD hle hopen
    have e1 : (DworkFamily.St.pullbackToLocalGalois (j.comp (s : DworkFamily.St.Qb →+* DworkFamily.St.Qb)) ψ) =
        (fun γ => ψ (s⁻¹ * DworkFamily.St.res j γ * s)) := by
      funext γ
      simp only [DworkFamily.St.pullbackToLocalGalois, ArtinGaloisProofs.CharacterHodgeTateWeights.res_comp]
    rw [e1] at h
    exact h
  · intro γ hγ u w' hu hw'
    have hI : RegularReciprocity.St.IsWeilGroupImage (e.b.toRingHom.comp (i.comp (s : DworkFamily.St.Qb →+* DworkFamily.St.Qb))) w'
        (DworkFamily.St.res (j.comp (s : DworkFamily.St.Qb →+* DworkFamily.St.Qb)) γ) := by
      intro x
      rw [ArtinGaloisProofs.CharacterHodgeTateWeights.res_comp]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, hu, hw']
    have ht := htr γ (hle hγ) w' hI
    rw [ArtinGaloisProofs.RankOneHeckeRestriction.nrm_zero, one_mul] at ht
    simp only [LocalCorrespondence.WD.tr, Matrix.trace_fin_one] at ht
    rw [ht, ArtinGaloisProofs.RankOneHeckeRestriction.iso1 hiso w']
