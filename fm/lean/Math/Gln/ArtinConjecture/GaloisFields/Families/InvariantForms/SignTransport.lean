import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.TensorCoordinates
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.GenEigenSign
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat)

lemma adjoin_comm {H1 H0 A : Type} [AddCommGroup H1] [Module ℂ H1] [AddCommGroup H0] [Module ℂ H0]
    [AddCommGroup A] [Module ℂ A] (G : Submodule ℂ H1) (ι : H1 →ₗ[ℂ] A ⊗[ℂ] H0)
    (O : Set (Module.End ℂ H1 × Module.End ℂ H0))
    (hO : ∀ q ∈ O, ∀ x ∈ G, q.1 x ∈ G ∧ ι (q.1 x) = LinearMap.lTensor A q.2 (ι x)) :
    ∀ P ∈ Algebra.adjoin ℂ O, ∀ x ∈ G, P.1 x ∈ G ∧ ι (P.1 x) = LinearMap.lTensor A P.2 (ι x) := by
  intro P hP
  induction hP using Algebra.adjoin_induction with
  | mem q hq => exact hO q hq
  | algebraMap r =>
    intro x hx
    have h1 : (algebraMap ℂ (Module.End ℂ H1 × Module.End ℂ H0) r).1 x = r • x := rfl
    have h2 : (algebraMap ℂ (Module.End ℂ H1 × Module.End ℂ H0) r).2 = r • LinearMap.id := rfl
    rw [h1, h2, LinearMap.lTensor_smul, LinearMap.lTensor_id, map_smul]
    exact ⟨G.smul_mem r hx, rfl⟩
  | add a b _ _ ha hb =>
    intro x hx
    rw [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add, LinearMap.lTensor_add, LinearMap.add_apply,
      (ha x hx).2, (hb x hx).2]
    exact ⟨G.add_mem (ha x hx).1 (hb x hx).1, rfl⟩
  | mul a b _ _ ha hb =>
    intro x hx
    rw [Prod.fst_mul, Prod.snd_mul, Module.End.mul_apply, Module.End.mul_eq_comp, LinearMap.lTensor_comp,
      LinearMap.comp_apply, (ha _ (hb x hx).1).2, (hb x hx).2]
    exact ⟨(ha _ (hb x hx).1).1, rfl⟩

lemma sign_of (hS : SgnCmp) (hF : ∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.GaloisSignOnCohomology D) : H0_sign := by
  intro B D c W0 C hOK hC hG
  obtain ⟨𝔞, i1, i2, i3, ρa, hmul, hid, hinv, hemb⟩ := hF B D (isGalois_of hG)
  let b := Module.finBasis ℂ 𝔞
  let M : AbsGaloisRat → Matrix (Fin (Module.finrank ℂ 𝔞)) (Fin (Module.finrank ℂ 𝔞)) ℂ := fun g =>
    LinearMap.toMatrix b b (ρa g⁻¹)
  let ψ : Ql B.p →+* ℂ := (B.iC : Ql B.p →+* ℂ)
  let φi : ℂ →+* Ql B.p := (B.iC.symm : ℂ →+* Ql B.p)
  have ψφ : ∀ z, ψ (φi z) = z := B.iC.apply_symm_apply
  refine ⟨_, fun g => (M g).map φi, fun g hg => ?_, fun g g' hg hg' => ?_, fun v hv => ?_, ?_⟩
  · show (LinearMap.toMatrix b b (ρa g⁻¹)).map φi = 1
    rw [hid _ (inv_mem hg), LinearMap.toMatrix_id, Matrix.map_one _ (map_zero φi) (map_one φi)]
  · show (LinearMap.toMatrix b b (ρa (g * g')⁻¹)).map φi = _
    rw [_root_.mul_inv_rev, hmul _ _ (galK_inv hG hg') (galK_inv hG hg), LinearMap.toMatrix_comp b b b,
      Matrix.map_mul]
  · have h : b.equivFun.symm (ψ ∘ v) = 0 := hinv _ fun g hg => by
      refine b.equivFun.injective ?_
      rw [LinearEquiv.apply_symm_apply]
      have h1 := hv g⁻¹ (galK_inv hG hg)
      funext j
      have h2 := congrArg ψ (congrFun h1 j)
      simp only [RingHom.map_mulVec, Matrix.map_map] at h2
      have h3 : (⇑ψ ∘ ⇑φi) = id := funext ψφ
      rw [h3, Matrix.map_id] at h2
      have h4 := congrFun (LinearMap.toMatrix_mulVec_repr b b (ρa g) (b.equivFun.symm (ψ ∘ v))) j
      rw [Module.Basis.equivFun_apply, ← h4, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      simpa [M] using h2
    have h' : ψ ∘ v = 0 := b.equivFun.symm.injective (by rw [h, map_zero])
    exact funext fun j => ψ.injective (by simpa using congrFun h' j)
  intro n χ φ f y hμ hform hsph hinvφ hev hy
  obtain ⟨wt, V, _, _, σ, U, Uw, S, fm, A, hn, hwt, hlev, hsm, hreg, hinvm, hsat, hne, e1, e0, he1, hk1, hb1, hk0, hb0,
    ⟨P, hP, hP1, hP0⟩, hH, hΓ⟩ := hS B D c W0 C hOK hC hG n χ φ f y hμ hform hsph hinvφ hev hy
  obtain ⟨ι, hinj, hrange, hT, descentField2⟩ := hemb wt σ hwt U Uw S fm A hn hlev hsm hreg hinvm hsat hne
  have hadj := adjoin_comm (ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂ D U σ S A (D.β + 1)) ι (EigenspacePreservingHeckePairs D σ U S A) (by
    rintro q ⟨⟨t, φh, hs, hk, rfl⟩, hq⟩ x hx
    exact ⟨hq x hx, hT _ _ t φh hs hk rfl rfl x hx⟩)
  let G1 := geSub C hy (D.β + 1)
  let G0 := geSub C hy D.β
  let T1 := G1 ⊔ C.Bc y (D.β + 1)
  let K := fun j => (co b j ∘ₗ ι).comp e1
  have hcoG : ∀ j, ∀ x ∈ C.GeneralizedEigenvectorsAtPoint y (D.β + 1), co b j (ι (e1 x)) ∈ ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂ D U σ S A D.β := fun j x hx => by
    obtain ⟨z, hz⟩ := hrange _ (he1 x hx)
    rw [← hz, co_lTensor]
    exact (co b j z).2
  have hlift : ∀ j, ∀ x ∈ T1, ∃ z ∈ G0, e0 z = K j x := fun j x hx => by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨z, hz, hze⟩ := hP0 _ (hcoG j u hu)
    refine ⟨z, hz, hze.trans ?_⟩
    show P.2 (co b j (ι (e1 u))) = co b j (ι (e1 (u + v)))
    rw [map_add, hb1 v hv, add_zero, ← co_lTensor b j P.2, ← (hadj P hP _ (he1 u hu)).2, hP1 u hu]
  choose l hl0 hle using fun j => exists_lift T1 G0 (K j) e0 (hlift j)
  refine ⟨LinearMap.pi l, fun x _ j => hl0 j x, fun x hx j => ?_, fun x hx h => ?_, fun h x hx j => ?_,
    fun g hg x hx j => ?_⟩
  · refine hk0 _ (hl0 j x) ((hle j x (Submodule.mem_sup_right hx)).trans ?_)
    show co b j (ι (e1 x)) = 0
    rw [hb1 x hx, map_zero, map_zero]
  · refine hk1 x hx (hinj (he1 x hx) (Submodule.zero_mem _) ?_)
    rw [map_zero]
    refine co_ext b _ fun j => ?_
    exact (hle j x (Submodule.mem_sup_left hx)).symm.trans (hb0 _ (h j))
  · obtain ⟨Q, hQ, hQ1, hQ0⟩ := hH h
    obtain ⟨m1, q1⟩ := hQ1 x hx
    obtain ⟨m0, q0⟩ := hQ0 _ (hl0 j x)
    refine hk0 _ (G0.sub_mem (hl0 j _) m0) ?_
    show e0 (l j (C.hY y h (D.β + 1) *ᵥ x) - C.hY y h D.β *ᵥ l j x) = 0
    rw [map_sub, q0, hle j _ (Submodule.mem_sup_left m1), hle j _ (Submodule.mem_sup_left hx)]
    show co b j (ι (e1 (C.hY y h (D.β + 1) *ᵥ x))) - Q.2 (co b j (ι (e1 x))) = 0
    rw [q1, (hadj Q hQ _ (he1 x hx)).2, co_lTensor, sub_self]
  · obtain ⟨α, Ah, J, ψ', hd, hg1, hg0⟩ := hΓ g hg
    obtain ⟨m1, q1⟩ := hg1 x hx
    refine hk0 _ (G0.sub_mem (hl0 j _) (Submodule.sum_mem _ fun k _ => G0.smul_mem _ (hg0 _ (hl0 k x)).1)) ?_
    show e0 (l j (C.galoisMatrixAtPoint y g (D.β + 1) *ᵥ x) - ∑ k, (M g).map φi j k • (C.galoisMatrixAtPoint y g D.β *ᵥ l k x)) = 0
    rw [map_sub, map_sum, hle j _ (Submodule.mem_sup_left m1), sub_eq_zero]
    show co b j (ι (e1 (C.galoisMatrixAtPoint y g (D.β + 1) *ᵥ x))) = _
    rw [q1, descentField2 g⁻¹ α Ah J ψ' hd _ (he1 x hx), co_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.map_smulₛₗ, (hg0 _ (hl0 k x)).2, hle k x (Submodule.mem_sup_left hx)]
    show _ = ψ (φi (M g j k)) • _
    rw [ψφ]
    rfl

end ArtinGaloisProofs.GenEigenSign
