import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.GeneralizedEigenvectors
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.GenEigenSign

section coord
variable {A H H' : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup H] [Module ℂ H] [AddCommGroup H'] [Module ℂ H']
  {m : ℕ} (b : Module.Basis (Fin m) ℂ A)

def co (j : Fin m) : A ⊗[ℂ] H →ₗ[ℂ] H := (TensorProduct.lid ℂ H).toLinearMap ∘ₗ LinearMap.rTensor H (b.coord j)

lemma co_tmul (j : Fin m) (a : A) (x : H) : co b j (a ⊗ₜ x) = b.coord j a • x := by
  simp [co]

lemma co_lTensor (j : Fin m) (T : H →ₗ[ℂ] H') (z : A ⊗[ℂ] H) : co b j (LinearMap.lTensor A T z) = T (co b j z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp [co_tmul]
  | add u v hu hv => simp [map_add, hu, hv]

lemma co_map (j : Fin m) (R : A →ₗ[ℂ] A) (T : H →ₗ[ℂ] H) (z : A ⊗[ℂ] H) :
    co b j (TensorProduct.map R T z) = ∑ k, LinearMap.toMatrix b b R j k • T (co b k z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    simp only [TensorProduct.map_tmul, co_tmul, map_smul, smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    have h := congrFun (LinearMap.toMatrix_mulVec_repr b b R a) j
    simp only [Matrix.mulVec, dotProduct] at h
    simpa using h.symm
  | add u v hu hv => simp [map_add, hu, hv, Finset.sum_add_distrib]

lemma co_ext (z : A ⊗[ℂ] H) (h : ∀ j, co b j z = 0) : z = 0 := by
  have e : ∀ z : A ⊗[ℂ] H, z = ∑ j, b j ⊗ₜ co b j z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      simp only [co_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
      simp [b.sum_repr]
    | add u v hu hv =>
      conv_lhs => rw [hu, hv]
      simp [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
  rw [e z]; simp [h]
end coord

section lift
variable {L : Type} [Field L] {ψ : L →+* ℂ} {X Y H : Type} [AddCommGroup X] [Module L X] [AddCommGroup Y] [Module L Y]
  [AddCommGroup H] [Module ℂ H]

lemma exists_lift (G1 : Submodule L X) (G0 : Submodule L Y) (k : X →ₛₗ[ψ] H) (e : Y →ₛₗ[ψ] H)
    (h : ∀ x ∈ G1, ∃ z ∈ G0, e z = k x) :
    ∃ l : X →ₗ[L] Y, (∀ x, l x ∈ G0) ∧ ∀ x ∈ G1, e (l x) = k x := by
  let bb := Module.Basis.ofVectorSpace L G1
  have hb : ∀ i, ∃ z : G0, e z = k (bb i : G1).1 := fun i => by
    obtain ⟨z, hz, he⟩ := h _ (bb i).2
    exact ⟨⟨z, hz⟩, he⟩
  choose s hs using hb
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (bb.constr L s)
  refine ⟨G0.subtype ∘ₗ g, fun x => (g x).2, fun x hx => ?_⟩
  have key : e.comp (G0.subtype ∘ₗ g ∘ₗ G1.subtype) = k.comp G1.subtype := bb.ext fun i => by
    show e (g (bb i : G1).1).1 = k (bb i : G1).1
    rw [show g (bb i : G1).1 = s i from (LinearMap.congr_fun hg (bb i)).trans (bb.constr_basis L s i)]
    exact hs i
  exact LinearMap.congr_fun key ⟨x, hx⟩
end lift

section gal
open ArtinGalois.Fam
variable {B : Base} {D : Datum B}

lemma galK_inv (hG : D.IsGal) {g : DworkFamily.St.AbsGaloisRat} (hg : GalK D g) : GalK D g⁻¹ :=
  ⟨inv_mem hg.1, hG _ (inv_mem hg.1)⟩

lemma isGalois_of (hG : D.IsGal) : IsGalois D.F D.K := by
  let M : IntermediateField D.F DworkFamily.St.Qb := IntermediateField.extendScalars D.hFK
  haveI : Normal D.F M := IntermediateField.normal_iff_forall_map_le'.2 fun σ => by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ D.K := hx
    exact hG (σ.restrictScalars ℚ) ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => σ.commutes ⟨z, hz⟩) x hx'
  haveI : IsGalois D.F M := ⟨⟩
  exact IsGalois.of_algEquiv (AlgEquiv.ofRingEquiv (f := RingEquiv.refl D.K) (fun _ => rfl) : M ≃ₐ[D.F] D.K)
end gal

end ArtinGaloisProofs.GenEigenSign
