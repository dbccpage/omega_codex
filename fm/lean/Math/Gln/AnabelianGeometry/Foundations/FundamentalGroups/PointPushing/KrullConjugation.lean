import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.Defs

noncomputable section

namespace PadicSections
namespace G

section
variable {K M : Type} [Field K] [Field M] [Algebra K M]
open scoped Topology


def BaseRingHomOfAut (τ : M ≃+* M) (h : ∀ a : K, ∃ a' : K, τ (algebraMap K M a) = algebraMap K M a') :
    K →+* K where
  toFun a := Classical.choose (h a)
  map_one' := by
    apply (algebraMap K M).injective
    rw [← Classical.choose_spec (h 1)]; simp
  map_mul' a b := by
    apply (algebraMap K M).injective
    rw [← Classical.choose_spec (h (a * b)), map_mul, map_mul, map_mul,
      ← Classical.choose_spec (h a), ← Classical.choose_spec (h b)]
  map_zero' := by
    apply (algebraMap K M).injective
    rw [← Classical.choose_spec (h 0)]; simp
  map_add' a b := by
    apply (algebraMap K M).injective
    rw [← Classical.choose_spec (h (a + b)), map_add, map_add, map_add,
      ← Classical.choose_spec (h a), ← Classical.choose_spec (h b)]

theorem baseRingHomOfAut_spec (τ : M ≃+* M)
    (h : ∀ a : K, ∃ a' : K, τ (algebraMap K M a) = algebraMap K M a') (a : K) :
    algebraMap K M (BaseRingHomOfAut τ h a) = τ (algebraMap K M a) :=
  (Classical.choose_spec (h a)).symm

theorem isIntegral_map_ringEquiv_of_base_stable (τ : M ≃+* M)
    (h : ∀ a : K, ∃ a' : K, τ (algebraMap K M a) = algebraMap K M a') {x : M}
    (hx : IsIntegral K x) : IsIntegral K (τ x) :=
  IsIntegral.map_of_comp_eq (BaseRingHomOfAut τ h) τ.toRingHom
    (by ext a; simp [baseRingHomOfAut_spec]) hx

def ConjAlgEquivByRingAut (τ : M ≃+* M)
    (h2 : ∀ a : K, ∃ a' : K, τ.symm (algebraMap K M a) = algebraMap K M a') (σ : M ≃ₐ[K] M) :
    M ≃ₐ[K] M :=
  AlgEquiv.ofRingEquiv (f := τ.symm.trans (σ.toRingEquiv.trans τ)) (by
    intro a
    obtain ⟨a', ha'⟩ := h2 a
    have : τ (algebraMap K M a') = algebraMap K M a := by rw [← ha']; simp
    simp [ha', this])

theorem conjAlgEquivByRingAut_apply (τ : M ≃+* M)
    (h2 : ∀ a : K, ∃ a' : K, τ.symm (algebraMap K M a) = algebraMap K M a') (σ : M ≃ₐ[K] M)
    (x : M) : ConjAlgEquivByRingAut τ h2 σ x = τ (σ (τ.symm x)) := rfl



theorem continuous_galois_conj_of_base_stable (c : (M ≃ₐ[K] M) →* (M ≃ₐ[K] M)) (ρ : M ≃+* M)
    (h : ∀ a : K, ∃ a' : K, ρ.symm (algebraMap K M a) = algebraMap K M a')
    (hc : ∀ σ x, c σ x = ρ (σ (ρ.symm x))) : Continuous c := by
  apply continuous_of_continuousAt_one c
  intro s hs
  rw [map_one] at hs
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff K M s).1 hs
  have hfg : E.toSubalgebra.FG := (Subalgebra.fg_iff_finiteType _).2 inferInstance
  obtain ⟨t, ht, htE⟩ := IntermediateField.fg_def.1 (E.fg_of_fg_toSubalgebra hfg)
  have hfin : Finite (ρ.symm '' t : Set M) := (ht.image _).to_subtype
  have hint : ∀ x ∈ (ρ.symm '' t : Set M), IsIntegral K x := by
    rintro _ ⟨y, hy, rfl⟩
    have hyE : y ∈ E := htE ▸ IntermediateField.subset_adjoin K t hy
    have : IsIntegral K y := by
      have := IsIntegral.of_finite K (⟨y, hyE⟩ : E)
      simpa using this.map E.val
    exact isIntegral_map_ringEquiv_of_base_stable ρ.symm h this
  have hE' := IntermediateField.finiteDimensional_adjoin hint
  refine (krullTopology_mem_nhds_one_iff K M _).2 ⟨_, hE', fun σ hσ => hEs ?_⟩
  rw [← htE]
  have key : ∀ x ∈ t, c σ • x = x := by
    intro x hx
    have h1 : σ (ρ.symm x) = ρ.symm x :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _
        (IntermediateField.subset_adjoin K _ ⟨x, hx, rfl⟩)
    show c σ x = x
    rw [hc, h1]; simp
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2
    ((IntermediateField.forall_mem_adjoin_smul_eq_self_iff (F := K) (E := M) (S := t) (m := c σ)).2 key)


def ConjGaloisMulEquiv (τ : M ≃+* M)
    (h1 : ∀ a : K, ∃ a' : K, τ (algebraMap K M a) = algebraMap K M a')
    (h2 : ∀ a : K, ∃ a' : K, τ.symm (algebraMap K M a) = algebraMap K M a') :
    (M ≃ₐ[K] M) ≃* (M ≃ₐ[K] M) where
  toFun := ConjAlgEquivByRingAut τ h2
  invFun := ConjAlgEquivByRingAut τ.symm (by simpa using h1)
  left_inv σ := by ext x; simp [conjAlgEquivByRingAut_apply]
  right_inv σ := by ext x; simp [conjAlgEquivByRingAut_apply]
  map_mul' σ σ' := by ext x; simp [conjAlgEquivByRingAut_apply]

theorem krull_conj_homeomorph_holds : GaloisConjHomeomorphism := by
  intro K M _ _ _ τ h1 h2
  have h1' : ∀ a : K, ∃ a' : K, τ.symm.symm (algebraMap K M a) = algebraMap K M a' := by
    simpa using h1
  refine ⟨{ ConjGaloisMulEquiv τ h1 h2 with
    continuous_toFun := continuous_galois_conj_of_base_stable (ConjGaloisMulEquiv τ h1 h2).toMonoidHom τ h2
      (fun σ x => rfl)
    continuous_invFun := continuous_galois_conj_of_base_stable (ConjGaloisMulEquiv τ h1 h2).symm.toMonoidHom τ.symm h1'
      (fun σ x => rfl) }, fun σ x => rfl⟩

end

end G
end PadicSections
