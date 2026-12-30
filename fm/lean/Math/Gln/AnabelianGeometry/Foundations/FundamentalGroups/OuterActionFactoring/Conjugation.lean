import Mathlib

namespace PadicSections
namespace G

section
variable {K M : Type} [Field K] [Field M] [Algebra K M]

def KeepsBaseField (τ : M ≃+* M) : Prop :=
  (∀ x : K, ∃ y : K, τ (algebraMap K M x) = algebraMap K M y) ∧
    ∀ x : K, ∃ y : K, τ.symm (algebraMap K M x) = algebraMap K M y

theorem KeepsBaseField.symm {τ : M ≃+* M} (h : KeepsBaseField (K := K) τ) :
    KeepsBaseField (K := K) τ.symm := ⟨h.2, fun x => by simpa using h.1 x⟩

def GaloisConjFun (τ : M ≃+* M) (h : KeepsBaseField (K := K) τ) (g : M ≃ₐ[K] M) : M ≃ₐ[K] M :=
  AlgEquiv.ofRingEquiv (f := τ.symm.trans (g.toRingEquiv.trans τ)) (fun x => by
    obtain ⟨y, hy⟩ := h.2 x
    simp only [RingEquiv.coe_trans, Function.comp_apply, hy,
      AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
    rw [← hy]; simp)

@[simp] theorem galoisConjFun_apply (τ : M ≃+* M) (h : KeepsBaseField (K := K) τ) (g : M ≃ₐ[K] M)
    (x : M) : GaloisConjFun τ h g x = τ (g (τ.symm x)) := rfl

def GaloisConjMulEquiv (τ : M ≃+* M) (h : KeepsBaseField (K := K) τ) : (M ≃ₐ[K] M) ≃* (M ≃ₐ[K] M) where
  toFun := GaloisConjFun τ h
  invFun := GaloisConjFun τ.symm h.symm
  left_inv g := by ext x; simp
  right_inv g := by ext x; simp
  map_mul' g g' := by ext x; simp

@[simp] theorem galoisConjMulEquiv_apply (τ : M ≃+* M) (h : KeepsBaseField (K := K) τ) (g : M ≃ₐ[K] M)
    (x : M) : GaloisConjMulEquiv τ h g x = τ (g (τ.symm x)) := rfl

theorem galoisConjMulEquiv_cont [Algebra.IsIntegral K M] (τ : M ≃+* M) (h : KeepsBaseField (K := K) τ) :
    Continuous (GaloisConjMulEquiv τ h) := by
  classical
  apply continuous_of_continuousAt_one (GaloisConjMulEquiv τ h).toMonoidHom
  rw [ContinuousAt, map_one]
  intro s hs
  rw [krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, hE, hEs⟩ := hs
  let b := Module.finBasis K E
  let t : Finset M := Finset.univ.image (fun i => ((b i : E) : M))
  have hEt : ∀ x ∈ E, x ∈ Algebra.adjoin K (t : Set M) := by
    intro x hx
    have hx' : (⟨x, hx⟩ : E) = ∑ i, (b.repr ⟨x, hx⟩ i) • b i := (b.sum_repr _).symm
    have e : x = ((∑ i, (b.repr ⟨x, hx⟩ i) • b i : E) : M) := congrArg Subtype.val hx'
    rw [e]
    push_cast
    refine Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _
    simp [t]
  let t' : Set M := τ.symm '' (t : Set M)
  have : Finite t' := (t.finite_toSet.image _).to_subtype
  let E' := IntermediateField.adjoin K t'
  have : FiniteDimensional K E' :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  refine ⟨E', inferInstance, fun g hg => ?_⟩
  apply hEs
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hfix : ∀ y ∈ t, GaloisConjMulEquiv τ h g y = y := by
    intro y hy
    have : g (τ.symm y) = τ.symm y := by
      have hm : τ.symm y ∈ E' := IntermediateField.subset_adjoin K t' ⟨y, hy, rfl⟩
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _ hm
    simp [this]
  have := hEt x hx
  have hle : Algebra.adjoin K (t : Set M) ≤
      AlgHom.equalizer ((GaloisConjMulEquiv τ h g : M ≃ₐ[K] M) : M →ₐ[K] M) (AlgHom.id K M) :=
    Algebra.adjoin_le fun y hy => hfix y hy
  exact hle this

end

end G
end PadicSections
