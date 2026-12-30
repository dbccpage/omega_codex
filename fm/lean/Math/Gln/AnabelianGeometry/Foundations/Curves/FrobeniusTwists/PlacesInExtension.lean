import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.ContractionProper
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.PlacesAboveFinite

namespace PadicSections
namespace G
namespace PlacesOverFiniteExtension

open B WeilBoundSetting FixedPlaceAsymptotics

section Push
variable {k M : Type} [Field k] [Field M] [Algebra k M]

theorem push_mem (s : ConstantPreservingAut₃ k M) (V : HPlace k M) (x : M) :
    x ∈ (HPlace.push s V).1 ↔ s.σ.symm x ∈ V.1 := Iff.rfl

theorem push_constantAut_mul (s t : ConstantPreservingAut₃ k M) (V : HPlace k M) :
    HPlace.push (constantAutComp₂ s t) V = HPlace.push s (HPlace.push t V) := by
  apply Subtype.ext; ext x
  rw [push_mem, push_mem, push_mem]
  rfl

theorem push_constantAut_one (V : HPlace k M) : HPlace.push (constantAutId : ConstantPreservingAut₃ k M) V = V := by
  apply Subtype.ext; ext x
  rw [push_mem]
  rfl

theorem push_constantAut_pow_apply (s : ConstantPreservingAut₃ k M) (j : ℕ) (V : HPlace k M) :
    HPlace.push (constantAutPow s j) V = (HPlace.push s)^[j] V := by
  induction j with
  | zero => exact push_constantAut_one V
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact push_constantAut_mul s (constantAutPow s n) V

end Push

variable {k K0 M : Type} [Field k] [Field K0] [Field M] [Algebra k K0] [Algebra K0 M]
  [Algebra k M] [IsScalarTower k K0 M]

def res [FiniteDimensional K0 M] (W : HPlace k M) : HPlace k K0 :=
  ⟨W.1.comap (algebraMap K0 M), fun c => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact W.2.1 c,
    comap_ne_top_of_finiteDimensional W.1 W.2.2⟩

variable [FiniteDimensional K0 M]

theorem res_mem (W : HPlace k M) (x : K0) : x ∈ (res (K0 := K0) W).1 ↔ algebraMap K0 M x ∈ W.1 := Iff.rfl

theorem res_push_alg (γ : M ≃ₐ[K0] M) (W : HPlace k M) :
    res (K0 := K0) (HPlace.push (ofAlg (k := k) γ) W) = res (K0 := K0) W := by
  apply Subtype.ext; ext x
  rw [res_mem, res_mem, push_mem]
  change γ.symm (algebraMap K0 M x) ∈ W.1 ↔ _
  rw [AlgEquiv.commutes]

theorem res_push (φ : ConstantPreservingAut₃ k M) (ψ : ConstantPreservingAut₃ k K0)
    (h : ∀ x : K0, φ.σ (algebraMap K0 M x) = algebraMap K0 M (ψ.σ x)) (W : HPlace k M) :
    res (HPlace.push φ W) = HPlace.push ψ (res W) := by
  apply Subtype.ext; ext x
  rw [res_mem, push_mem, push_mem, res_mem]
  have e : φ.σ.symm (algebraMap K0 M x) = algebraMap K0 M (ψ.σ.symm x) := by
    apply φ.σ.injective
    rw [RingEquiv.apply_symm_apply, h, RingEquiv.apply_symm_apply]
  rw [e]

theorem res_iter (φ : ConstantPreservingAut₃ k M) (ψ : ConstantPreservingAut₃ k K0)
    (h : ∀ x : K0, φ.σ (algebraMap K0 M x) = algebraMap K0 M (ψ.σ x)) (j : ℕ) (W : HPlace k M) :
    res ((HPlace.push φ)^[j] W) = (HPlace.push ψ)^[j] (res W) := by
  induction j with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', res_push φ ψ h, ih]

theorem exists_over (V : HPlace k K0) : ∃ W : HPlace k M, res W = V := by
  obtain ⟨Q, hQ⟩ := exists_valuationSubring_comap_eq₆ (algebraMap K0 M) V.1
  refine ⟨⟨Q, fun c => ?_, fun hQt => V.2.2 ?_⟩, ?_⟩
  · have h1 := V.2.1 c
    rw [← hQ, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at h1
    exact h1
  · rw [← hQ, hQt]; ext x; simp
  · exact Subtype.ext hQ

theorem fib_finite [IsGalois K0 M] (V : HPlace k K0) : {W : HPlace k M | res W = V}.Finite := by
  have hf := finite_valuationSubring_comap_eq_of_isGalois K0 M V.1
  refine (hf.preimage (Subtype.val_injective.injOn)).subset ?_
  intro W hW
  change W.1.comap (algebraMap K0 M) = V.1
  rw [← (hW : res W = V)]
  rfl

theorem trans [IsGalois K0 M] (W1 W2 : HPlace k M) (h : res (K0 := K0) W1 = res W2) :
    ∃ γ : M ≃ₐ[K0] M, HPlace.push (ofAlg (k := k) γ) W1 = W2 := by
  have htr : ∀ a : K0, algebraMap K0 M a ∈ W1.1 ↔ algebraMap K0 M a ∈ W2.1 := by
    intro a
    rw [← res_mem, ← res_mem, h]
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main K0 M inferInstance W1.1 W2.1 htr
  refine ⟨σ, Subtype.ext ?_⟩
  ext x
  rw [push_mem]
  change σ.symm x ∈ W1.1 ↔ _
  rw [← hσ, AlgEquiv.apply_symm_apply]

end PlacesOverFiniteExtension
end G
end PadicSections
