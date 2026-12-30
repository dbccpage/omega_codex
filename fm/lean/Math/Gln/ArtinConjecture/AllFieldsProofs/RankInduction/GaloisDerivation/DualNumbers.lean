import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.GaloisDeformationChart
open ArtinSoluble ArtinSoluble.CA IsLocalRing TrivSqZeroExt ArtinAllFields.EF

section Dual
variable {K : Type} [CommRing K]

theorem dual_isUnit_iff {x : DualNumber K} : IsUnit x ↔ IsUnit x.fst := by
  constructor
  · intro h; exact h.map (fstHom K K K)
  · intro h
    obtain ⟨v, hv⟩ := h
    refine ⟨⟨x, inl (↑v⁻¹ : K) - inr (↑v⁻¹ * ↑v⁻¹ * x.snd), ?_, ?_⟩, rfl⟩ <;> ext <;>
      simp [← hv, mul_comm, mul_left_comm, mul_assoc]

instance dual_isLocalRing [IsLocalRing K] : IsLocalRing (DualNumber K) :=
  .of_isUnit_or_isUnit_one_sub_self fun x => by
    simp only [dual_isUnit_iff, fst_sub, fst_one]
    exact IsLocalRing.isUnit_or_isUnit_one_sub_self x.fst

theorem dual_mem_max [IsLocalRing K] {x : DualNumber K} : x ∈ maximalIdeal (DualNumber K) ↔ x.fst ∈ maximalIdeal K := by
  simp only [mem_maximalIdeal, mem_nonunits_iff, dual_isUnit_iff]

instance dual_isLocalHom_inl [IsLocalRing K] : IsLocalHom (inlHom K K : K →+* DualNumber K) :=
  ⟨fun a h => by simpa [dual_isUnit_iff] using h⟩

instance dual_isLocalHom_fst [IsLocalRing K] : IsLocalHom (fstHom K K K : DualNumber K →ₐ[K] K) :=
  ⟨fun a h => by simpa [dual_isUnit_iff] using h⟩

instance dual_finite : Module.Finite K (DualNumber K) := by
  let L : (K × K) →ₗ[K] DualNumber K :=
    { toFun := fun x => inl x.1 + inr x.2
      map_add' := fun x y => by ext <;> simp [add_add_add_comm]
      map_smul' := fun c x => by ext <;> simp }
  exact Module.Finite.of_surjective L fun x => ⟨(x.fst, x.snd), by ext <;> simp [L]⟩

theorem isCompleteNoetherianLocal_dualNumber₂ [IsCNL K] : IsCNL (DualNumber K) := by
  refine isCNL_of_finite_of_isLocalRing (algebraMap K (DualNumber K)) ?_
  rw [RingHom.finite_algebraMap]; infer_instance


def scaleε (c : K) : DualNumber K →+* DualNumber K where
  toFun x := inl x.fst + inr (c * x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp; ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp; ring

@[simp] theorem scaleε_fst (c : K) (x : DualNumber K) : (scaleε c x).fst = x.fst := by simp [scaleε]
@[simp] theorem scaleε_snd (c : K) (x : DualNumber K) : (scaleε c x).snd = c * x.snd := by simp [scaleε]

theorem inl_mem_nonZeroDivisors [IsDomain K] {a : K} (ha : a ≠ 0) : (inl a : DualNumber K) ∈ nonZeroDivisors (DualNumber K) := by
  have key : ∀ x : DualNumber K, x * inl a = 0 → x = 0 := by
    intro x hx
    have h1 : x.fst * a = 0 := by simpa using congrArg fst hx
    have h2 : a * x.snd = 0 := by simpa [mul_comm] using congrArg snd hx
    ext
    · simpa using (mul_eq_zero.1 h1).resolve_right ha
    · simpa using (mul_eq_zero.1 h2).resolve_left ha
  exact mem_nonZeroDivisors_iff.2 ⟨fun x hx => key x (by rwa [mul_comm] at hx), key⟩

end Dual
end ArtinAllFieldsProofs.GaloisDeformationChart
