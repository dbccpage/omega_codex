import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.KrullTopology

noncomputable section

open Topology Filter

namespace PadicSections
namespace V

theorem TowCpt_cpt : KrullTopologyCompact := by
  intro K M _ _ _ halg
  classical
  let R : M → Type := fun a => ↥((minpoly K a).rootSet M)
  letI : ∀ a, TopologicalSpace (R a) := fun _ => ⊥
  haveI : ∀ a, DiscreteTopology (R a) := fun _ => ⟨rfl⟩
  have hroot : ∀ (σ : M ≃ₐ[K] M) (a : M), σ a ∈ (minpoly K a).rootSet M := fun σ a => by
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero (halg.isAlgebraic a).isIntegral, ?_⟩
    rw [show σ a = σ.toAlgHom a from rfl, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  let Φ : (M ≃ₐ[K] M) → ∀ a, R a := fun σ a => ⟨σ a, hroot σ a⟩
  have hind : IsInducing Φ := by
    rw [isInducing_iff_nhds]
    intro σ
    ext U
    rw [Filter.mem_comap, ← map_mul_left_nhds_one σ, Filter.mem_map, TowTop_nhds halg]
    constructor
    · rintro ⟨A, hA⟩
      refine ⟨Set.pi (A : Set M) fun a => {Φ σ a},
        set_pi_mem_nhds A.finite_toSet fun a _ => (isOpen_discrete _).mem_nhds rfl, ?_⟩
      intro ρ hρ
      have hmem : σ⁻¹ * ρ ∈ {τ : M ≃ₐ[K] M | ∀ a ∈ A, τ a = a} := fun a ha => by
        have h' : ρ a = σ a := congrArg Subtype.val (hρ a ha)
        show σ.symm (ρ a) = a
        rw [h']
        exact σ.symm_apply_apply a
      have := hA hmem
      simpa using this
    · rintro ⟨t, ht, htU⟩
      rw [nhds_pi, Filter.mem_pi] at ht
      obtain ⟨I, hI, T, hT, hIT⟩ := ht
      refine ⟨hI.toFinset, fun τ hτ => htU ?_⟩
      apply hIT
      intro a ha
      have hTa : Φ σ a ∈ T a := mem_of_mem_nhds (hT a)
      have he : Φ (σ * τ) a = Φ σ a := Subtype.ext (by
        show σ (τ a) = σ a
        rw [hτ a (hI.mem_toFinset.2 ha)])
      show Φ (σ * τ) a ∈ T a
      rw [he]
      exact hTa
  have hp : ∀ a, IsLocallyConstant (fun f : (∀ a, R a) => ((f a : R a) : M)) := fun a =>
    ((IsLocallyConstant.iff_continuous _).2 (continuous_apply a)).comp _
  let S : Set (∀ a, R a) :=
    (⋂ a, ⋂ b, {f | ((f (a + b) : R _) : M) = (f a : M) + (f b : M)}) ∩
    (⋂ a, ⋂ b, {f | ((f (a * b) : R _) : M) = (f a : M) * (f b : M)}) ∩
    ⋂ k, {f | ((f (algebraMap K M k) : R _) : M) = algebraMap K M k}
  have hS : IsClosed S := by
    refine ((isClosed_iInter fun a => isClosed_iInter fun b => ?_).inter
      (isClosed_iInter fun a => isClosed_iInter fun b => ?_)).inter (isClosed_iInter fun k => ?_)
    · exact TowTop_lcClosed (((hp (a + b)).prodMk (hp a)).prodMk (hp b))
        {z | z.1.1 = z.1.2 + z.2}
    · exact TowTop_lcClosed (((hp (a * b)).prodMk (hp a)).prodMk (hp b))
        {z | z.1.1 = z.1.2 * z.2}
    · exact TowTop_lcClosed (hp (algebraMap K M k)) {z | z = algebraMap K M k}
  have hrange : Set.range Φ = S := by
    ext f
    constructor
    · rintro ⟨σ, rfl⟩
      refine ⟨⟨Set.mem_iInter.2 fun a => Set.mem_iInter.2 fun b => map_add σ a b,
        Set.mem_iInter.2 fun a => Set.mem_iInter.2 fun b => map_mul σ a b⟩,
        Set.mem_iInter.2 fun k => σ.commutes k⟩
    · rintro ⟨⟨hadd, hmul⟩, halgk⟩
      simp only [Set.mem_iInter] at hadd hmul halgk
      have h0 : ((f 0 : R _) : M) = 0 := by
        have := halgk 0
        rwa [map_zero] at this
      have h1 : ((f 1 : R _) : M) = 1 := by
        have := halgk 1
        rwa [map_one] at this
      let φ : M →ₐ[K] M :=
        { toFun := fun a => ((f a : R a) : M)
          map_one' := h1
          map_mul' := hmul
          map_zero' := h0
          map_add' := hadd
          commutes' := halgk }
      have hbij : Function.Bijective φ := Algebra.IsAlgebraic.algHom_bijective φ
      exact ⟨AlgEquiv.ofBijective φ hbij, funext fun a => Subtype.ext rfl⟩
  have hcpt : IsCompact (Set.univ : Set (M ≃ₐ[K] M)) := by
    rw [hind.isCompact_iff, Set.image_univ, hrange]
    exact hS.isCompact
  exact ⟨hcpt⟩

end V
end PadicSections
