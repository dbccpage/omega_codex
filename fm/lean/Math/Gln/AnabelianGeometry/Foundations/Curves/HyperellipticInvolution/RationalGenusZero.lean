import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.DegreeAtLeastTwo

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace RationalGenusZero

open B CastelnuovoDegreeLemmas

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem adj_top (φ : F) :
    IntermediateField.adjoin k {(⟨φ, IntermediateField.mem_adjoin_simple_self k φ⟩ :
      IntermediateField.adjoin k {φ})} = ⊤ := by
  apply IntermediateField.map_injective (IntermediateField.adjoin k {φ}).val
  rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  rfl

theorem rat_fun (hF : IsFunField k F) {φ : F} (hφ : Transcendental k φ) :
    IsFunField k (IntermediateField.adjoin k {φ}) := by
  set K := IntermediateField.adjoin k {φ}
  have ht := adj_top (k := k) φ
  refine ⟨?_, ⟨⟨φ, IntermediateField.mem_adjoin_simple_self k φ⟩, ?_, ?_⟩, ?_⟩
  · rw [← ht]; exact IntermediateField.fg_adjoin_of_finite (Set.finite_singleton _)
  · intro h
    exact hφ ((isAlgebraic_algHom_iff K.val K.val.toRingHom.injective).2 h)
  · constructor
    intro x
    have hx : x ∈ IntermediateField.adjoin k {(⟨φ, IntermediateField.mem_adjoin_simple_self k φ⟩ : K)} := by
      rw [ht]; trivial
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k {(⟨φ, _⟩ : K)})
  · intro a ha
    obtain ⟨c, hc⟩ := hF.2.2 (a : F) ((isAlgebraic_algHom_iff K.val K.val.toRingHom.injective).2 ha)
    exact ⟨c, Subtype.ext hc⟩

theorem genus_zero (hM : MCa) [IsAlgClosed k] (hF : IsFunField k F) {φ : F}
    (hφ : Transcendental k φ) {g : ℤ} (hg : IsGenus k (IntermediateField.adjoin k {φ}) g) :
    g = 0 := by
  set K := IntermediateField.adjoin k {φ}
  have hK := rat_fun hF hφ
  obtain ⟨n, hn⟩ := GenusExistsTwo.genEx k K inferInstance hK
  have e := GenusAscent.genus_unique hg hn
  subst e
  by_contra hne
  have h1 : (1 : ℤ) ≤ n := by omega
  have hφ' : Transcendental k (⟨φ, IntermediateField.mem_adjoin_simple_self k φ⟩ : K) := by
    intro h
    exact hφ ((isAlgebraic_algHom_iff K.val K.val.toRingHom.injective).2 h)
  obtain ⟨-, h2⟩ := PoleDegreeBound.two_le hM hK hn h1 hφ'
  rw [adj_top] at h2
  rw [IntermediateField.finrank_top] at h2
  omega

end RationalGenusZero

end PadicSections.G.Mv
