import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.CompactSubgroupFixedField
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.ValuationSubringExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section

variable {k KK E H : Type} [Field k] [CharZero k] [Field KK] [Algebra k KK] [Group E] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] {af : E →* RingAut KK} {ιH : H →* E} {N N' : Subgroup H}
  [CompactSpace N'] {hk : ∀ f ∈ Set.range (ιH.comp N'.subtype), ∀ c : k, af f (algebraMap k KK c) = algebraMap k KK c}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_hasCuspStabilisers_fixedFieldOfSet (hS : ∀ e : E, ∀ f ∈ Set.range (ιH.comp N'.subtype), e⁻¹ * f * e ∈ Set.range (ιH.comp N'.subtype))
    [N'.Normal] (hNN : N ≤ N') (hO : ∀ z : KK, IsOpen {g : N' | af (ιH.comp N'.subtype g) z = z}) {n : ℕ}
    (x : Fin n → H) (O : Fin n → Place k KK) (hP : HasCuspStabilisers (af.comp ιH) N x O) :
    ∃ O' : Fin n → Place k (fixedFieldOfSet af (Set.range (ιH.comp N'.subtype)) hk), HasCuspStabilisers ((fixedFieldOfSetAction hS).comp ιH) N' x O' := by
  obtain ⟨hG, -⟩ := isGalois_fixedFieldOfSet_range_and_surjective (hk := hk) hO
  have key : ∀ (A : ValuationSubring KK) (f : H), (∀ z ∈ fixedFieldOfSet af (Set.range (ιH.comp N'.subtype)) hk,
      z ∈ A ↔ af (ιH f) z ∈ A) → ∃ g : N', ∀ z, z ∈ A ↔ af (ιH (f * g)) z ∈ A := fun A f hf => by
    obtain ⟨g, hg⟩ := exists_mul_stabilises_valuationSubring (hk := hk) hO A (ιH f) hf
    exact ⟨g, fun z => by rw [map_mul]; exact hg z⟩
  refine ⟨fun c => ⟨(O c).1.comap (algebraMap _ KK), fun s => (O c).2.1 s, valuationSubring_comap_ne_top_of_isAlgebraic₂ (O c).2.2⟩,
    ⟨fun c f => ⟨fun hf => ?_, fun hf => ?_⟩, fun O'' => ?_⟩⟩
  · obtain ⟨g, hg⟩ := key (O c).1 f fun z hz => hf ⟨z, hz⟩
    have h1 := (hP.1 c (f * g)).1 hg
    have h2 : f * g ∈ Cyc (x c) ⊔ N' := sup_le_sup_left hNN _ h1
    have h3 : f = (f * g) * (g : H)⁻¹ := by group
    rw [h3]
    exact mul_mem h2 (inv_mem (Subgroup.mem_sup_right g.2))
  · obtain ⟨y, hy, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hf
    have hy' := (hP.1 c y).2 (Subgroup.mem_sup_left hy)
    intro z
    show (z : KK) ∈ (O c).1 ↔ af (ιH (y * w)) z ∈ (O c).1
    rw [map_mul, ringAutAction_mul_apply₂, show af (ιH w) (z : KK) = z from z.2 _ ⟨⟨w, hw⟩, rfl⟩]
    exact hy' z
  · obtain ⟨A, hA⟩ := exists_valuationSubring_comap_algebraMap_eq₄ (M := fixedFieldOfSet af (Set.range (ιH.comp N'.subtype)) hk) (KK := KK) O''.1
    have hAn : A ≠ ⊤ := fun ht => O''.2.2 (by
      rw [← hA, ht]
      exact ValuationSubring.ext _ _ fun _ => ⟨fun _ => ValuationSubring.mem_top _,
        fun _ => ValuationSubring.mem_top _⟩)
    let Ap : Place k KK := ⟨A, fun s => by
        have := O''.2.1 s
        rw [← hA] at this
        exact this, hAn⟩
    rcases hP.2 Ap with ⟨c, f, hf⟩ | hfree
    · left
      refine ⟨c, f, fun z => ?_⟩
      show (z : KK) ∈ (O c).1 ↔ _
      rw [← hA]
      exact hf z
    · right
      intro f hf
      obtain ⟨g, hg⟩ := key A f fun z hz => by
        have := hf ⟨z, hz⟩
        rw [← hA] at this
        exact this
      have h1 : f * g ∈ N := hfree _ hg
      have h3 : f = (f * g) * (g : H)⁻¹ := by group
      rw [h3]
      exact mul_mem (hNN h1) (inv_mem g.2)

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
