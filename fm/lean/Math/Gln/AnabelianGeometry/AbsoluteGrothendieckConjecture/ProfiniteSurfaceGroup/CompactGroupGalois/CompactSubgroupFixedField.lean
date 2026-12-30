import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.NormalFixedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.ArtinTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
noncomputable section

variable {k KK E G : Type} [Field k] [Field KK] [Algebra k KK] [Group E] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {af : E →* RingAut KK} {ι0 : G →* E}
  {hk : ∀ f ∈ Set.range ι0, ∀ c : k, af f (algebraMap k KK c) = algebraMap k KK c}

theorem isGalois_fixedFieldOfSet_range_and_surjective (hO : ∀ z : KK, IsOpen {g : G | af (ι0 g) z = z}) :
    IsGalois (fixedFieldOfSet af (Set.range ι0) hk) KK ∧ ∀ δ : KK ≃ₐ[fixedFieldOfSet af (Set.range ι0) hk] KK,
      ∃ g : G, ∀ z : KK, af (ι0 g) z = δ z := by
  have hF : ∀ z : KK, (∀ g : G, (af.comp ι0) g z = z) →
      z ∈ Set.range (algebraMap (fixedFieldOfSet af (Set.range ι0) hk) KK) := fun z h =>
    ⟨⟨z, by rintro _ ⟨g, rfl⟩; exact h g⟩, rfl⟩
  have hM : ∀ (g : G) (l : fixedFieldOfSet af (Set.range ι0) hk),
      (af.comp ι0) g (algebraMap (fixedFieldOfSet af (Set.range ι0) hk) KK l) = algebraMap _ KK l :=
    fun g l => l.2 _ ⟨g, rfl⟩
  exact ⟨isGalois_of_isOpen_stabiliser (af := af.comp ι0) hO hF, fun δ => exists_group_element_eq_algEquiv (af := af.comp ι0) hO hF hM δ⟩

theorem exists_mul_stabilises_valuationSubring (hO : ∀ z : KK, IsOpen {g : G | af (ι0 g) z = z}) (A : ValuationSubring KK) (f : E)
    (hf : ∀ z ∈ fixedFieldOfSet af (Set.range ι0) hk, z ∈ A ↔ af f z ∈ A) :
    ∃ g : G, ∀ z : KK, z ∈ A ↔ af (f * ι0 g) z ∈ A := by
  obtain ⟨hG, hA⟩ := isGalois_fixedFieldOfSet_range_and_surjective (hk := hk) hO
  obtain ⟨δ, hδ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := fixedFieldOfSet af (Set.range ι0) hk) A (A.comap (af f : KK →+* KK))
    fun l => hf _ l.2
  obtain ⟨g, hg⟩ := hA δ
  exact ⟨g, fun z => (hδ z).trans (by
    show af f (δ z) ∈ A ↔ _
    rw [← hg, ← ringAutAction_mul_apply₂])⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
