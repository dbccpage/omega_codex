import Gln.AnabelianGeometry.Foundations.FieldTheory.TransportOfStructure.Basic
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.Statements

namespace PadicSections
namespace G

section OpenSubgroupTransport
variable {E A A' : Type} [Field E] [Field A] [Field A'] [Algebra E A] [Algebra E A']
variable (φ : A ≃ₐ[E] A')

abbrev SubgroupConjByFieldIso (N : Subgroup (GaloisClosureAutGroup E A)) : Subgroup (GaloisClosureAutGroup E A') :=
  N.map (ConjByFieldIso φ).toMonoidHom

theorem subgroupConjByFieldIso_mem (N : Subgroup (GaloisClosureAutGroup E A)) (g : GaloisClosureAutGroup E A) :
    ConjByFieldIso φ g ∈ SubgroupConjByFieldIso φ N ↔ g ∈ N := by
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]

theorem subgroupConjByFieldIso_surj (N' : Subgroup (GaloisClosureAutGroup E A')) : ∃ N, SubgroupConjByFieldIso φ N = N' :=
  ⟨N'.comap (ConjByFieldIso φ).toMonoidHom,
    Subgroup.map_comap_eq_self_of_surjective (ConjByFieldIso φ).surjective N'⟩

theorem subgroupConjByFieldIso_geometricAutSubgroup (p : ℕ) : SubgroupConjByFieldIso φ (GeometricAutSubgroup p E A) = GeometricAutSubgroup p E A' := by
  ext g'
  obtain ⟨g, rfl⟩ := (ConjByFieldIso φ).surjective g'
  rw [subgroupConjByFieldIso_mem, conjByFieldIso_mem_geometricGroup_iff]

theorem isOpenNormalGalois_subgroupConjByFieldIso_iff (N : Subgroup (GaloisClosureAutGroup E A)) : IsOpenNormalGalois (SubgroupConjByFieldIso φ N) ↔ IsOpenNormalGalois N := by
  classical
  constructor
  · rintro ⟨hn, s', hs'⟩
    refine ⟨?_, s'.image φ.symm, ?_⟩
    · have : N = (SubgroupConjByFieldIso φ N).comap (ConjByFieldIso φ).toMonoidHom :=
        (Subgroup.comap_map_eq_self_of_injective (ConjByFieldIso φ).injective N).symm
      rw [this]; exact hn.comap _
    · intro g hg
      rw [← subgroupConjByFieldIso_mem φ]
      apply hs'
      intro a' ha'
      have h1 := hg (φ.symm a') (Finset.mem_image_of_mem _ ha')
      have h2 := conjByFieldIso_app φ g (φ.symm a')
      rw [h1, φ.apply_symm_apply] at h2
      exact h2
  · rintro ⟨hn, s, hs⟩
    refine ⟨hn.map _ (ConjByFieldIso φ).surjective, s.image φ, ?_⟩
    intro g' hg'
    obtain ⟨g, rfl⟩ := (ConjByFieldIso φ).surjective g'
    rw [subgroupConjByFieldIso_mem]
    apply hs
    intro a ha
    have h1 := hg' (φ a) (Finset.mem_image_of_mem _ ha)
    rw [conjByFieldIso_app] at h1
    exact φ.injective h1

theorem map_geometricSpanWith_conjByFieldIso (p : ℕ) (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A) :
    (GeometricSpanWith p N x).map (ConjByFieldIso φ).toMonoidHom = GeometricSpanWith p (SubgroupConjByFieldIso φ N) (ConjByFieldIso φ x) := by
  unfold GeometricSpanWith
  rw [MonoidHom.map_closure, Set.image_insert_eq]
  congr 2
  rw [← Subgroup.coe_map, Subgroup.map_inf_eq _ _ _ (ConjByFieldIso φ).injective,
    show Subgroup.map (ConjByFieldIso φ).toMonoidHom (GeometricAutSubgroup p E A) = GeometricAutSubgroup p E A' from
      subgroupConjByFieldIso_geometricAutSubgroup φ p]

theorem conjByFieldIso_mem_geometricSpanWith_iff (p : ℕ) (N : Subgroup (GaloisClosureAutGroup E A)) (x g : GaloisClosureAutGroup E A) :
    ConjByFieldIso φ g ∈ GeometricSpanWith p (SubgroupConjByFieldIso φ N) (ConjByFieldIso φ x) ↔ g ∈ GeometricSpanWith p N x := by
  rw [← map_geometricSpanWith_conjByFieldIso, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]

def GeometricSpanCongr (p : ℕ) (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A) :
    GeometricSpanWith p N x ≃* GeometricSpanWith p (SubgroupConjByFieldIso φ N) (ConjByFieldIso φ x) where
  toFun h := ⟨ConjByFieldIso φ (h : GaloisClosureAutGroup E A), (conjByFieldIso_mem_geometricSpanWith_iff φ p N x h).mpr h.2⟩
  invFun h' := ⟨(ConjByFieldIso φ).symm h', by
    rw [← conjByFieldIso_mem_geometricSpanWith_iff φ p N x, MulEquiv.apply_symm_apply]; exact h'.2⟩
  left_inv h := Subtype.ext ((ConjByFieldIso φ).symm_apply_apply (h : GaloisClosureAutGroup E A))
  right_inv h' := Subtype.ext ((ConjByFieldIso φ).apply_symm_apply (h' : GaloisClosureAutGroup E A'))
  map_mul' h k := Subtype.ext (map_mul (ConjByFieldIso φ) (h : GaloisClosureAutGroup E A) k)

theorem geometricSpanCongr_coe (p : ℕ) (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A)
    (h : GeometricSpanWith p N x) : (GeometricSpanCongr φ p N x h : GaloisClosureAutGroup E A') = ConjByFieldIso φ (h : GaloisClosureAutGroup E A) := rfl

theorem geometricSpanCongr_x (p : ℕ) (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A) :
    GeometricSpanCongr φ p N x ⟨x, geometricSpanWith_mem p N x⟩ = ⟨ConjByFieldIso φ x, geometricSpanWith_mem p _ _⟩ := rfl

end OpenSubgroupTransport

end G
end PadicSections
