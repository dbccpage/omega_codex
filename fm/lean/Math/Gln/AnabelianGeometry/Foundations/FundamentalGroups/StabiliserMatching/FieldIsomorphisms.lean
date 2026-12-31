import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois

noncomputable section

namespace PadicSections
namespace G
namespace FixedFieldRange

open B

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem fixed_iff (x : maximalProLExtension k L A l) :
    x ∈ Set.range (algebraMap L (maximalProLExtension k L A l)) ↔ ∀ g : fullTowerGaloisGroup k L A l, g x = x := by
  haveI : IsGalois L (maximalProLExtension k L A l) := twT_isGalois k L A l Set.univ
  exact InfiniteGalois.mem_range_algebraMap_iff_fixed x

theorem range_map (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l)
    (h : isEquivariantTowerIso al th) :
    (algebraMap L (maximalProLExtension k L A l)).range.map th.toRingHom = (algebraMap L' (maximalProLExtension k' L' A' l)).range := by
  have he := h.2.2
  ext y
  simp only [Subring.mem_map, RingHom.mem_range]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    have := (fixed_iff (k := k') (A := A') (l := l) (th (algebraMap L _ x))).2 (fun g' => by
      obtain ⟨g, rfl⟩ := al.surjective g'
      rw [he g, AlgEquiv.commutes])
    obtain ⟨x', hx'⟩ := this
    exact ⟨x', hx'⟩
  · rintro ⟨x', rfl⟩
    have := (fixed_iff (k := k) (A := A) (l := l) (th.symm (algebraMap L' _ x'))).2 (fun g => by
      apply th.injective
      rw [← he g, RingEquiv.apply_symm_apply, AlgEquiv.commutes])
    obtain ⟨x, hx⟩ := this
    exact ⟨_, ⟨x, rfl⟩, by simp [hx]⟩

end FixedFieldRange
end G
end PadicSections
