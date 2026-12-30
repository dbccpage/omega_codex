import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.RestrictionStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.FrobeniusPullback

noncomputable section

namespace PadicSections
namespace G

open B

section InertiaPreservingAutomorphism

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem inertia_inf_fixes_ringEquiv_image [IsGalois L (twT k L A l S)] (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) (σ : twT k L A l S ≃+* twT k L A l S)
    (hL : ∀ x : L, ∃ y : L, σ (algebraMap L _ x) = algebraMap L _ y)
    (hk : ∀ c : k, ∃ c' : k,
      σ (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c'))
    (hW : ∀ W : ValuationSubring (twT k L A l S), twOverSet k L S _ W →
      twOverSet k L S _ (W.comap σ.toRingHom))
    (hst : ∀ y, y ∈ IntermediateField.fixedField H → σ y ∈ IntermediateField.fixedField H)
    (y : twT k L A l S) (hy : ∀ I ∈ towerInertiaGroupsOverSet l S, ∀ g ∈ I ⊓ H, g y = y) :
    ∀ I ∈ towerInertiaGroupsOverSet l S, ∀ g ∈ I ⊓ H, g (σ y) = σ y := by
  rintro I ⟨W, hov, rfl⟩ g hg
  rw [Subgroup.mem_inf] at hg
  obtain ⟨hgW, hgH⟩ := hg
  have hL' : ∀ x : L, ∃ y : L, σ.symm.symm (algebraMap L _ x) = algebraMap L _ y := by
    intro x; rw [RingEquiv.symm_symm]; exact hL x
  have hst' : ∀ y, y ∈ IntermediateField.fixedField H → σ.symm.symm y ∈ IntermediateField.fixedField H := by
    intro y hy; rw [RingEquiv.symm_symm]; exact hst y hy
  set g' := frobeniusConjAut σ.symm hL' g with hg'
  have hg'a : ∀ x, g' x = σ.symm (g (σ x)) := by
    intro x; rw [hg', frobeniusConjAut_apply, RingEquiv.symm_symm]
  have hg'H : g' ∈ H := frobeniusConjAut_mem H hH σ.symm hL' hst' g hgH
  let W' : towerPlace k L A l S := ⟨W.1.comap σ.toRingHom, valuationSubring_comap_ringEquiv_ne_top₂ σ W.1 W.2.1, fun c => by
    show σ (algebraMap L _ (algebraMap k L c)) ∈ W.1
    obtain ⟨c', hc'⟩ := hk c
    rw [hc']; exact W.2.2 c'⟩
  have hov' : twOverSet k L S _ W'.1 := hW W.1 hov
  have hg'W : g' ∈ twStab W' := by
    intro a
    show σ (g' a) ∈ W.1 ↔ σ a ∈ W.1
    rw [hg'a, RingEquiv.apply_symm_apply]
    exact hgW (σ a)
  have h := hy (twStab W') ⟨W', hov', rfl⟩ g' (Subgroup.mem_inf.mpr ⟨hg'W, hg'H⟩)
  rw [hg'a] at h
  have := congrArg σ h
  rwa [RingEquiv.apply_symm_apply] at this

end InertiaPreservingAutomorphism

end G
end PadicSections

end
