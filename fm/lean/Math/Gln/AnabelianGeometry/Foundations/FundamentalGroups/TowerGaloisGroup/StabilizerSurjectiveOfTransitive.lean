import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

noncomputable section

namespace PadicSections
namespace G

open B

theorem towersStabOnto_of (hM : TowerMonotoneRestrictionOnto) (hT : TowerRelativeTransitive) : InertiaRestrictionSurjective := by
  intro k L A _ _ _ _ _ l S S' hB hSS W W' hWW g hg
  obtain ⟨hle, hext⟩ := hM k L A l S S' hB hSS
  obtain ⟨g2, hg2⟩ := hext g
  let inc : twT k L A l S → twT k L A l S' := fun y => ⟨(y : A), hle y.2⟩
  let W2 : towerPlace k L A l S' := ⟨W'.1.comap g2.symm.toRingHom, by
      intro h
      apply W'.2.1
      rw [eq_top_iff]
      intro a _
      have : g2 a ∈ W'.1.comap g2.symm.toRingHom := by
        rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at this
      simpa using this, by
      intro c
      rw [ValuationSubring.mem_comap]
      have : g2.symm.toRingHom (algebraMap L _ (algebraMap k L c)) =
          algebraMap L _ (algebraMap k L c) := g2.symm.commutes _
      rw [this]; exact W'.2.2 c⟩
  have hmem2 : ∀ a, a ∈ W2.1 ↔ g2.symm a ∈ W'.1 := fun a => Iff.rfl
  have hagree : ∀ (y : twT k L A l S) (y' : twT k L A l S'), (y' : A) = (y : A) →
      (y' ∈ W'.1 ↔ y' ∈ W2.1) := by
    intro y y' hy
    rw [hmem2]
    have hz : g2 (inc (g.symm y)) = y' := by
      apply Subtype.ext
      rw [hg2 (g.symm y) (inc (g.symm y)) rfl, hy]
      simp
    have hz' : g2.symm y' = inc (g.symm y) := by rw [← hz]; simp
    rw [hz', hWW (g.symm y) (inc (g.symm y)) rfl, hWW y y' hy]
    have := hg (g.symm y)
    simp only [AlgEquiv.apply_symm_apply] at this
    rw [← this]
  obtain ⟨τ, hτfix, hτ⟩ := hT k L A l S S' hB hSS W' W2 hagree
  refine ⟨g2.trans τ.symm, ?_, ?_⟩
  · intro a
    change τ.symm (g2 a) ∈ W'.1 ↔ a ∈ W'.1
    rw [← hτ, hmem2]
    simp
  · intro y y' hy
    have h1 : (g2 y' : A) = ((g y : twT k L A l S) : A) := hg2 y y' hy
    have h2 : τ (g2 y') = g2 y' := hτfix (g y) (g2 y') h1
    have h3 : τ.symm (g2 y') = g2 y' := by
      conv_lhs => rw [← h2]
      simp
    change ((τ.symm (g2 y') : twT k L A l S') : A) = _
    rw [h3, h1]

end G
end PadicSections

end
