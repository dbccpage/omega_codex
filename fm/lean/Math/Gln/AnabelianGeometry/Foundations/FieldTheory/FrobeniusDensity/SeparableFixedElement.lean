import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.FrobeniusPowers

noncomputable section

namespace PadicSections.G.SeparableFixedElement

open HE

theorem mem_of_fixed {K : Type} [Field K] (E : IntermediateField K (Cl K)) {y : Cl K}
    (hs : IsSeparable E y) (hfix : ∀ h ∈ E.fixingSubgroup, h y = y) : y ∈ E := by
  classical
  have : Normal E (Cl K) := Normal.tower_top_of_normal K E (Cl K)
  have hint : IsIntegral E y := hs.isIntegral
  set P := minpoly E y with hPdef
  have hroot : ∀ z ∈ (P.map (algebraMap E (Cl K))).roots, z = y := by
    intro z hz
    have hP0 : P.map (algebraMap E (Cl K)) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero hint)
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hz
    have hmz : P = minpoly E z :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hz (minpoly.monic hint)
    have horb : z ∈ MulAction.orbit (Cl K ≃ₐ[E] Cl K) y :=
      (Normal.minpoly_eq_iff_mem_orbit (F := E) (E := Cl K)).mp hmz.symm
    obtain ⟨σ, hσ⟩ := horb
    have hmem : σ.restrictScalars K ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact σ.commutes ⟨x, hx⟩
    have := hfix _ hmem
    rw [← hσ]
    exact this
  have hnd : (P.map (algebraMap E (Cl K))).roots.Nodup :=
    Polynomial.nodup_roots ((show P.Separable from hs).map)
  have hcard : (P.map (algebraMap E (Cl K))).roots.card ≤ 1 := by
    rw [← Multiset.toFinset_card_of_nodup hnd]
    have : (P.map (algebraMap E (Cl K))).roots.toFinset ⊆ {y} := by
      intro z hz
      rw [Multiset.mem_toFinset] at hz
      rw [Finset.mem_singleton]
      exact hroot z hz
    exact (Finset.card_le_card this).trans (by simp)
  rw [IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_map] at hcard
  have hpos := minpoly.natDegree_pos hint
  have hcard' : (minpoly E y).natDegree ≤ 1 := hcard
  have hdeg : (minpoly E y).degree = 1 := by
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), show (minpoly E y).natDegree = 1 by omega]
    rfl
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one E y hdeg
  rw [← hc]
  exact c.2

end PadicSections.G.SeparableFixedElement
