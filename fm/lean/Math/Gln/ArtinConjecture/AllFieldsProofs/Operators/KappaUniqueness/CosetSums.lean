import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.PowerSeriesUnits
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Function
namespace KappaUniqueness
open ArtinAllFields.EF.Op ArtinAllFields.Cx.Lc ArtinAllFields.Kron

variable {Z : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [CompactSpace Z] [T2Space Z]

def coset (U : OpenSubgroup Z) (q : Z ⧸ U.toSubgroup) : Set Z := {z | (z : Z ⧸ U.toSubgroup) = q}

theorem isTest_coset (U : OpenSubgroup Z) (q : Z ⧸ U.toSubgroup) : IsTest Set.univ (coset U q) := by
  have := QuotientGroup.discreteTopology (N := U.toSubgroup) U.isOpen
  have c : IsClopen (coset U q) := (isClopen_discrete {q}).preimage QuotientGroup.continuous_mk
  exact ⟨c.isClosed.isCompact, c.isOpen, Set.subset_univ _⟩

theorem integ_periodic {B W : Type} [CommRing B] [AddCommGroup W] [Module B W] {μ : Set Z → B} (d : IsDist Set.univ μ)
    (U : OpenSubgroup Z) [Fintype (Z ⧸ U.toSubgroup)] (φ : Z → W) (hφ : ∀ u ∈ U, ∀ z, φ (z * u) = φ z) :
    ArtinAllFields.Cx.integ μ φ = ∑ q : Z ⧸ U.toSubgroup, μ (coset U q) • φ q.out := by
  have e : φ = fun z => ∑ q : Z ⧸ U.toSubgroup, if z ∈ coset U q then φ q.out else 0 := by
    funext z
    rw [Finset.sum_eq_single (z : Z ⧸ U.toSubgroup)]
    · rw [if_pos (show z ∈ coset U (z : Z ⧸ U.toSubgroup) from rfl)]
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup z
      rw [hu, hφ _ u.2]
    · intro q _ hq; rw [if_neg fun h => hq h.symm]
    · simp
  conv_lhs => rw [e]
  rw [integ_sum d fun q _ => IsSch.ite (isTest_coset U q) _]
  exact Finset.sum_congr rfl fun q _ => by convert integ_ite d.empty (coset U q) (φ q.out)

end KappaUniqueness
