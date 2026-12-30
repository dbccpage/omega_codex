import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.InvariantDivisorZeta.TrivialZeta
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.OrbitAdmissible
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.OrbitInduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def divisorWeight (H : F) (E : HDiv k F) : k := E.prod fun P n => grdVal P H ^ n.toNat

theorem divisorWeight_add (H : F) (E Y : HDiv k F) (hE : ∀ P, 0 ≤ E P) (hY : ∀ P, 0 ≤ Y P) :
    divisorWeight H (E + Y) = divisorWeight H E * divisorWeight H Y := by
  classical
  unfold divisorWeight
  have hg : ∀ i ∈ E.support ∪ Y.support, (fun P (n : ℤ) => grdVal P H ^ n.toNat) i 0 = 1 :=
    fun _ _ => by simp
  rw [Finsupp.prod_of_support_subset _ Finsupp.support_add _ hg,
    Finsupp.prod_of_support_subset E Finset.subset_union_left _ hg,
    Finsupp.prod_of_support_subset Y Finset.subset_union_right _ hg, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun V _ => ?_
  rw [Finsupp.add_apply, Int.toNat_add (hE V) (hY V), pow_add]

theorem w_orb (s : ConstantPreservingAut₃ k F) (P : HPlace k F) (n : ℕ)
    (hmin : ∀ j, 0 < j → j < n → (HPlace.push s)^[j] P ≠ P) (H : F) :
    divisorWeight H (grdOrb s P n) = grdOrbC s P n H := by
  classical
  have hval := grdOrb_apply_eq_ite s P n hmin
  set O := (Finset.range n).image fun j => (HPlace.push s)^[j] P with hO
  have hsub : (grdOrb s P n).support ⊆ O := by
    intro V hV
    rw [Finsupp.mem_support_iff, hval] at hV
    split_ifs at hV with h
    · obtain ⟨j, hj, rfl⟩ := h
      exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩
    · exact absurd rfl hV
  unfold divisorWeight
  rw [Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => by simp), hO,
    Finset.prod_image (fun i hi j hj h => push_iterate_inj_of_lt_period s P n hmin
      (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h)]
  unfold grdOrbC
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [hval, if_pos ⟨j, Finset.mem_range.1 hj, rfl⟩]
  simp

end G
end PadicSections
