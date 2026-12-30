import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.ValuationCount

noncomputable section

namespace PadicSections
namespace G

open Polynomial

section
variable (hF : GaussFundamentalInequality) {k₁ L : Type} [Field k₁] [Field L]
    [Algebra k₁ L] {p : ℕ} {O : ValuationSubring k₁} {z : L} (hS : GrdSet (k₁ := k₁) p z)
    {W : ValuationSubring L} (hG : GrdGauss O z W) {Fb : Type} [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] {res : W →+* Fb}
    (hsurj : Function.Surjective res)
    (hker : ∀ a, res a = 0 ↔ W.valuation (a : L) < 1)
    (hc : ∀ (c : k₁) (hc : c ∈ O) (h' : algebraMap k₁ L c ∈ W),
      res ⟨_, h'⟩ = algebraMap _ Fb (IsLocalRing.residue O ⟨c, hc⟩))
    (hz : z ∈ W)
include hF hS hG hsurj hker hc hz

theorem grdDataExGlueD_fd :
    FiniteDimensional (IntermediateField.adjoin (IsLocalRing.ResidueField O) {res ⟨z, hz⟩}) Fb := by
  classical
  have hb : ∀ s : Finset Fb, LinearIndependent
      (IntermediateField.adjoin (IsLocalRing.ResidueField O) {res ⟨z, hz⟩})
      (fun i : s => (i : Fb)) → s.card ≤ Module.finrank (IntermediateField.adjoin k₁ {z}) L := by
    intro s hs
    have := grdDataExGlueC_count hF hS (ι := Unit) (fun _ => W) (fun a b _ => Subsingleton.elim a b)
      (fun _ => hG) (fun _ => Fb) (fun _ => res) (fun _ => hsurj) (fun _ => hker) (fun _ => hc)
      (fun _ => hz) (fun _ => s.card) (fun _ j => (s.equivFin.symm j : Fb))
      (fun _ => hs.comp _ s.equivFin.symm.injective)
    simpa using this
  have hr := rank_le hb
  exact Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hr Cardinal.natCast_lt_aleph0)

theorem grdDataExGlueD_fun : B.IsFunField (IsLocalRing.ResidueField O) Fb := by
  classical
  have := grdDataExGlueD_fd hF hS hG hsurj hker hc hz
  have : IsAlgClosed k₁ := hS.1
  have := grdDataExGlueA_algClosed O
  refine ⟨?_, ⟨res ⟨z, hz⟩, grdDataExGlueB_trans hG hz hc hker,
    Algebra.IsAlgebraic.of_finite _ _⟩, ?_⟩
  · set K' := IntermediateField.adjoin (IsLocalRing.ResidueField O) {res ⟨z, hz⟩}
    set bs := Module.finBasis K' Fb
    refine ⟨insert (res ⟨z, hz⟩) (Finset.univ.image fun j => (bs j : Fb)), ?_⟩
    rw [eq_top_iff]
    intro a _
    rw [← bs.sum_repr a]
    refine IntermediateField.sum_mem _ fun j _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
    refine IntermediateField.mul_mem _ ?_ ?_
    · have hle : K' ≤ IntermediateField.adjoin (IsLocalRing.ResidueField O)
          (↑(insert (res ⟨z, hz⟩) (Finset.univ.image fun j => (bs j : Fb))) : Set Fb) :=
        IntermediateField.adjoin.mono _ _ _ (by simp)
      exact hle (bs.repr a j).2
    · exact IntermediateField.subset_adjoin _ _ (by simp)
  · intro a ha
    exact minpoly.mem_range_of_degree_eq_one _ _
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible ha.isIntegral))

end

end G
end PadicSections
