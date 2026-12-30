import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.TraceStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.SingleFormStatement

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem ordinaryCover_single_of_family (q : ℕ) (hFam : OrdinaryClassFamily.{u} q) (hAut : SemilinearAutFinite.{u} q)
    (hNH : NonhyperellipticOfFreeAut.{u} q) : OrdinaryCoverSingleForm.{u} q := by
  intro k F _ _ _ _ _ hq hk hFF g hg hg5 hgq τ p hp hpo hτk hτp hτ1 hτfree
  have hnd := hNH k F hq hk hFF g hg (by omega) hgq τ p hp hpo hτk hτp hτ1 hτfree
  let S : Set (ConstantPreservingAut₃ k F × ℕ) := {x | x.2 ≤ 3 ∧
    (∀ c : k, x.1.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ x.2))) ∧
    (x.2 = 0 → (∀ y : F, x.1.σ (x.1.σ y) = y) ∧ ∃ y : F, x.1.σ y ≠ y)}
  have hS : S.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.range 4).finite_toSet
      (fun κ _ => (hAut k F hq hk hFF g hg (by omega) κ).prod (Set.finite_singleton κ))) ?_
    rintro ⟨β, κ⟩ ⟨h3, hc, -⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Finset.coe_range,
      Set.mem_Iio, Set.mem_ofPred_eq, exists_prop]
    exact ⟨κ, by omega, hc, rfl⟩
  have := hS.to_subtype
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  obtain ⟨N, M, f, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hFam k F hq hk hFF g hg (by omega) hgq hnd r
    (fun i => (e.symm i).1.1) (fun i => (e.symm i).1.2) (fun i => (e.symm i).2.2.1)
    (fun i h0 => ((e.symm i).2.2.2 h0).2)
  refine ⟨N, M, f, h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
  · rintro ι hι hι2 hι1 ⟨h, hh⟩
    have hmem : ((ι, 0) : ConstantPreservingAut₃ k F × ℕ) ∈ S :=
      ⟨by norm_num, fun c => by simp [hι c], fun _ => ⟨hι2, hι1⟩⟩
    exact h8 (e ⟨_, hmem⟩) ⟨h, by simpa [Equiv.symm_apply_apply] using hh⟩
  · rintro κ hκ1 hκ3 β hβ ⟨h, hh⟩
    have hmem : ((β, κ) : ConstantPreservingAut₃ k F × ℕ) ∈ S := ⟨hκ3, hβ, fun h0 => by omega⟩
    exact h8 (e ⟨_, hmem⟩) ⟨h, by simpa [Equiv.symm_apply_apply] using hh⟩

end O
end PadicSections
