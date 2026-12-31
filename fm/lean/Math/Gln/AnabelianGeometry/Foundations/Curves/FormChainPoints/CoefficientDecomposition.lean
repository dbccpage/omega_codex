import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.ChainComparison
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.LinearDisjointness

noncomputable section

open Classical

namespace PadicSections.G.CoefficientDecomposition₃

theorem decomp {k F : Type} [Field k] [Field F] [Algebra k F] (L : Subfield k) (W : Submodule L k)
    [FiniteDimensional L W] {n : ℕ} (c : Fin n → k) (hc : ∀ a, c a ∈ W) (g : Fin n → F) :
    ∃ A : Fin (Module.finrank L W) → F,
      (∀ r, ∃ ν : Fin n → k, (∀ a, ν a ∈ L) ∧ A r = ∑ a, ν a • g a) ∧
      ∑ a, c a • g a = ∑ r, (((Module.finBasis L W) r : W) : k) • A r := by
  set b := Module.finBasis L W
  let ν : Fin n → Fin (Module.finrank L W) → k := fun a r => ((b.repr ⟨c a, hc a⟩ r : L) : k)
  refine ⟨fun r => ∑ a, ν a r • g a, fun r => ⟨fun a => ν a r, fun a => (b.repr ⟨c a, hc a⟩ r).2, rfl⟩, ?_⟩
  have hca : ∀ a, c a = ∑ r, ν a r * ((b r : W) : k) := by
    intro a
    have h2 := congrArg Subtype.val (b.sum_repr ⟨c a, hc a⟩)
    rw [Submodule.coe_sum] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [Submodule.coe_smul]
    rfl
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hca a, Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm]

end PadicSections.G.CoefficientDecomposition₃
