import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.TwistedProducts

namespace PadicSections
namespace G

open Matrix

theorem map_iteratedRangeSubmodule_eq_range_twistPartialProd {k : Type} [Field k] (σ : RingAut k) {V : Type} [AddCommGroup V] [Module k V]
    (T : V →+ V) (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v) {n : ℕ}
    (b : Module.Basis (Fin n) k V) (m : Matrix (Fin n) (Fin n) k)
    (hm : ∀ j, T (b j) = ∑ i, m i j • b i) (i : ℕ) :
    (iteratedRangeSubmodule σ T hT i).map (b.equivFun : V →ₗ[k] Fin n → k) =
      LinearMap.range (twistPartialProd σ m i).mulVecLin := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨fun j => (σ ^ i) (b.repr u j), ?_⟩
    rw [← repr_iterate_eq_twistPartialProd_mulVec σ T hT b m hm i u]
    funext r
    simp [Module.Basis.equivFun_apply]
  · rintro ⟨z, rfl⟩
    set w := b.equivFun.symm (fun j => (σ ^ i).symm (z j)) with hwdef
    refine ⟨T^[i] w, ⟨w, rfl⟩, ?_⟩
    have hw : ∀ j, b.repr w j = (σ ^ i).symm (z j) := by
      intro j
      rw [← congrFun (b.equivFun_apply w) j, hwdef, LinearEquiv.apply_symm_apply]
    have h := repr_iterate_eq_twistPartialProd_mulVec σ T hT b m hm i w
    simp only [hw, RingEquiv.apply_symm_apply] at h
    rw [LinearEquiv.coe_coe, Module.Basis.equivFun_apply]
    exact h

theorem stableRank_mat (k : Type) [Field k] (σ : RingAut k)
    (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] (T : V →+ V)
    (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v)
    (b : Module.Basis (Fin (Module.finrank k V)) k V)
    (m : Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k)
    (hm : ∀ j, T (b j) = ∑ i, m i j • b i) : stableRank k T = (twistedMatrixProd m σ).rank := by
  rw [stableRank_eq_finrank_iteratedRange σ T hT, Matrix.rank,
    ← LinearEquiv.finrank_map_eq b.equivFun (iteratedRangeSubmodule σ T hT (Module.finrank k V)),
    map_iteratedRangeSubmodule_eq_range_twistPartialProd σ T hT b m hm]
  rfl

end G
end PadicSections
