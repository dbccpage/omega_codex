import Mathlib
namespace ArtinSoluble.L.Crys.CrystallineNaturality
open Matrix Submodule
variable {p : ℕ} [Fact p.Prime] {A Γ ν E : Type}

theorem fg_of_compact [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] [Module ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E] {s : Set E}
    (c : IsCompact s) {W : Submodule ℚ_[p] E} [FiniteDimensional ℚ_[p] W] (sub : s ⊆ W) : (span ℤ_[p] s).FG := by
  have b := Module.finBasis ℚ_[p] W
  obtain ⟨M, hM⟩ := (W.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage c).exists_bound_of_continuousOn
    b.equivFunL.continuous.continuousOn
  obtain ⟨q, hq⟩ := NormedField.exists_lt_norm ℚ_[p] (max M 0)
  rw [max_lt_iff] at hq
  refine (fg_span (Set.finite_range fun i => q • (b i : E))).of_le (span_le.2 fun x m => (mem_span_range_iff_exists_fun _).2 ?_)
  have k (i) : ∃ a : ℤ_[p], algebraMap _ ℚ_[p] a * q = b.repr ⟨x, sub m⟩ i := ⟨⟨b.repr ⟨x, sub m⟩ i / q, by
    rw [norm_div, div_le_one hq.2]; exact (norm_le_pi_norm _ i).trans ((hM ⟨x, sub m⟩ m).trans hq.1.le)⟩, div_mul_cancel₀ _ (norm_pos_iff.1 hq.2)⟩
  choose a e using k
  refine ⟨a, Eq.trans ?_ (congrArg Subtype.val (b.sum_repr ⟨x, sub m⟩))⟩
  simp only [← e, mul_smul, algebraMap_smul, coe_sum, coe_smul_of_tower]

theorem exists_lattice [NormedCommRing A] [NormedAlgebra ℚ_[p] A] [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] [Fintype ν] [DecidableEq ν]
    (r : Γ →ₜ* Matrix ν ν A) (B : Submodule ℚ_[p] A) [FiniteDimensional ℚ_[p] B] (h : ∀ g i j, r g i j ∈ B) :
    ∃ (m : ℕ) (V : Γ →ₜ* Matrix (Fin m) (Fin m) ℤ_[p]) (Y : Matrix ν (Fin m) A), Function.Surjective Y.mulVec ∧
      ∀ g, r g * Y = Y * (V g).map fun a => algebraMap ℚ_[p] A (a : ℤ_[p]) := by
  obtain ⟨_, _⟩ : ∃ _ : Algebra ℤ_[p] A, IsScalarTower ℤ_[p] ℚ_[p] A :=
    let _ := ((algebraMap ℚ_[p] A).comp (algebraMap ℤ_[p] _)).toAlgebra; ⟨inferInstance, .of_algebraMap_eq' rfl⟩
  let M := span ℤ_[p] (Set.range fun x : Γ × ν => r x.1 *ᵥ Pi.single x.2 1)
  have : Module.Finite ℤ_[p] M := by
    let _ : TopologicalSpace ν := ⊥
    have : DiscreteTopology ν := ⟨rfl⟩
    exact .of_fg (fg_of_compact (W := (B.subtype.compLeft ν).range) (isCompact_range (continuous_prod_of_discrete_right.2 fun j =>
      (map_continuous r).matrix_mulVec (continuous_const (y := Pi.single j 1)))) (Set.range_subset_iff.2 fun x => ⟨fun i => ⟨_, h x.1 i x.2⟩, by ext; simp⟩))
  have : Module.IsTorsionFree ℤ_[p] A := .of_smul_eq_zero fun a x e => by
    rw [← algebraMap_smul ℚ_[p], smul_eq_zero] at e; simpa using e
  have b := Module.finBasis ℤ_[p] M
  have st (g) : M ≤ M.comap ((r g).mulVecLin.restrictScalars ℤ_[p]) := span_le.2 (Set.range_subset_iff.2 fun x =>
    subset_span ⟨(g * x.1, x.2), by simp only [map_mul, ← mulVec_mulVec]; rfl⟩)
  let F : Γ →* Module.End ℤ_[p] M := ⟨⟨fun g => ((r g).mulVecLin.restrictScalars ℤ_[p]).restrict (st g), by ext; simp⟩, fun _ _ => by ext; simp⟩
  let V := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp F
  have eq (g j) : ∑ i, (V g i j : ℚ_[p]) • (b i).1 = r g *ᵥ (b j).1 := by
    refine Eq.trans ?_ (congrArg Subtype.val (b.sum_repr (F g (b j))))
    rw [coe_sum]
    exact Finset.sum_congr rfl fun i _ => (algebraMap_smul ℚ_[p] (V g i j) _).trans (congrArg (· • (b i).1) (LinearMap.toMatrixAlgEquiv_apply b _ _ _))
  have emb : Topology.IsClosedEmbedding fun c : _ → ℤ_[p] => ∑ i, (c i : ℚ_[p]) • (b i).1 :=
    (continuous_finsetSum _ fun i _ => (continuous_subtype_val.comp (continuous_apply i)).smul continuous_const).isClosedEmbedding fun c d e =>
      b.equivFun.symm.injective (Subtype.ext (by simpa only [b.equivFun_symm_apply, coe_sum, coe_smul, ← algebraMap_smul ℚ_[p] (_ : ℤ_[p]) (b _).1] using! e))
  refine ⟨_, ⟨V, continuous_matrix fun i j => (continuous_apply i).comp (f := fun g i => V g i j) (emb.isEmbedding.continuous_iff.2
    (((map_continuous r).matrix_mulVec continuous_const).congr fun g => (eq g j).symm))⟩, .of fun i l => (b l).1 i, ?_, fun g => ?_⟩
  · refine (LinearMap.range_eq_top (f := mulVecLin _)).1 ((eq_top_iff_forall_basis_mem (Pi.basisFun A ν)).2 fun j => ?_)
    have m : Pi.basisFun A ν j ∈ M := subset_span ⟨(1, j), by simp only [map_one, one_mulVec, Pi.basisFun_apply]⟩
    refine ⟨fun l => algebraMap _ _ (b.repr ⟨_, m⟩ l), Eq.trans ?_ (congrArg Subtype.val (b.sum_repr ⟨_, m⟩))⟩
    rw [coe_sum]; ext; simp [mulVec, dotProduct, Algebra.smul_def, mul_comm]
  · ext i j
    refine (congrFun (eq g j) i).symm.trans ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => (Algebra.smul_def _ ((b l).1 i)).trans (mul_comm _ _)

end ArtinSoluble.L.Crys.CrystallineNaturality
