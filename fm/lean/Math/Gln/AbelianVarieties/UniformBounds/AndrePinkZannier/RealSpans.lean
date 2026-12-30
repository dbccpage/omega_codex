import Gln.AbelianVarieties.UniformBounds.RelativeStatements

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory.P
open SiegelZilberPink SiegelEffective SiegelEffective.U Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

instance ratMatrixCountable {m n : Type} [Finite m] [Finite n] : Countable (Matrix m n ℚ) :=
  inferInstanceAs (Countable (m → n → ℚ))

theorem countable_rat_submodule {M : Type} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] [Countable M] :
    Countable (Submodule ℚ M) := by
  classical
  have hs : Function.Surjective (fun s : Finset M => Submodule.span ℚ (s : Set M)) := fun p => by
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian p : p.FG)
    exact ⟨s, hs⟩
  exact hs.countable

theorem sum_basis_smul_map_coord {n : ℕ} {κ : Type} (b : Module.Basis κ ℚ ℝ) (M : Mat n ℝ) (T : Finset κ)
    (hT : ∀ p q, (b.repr (M p q)).support ⊆ T) : ∑ k ∈ T, b k • toR (M.map (b.coord k)) = M := by
  classical
  ext p q
  conv_rhs => rw [← b.linearCombination_repr (M p q), Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ (hT p q) (fun i a => a • b i) fun _ _ => zero_smul _ _]
  simp only [Matrix.sum_apply, Matrix.smul_apply, toR, Matrix.map_apply, smul_eq_mul, Rat.smul_def, mul_comm]
  rfl

theorem mem_realSpan_iff_forall_map_mem {g h : ℕ} (𝔥 : Pair g h) (Y : Mat g ℝ × Mat h ℝ) :
    Y ∈ rspan 𝔥 ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, (Y.1.map l, Y.2.map l) ∈ 𝔥 := by
  classical
  refine ⟨fun hY => ?_, fun hY => ?_⟩
  · induction hY using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      intro l
      convert 𝔥.smul_mem (l 1) hA using 1
      refine Prod.ext ?_ ?_ <;> ext a b <;>
      · simp only [toR, Matrix.map_apply, Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul]
        rw [mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_one_eq_cast]
    | zero =>
      intro l
      convert 𝔥.zero_mem using 1
      refine Prod.ext ?_ ?_ <;> ext a b <;> simp
    | add x y _ _ a b =>
      intro l
      convert 𝔥.add_mem (a l) (b l) using 1
      refine Prod.ext ?_ ?_ <;> ext p q <;> simp
    | smul c x _ a => exact fun l => a (l.comp (LinearMap.mulLeft ℚ c))
  · let b := Module.Basis.ofVectorSpace ℚ ℝ
    let T := (Finset.univ.biUnion fun q : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) => (b.repr (Y.1 q.1 q.2)).support) ∪
      (Finset.univ.biUnion fun q : (Fin h ⊕ Fin h) × (Fin h ⊕ Fin h) => (b.repr (Y.2 q.1 q.2)).support)
    have e : Y = ∑ k ∈ T, b k • (toR (Y.1.map (b.coord k)), toR (Y.2.map (b.coord k))) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        simp only [Prod.smul_fst]
        exact (sum_basis_smul_map_coord b Y.1 T fun p q => (Finset.subset_biUnion_of_mem
          (fun q : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) => (b.repr (Y.1 q.1 q.2)).support)
          (Finset.mem_univ (p, q))).trans Finset.subset_union_left).symm
      · rw [Prod.snd_sum]
        simp only [Prod.smul_snd]
        exact (sum_basis_smul_map_coord b Y.2 T fun p q => (Finset.subset_biUnion_of_mem
          (fun q : (Fin h ⊕ Fin h) × (Fin h ⊕ Fin h) => (b.repr (Y.2 q.1 q.2)).support)
          (Finset.mem_univ (p, q))).trans Finset.subset_union_right).symm
    rw [e]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hY (b.coord k), rfl⟩)

theorem rs : AndrePinkZannierTheory.RealSpanCharacterisation := fun g h => by
  haveI : Countable (Submodule ℚ (Mat g ℚ)) := countable_rat_submodule
  exact ⟨countable_rat_submodule, LieSubalgebra.toSubmodule_injective.countable, mem_realSpan_iff_forall_map_mem⟩

end AndrePinkZannierTheory.P
