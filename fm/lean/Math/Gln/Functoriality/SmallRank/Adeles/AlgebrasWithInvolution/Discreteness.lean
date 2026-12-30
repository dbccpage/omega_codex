import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.CongruenceSubgroups
import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.SimultaneousDiagonalisation
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
namespace Sf
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}

theorem ex_l (hN : 0 < N) (A : Arc (E := E) 𝔅 N) (i : A.I) (k : Fin (Module.finrank E 𝔅)) :
    ∃ l : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ, ∀ b, l (A.ψ i b) = A.φ i ((Module.finBasis E 𝔅).repr b k) := by
  let _ := (A.φ i).toAlgebra
  obtain ⟨Ψ, h⟩ := UnitaryBaseChange.Ct.exPsi A hN i
  refine ⟨((Module.finBasis E 𝔅).baseChange ℂ).coord k ∘ₗ Ψ.symm.toLinearMap, fun b => ?_⟩
  simp [← h b, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra]

theorem l_bd (l : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ) {c : ℝ} {X : Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ a a', ‖X a a'‖ ≤ c) : ‖l X‖ ≤ |c| * ∑ a, ∑ a', ‖l (Matrix.single a a' 1)‖ := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a' _ => ?_
  have : Matrix.single a a' (X a a') = X a a' • Matrix.single a a' (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right ((h a a').trans (le_abs_self c)) (norm_nonneg _)

theorem fin_disc (hN : 0 < N) (A : Arc (E := E) 𝔅 N) (Q : Set (FiniteAdelicAlgebra E 𝔅)) (c : ℝ) (hQ : IsCompact Q) :
    {b : 𝔅 | (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b ∈ Q ∧ ∀ i a a', ‖A.ψ i b a a'‖ ≤ c}.Finite := by
  let e := Module.finBasis E 𝔅
  obtain ⟨M, hM, hM'⟩ := DefiniteUnitaryGroup.den_cpt (DefiniteUnitaryGroup.finiteIntegralAdeles E).toAddSubgroup DefiniteUnitaryGroup.isOpen_finiteIntegralAdeles DefiniteUnitaryGroup.den_ad
    (s := ⋃ k, (fun x => (bB E 𝔅).repr x k) '' Q) (isCompact_iUnion fun k => hQ.image (cont_repr _ k))
  choose l hl using fun i k => ex_l hN A i k
  choose σ hσ using fun φ : E →+* ℂ => A.bij.2 (InfinitePlace.mk φ)
  let C : A.I → Fin (Module.finrank E 𝔅) → ℝ := fun i k => |c| * ∑ a, ∑ a', ‖l i k (Matrix.single a a' 1)‖
  have C0 : ∀ i k, 0 ≤ C i k := fun i k => mul_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  let r : ℝ := M * ∑ i, ∑ k, C i k
  have fin := Set.Finite.pi (t := fun _ : Fin (Module.finrank E 𝔅) =>
    {x : E | IsIntegral ℤ x ∧ ∀ φ : E →+* ℂ, ‖φ x‖ ≤ r}) fun _ => Embeddings.finite_of_norm_le E ℂ r
  let F : 𝔅 → Fin (Module.finrank E 𝔅) → E := fun b k => M • e.repr b k
  have hF : Function.Injective F := fun b b' h => by
    have h0 : (M : E) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    refine e.repr.injective (Finsupp.ext fun k => ?_)
    have := congrFun h k
    simp only [F, nsmul_eq_mul] at this
    exact mul_left_cancel₀ h0 this
  refine (fin.preimage hF.injOn).subset fun b hb k _ => ⟨?_, fun φ => ?_⟩
  · have := hM' ((bB E 𝔅).repr ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b) k) (Set.mem_iUnion.2 ⟨k, _, hb.1, rfl⟩)
    rw [repr_one_tmul, ← map_nsmul] at this
    exact (DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff _).1 this
  · show ‖φ (M • e.repr b k)‖ ≤ r
    rw [nsmul_eq_mul, map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← InfinitePlace.apply, ← hσ φ, InfinitePlace.apply, ← hl]
    refine (l_bd _ (hb.2 (σ φ))).trans ?_
    exact (Finset.single_le_sum (fun k _ => C0 (σ φ) k) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ k, C i k) (fun i _ => Finset.sum_nonneg fun k _ => C0 i k)
        (Finset.mem_univ (σ φ)))

end Sf
end UnitaryBaseChange
