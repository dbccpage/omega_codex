import Gln.GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.EulerProducts
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.ShiftExistence
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.UnitaryRepresentations
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.ShiftsDetermineCharacter
import Gln.GaussianModel.Foundations.Motives.ArtinInduction.GeometricProgressions
import Gln.GaussianModel.Foundations.Motives.Arithmetic.RegularRepresentation

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations Filter Complex
open QuaternionForms (WeilReal FactorOf)
variable {Z : Flow} {ι : WeilReal →ₜ* Z} {Fr : Nat.Primes → Z} {n : Type} [Fintype n] [DecidableEq n]

theorem exists_hasShifts (π : WeilReal →ₜ* Matrix.unitaryGroup n ℂ) : ∃ μ, HasShifts (fun w => (π w).1.trace) μ := by
  obtain ⟨ρ, u, e⟩ := Completion.exists_isUnitaryRep π
  simpa only [e] using HasShifts.exists_of_unitary u

namespace Completion

theorem factor_eq_det (A : Matrix n n ℂ) (p : Nat.Primes) (s : ℂ) : factor A.charpoly.roots p s = (1 - (p : ℂ) ^ (-s) • A).det⁻¹ := by
  simpa [factor, mul_comm] using (Motives.Induction.det_aeval A (1 - (p : ℂ) ^ (-s) • .X)).symm

theorem isExtra_det {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {V : Submodule ℂ E} (T : V →ₗ[ℂ] V)
    (h : ∀ x, ‖(T x).1‖ = ‖x.1‖) (p : Nat.Primes) {m : ℂ} (l : 0 ≤ m.re) : IsExtra fun s => (1 - (p : ℂ) ^ (-(s + m)) • T).det⁻¹ := by
  let B := stdOrthonormalBasis ℂ V
  have U : T.toMatrix B.toBasis B.toBasis ∈ Matrix.unitaryGroup _ ℂ := (LinearIsometry.toLinearIsometryEquiv ⟨T, h⟩ rfl).toMatrix_mem_unitaryGroup B B
  refine (IsExtra.factor (a := (T.toMatrix B.toBasis B.toBasis).charpoly.roots.map (· * (p : ℂ) ^ (-m))) p
    (Multiset.forall_mem_map_iff.2 fun x k => ?_)).congr fun s _ => .trans ?_ ((factor_eq_det (T.toMatrix B.toBasis B.toBasis) p (s + m)).symm.trans ?_)
  · rw [norm_mul, norm_natCast_cpow_of_pos p.2.pos]
    exact (mul_le_of_le_one_left (by positivity) (norm_root ⟨_, U⟩ x k)).trans (Real.rpow_le_one_of_one_le_of_nonpos (mod_cast p.2.one_le) (by simpa))
  · simp [← LinearMap.det_toMatrix B.toBasis]
  · simp only [factor, Multiset.map_map, Function.comp, neg_add_rev, cpow_add _ _ (Nat.cast_ne_zero.2 p.2.ne_zero), mul_assoc]

theorem IsExtra.of_factorOf {p : Nat.Primes} [Fact p.1.Prime] {χ M} (h : FactorOf (QuaternionForms.WeilGroup.Basic p) χ M) : IsExtra M := by
  induction h with
  | basic b =>
    obtain @⟨V, _, _, _, π, n, θ, u, -⟩ := b
    exact isExtra_det (π.toInvariants (QuaternionForms.WeilGroup.inertia p) θ) (fun x => u.norm θ x) p (by simp; positivity)
  | zero => exact .one
  | add _ _ a b => exact a.mul b
  | neg _ a => exact a.inv

theorem of_colours (pos : ∀ w, Z.pos (ι w) = WeilReal.pos w) (log : ∀ p, Z.pos (Fr p) = Real.log p)
    (h : ∀ (ρ : Zeros.URep Z) μ, HasShifts (fun w => ρ.char (ι w)) μ → Nonempty (Completion (fun p => (ρ.hom (Fr p)).charpoly.roots) μ))
    (π : Z →ₜ* Matrix.unitaryGroup n ℂ) :
    ∃ μ, HasShifts (fun w => (π (ι w)).1.trace) μ ∧ Nonempty (Completion (fun p => (π (Fr p)).1.charpoly.roots) μ) := by
  obtain ⟨α, μ, e, s, c⟩ := induct_twists (P := fun χ => ∃ (α : Nat.Primes → Multiset ℂ) (μ : _), (∀ p (j : ℕ), χ (Fr p ^ j) = ((α p).map (· ^ j)).sum) ∧
      HasShifts (fun w => χ (ι w)) μ ∧ Nonempty (Completion α μ)) π ⟨0, 0, by simp, .zero, ⟨zero⟩⟩
    (fun _ _ ⟨_, _, e, s, ⟨c⟩⟩ ⟨_, _, e', s', ⟨c'⟩⟩ => ⟨_, _, by simp [e, e'], s.add s', ⟨c.add c'⟩⟩) fun ρ β => by
      obtain ⟨d, σ, e⟩ := exists_unitary ρ
      obtain ⟨μ, s⟩ : ∃ μ, HasShifts (fun w => ρ.char (ι w)) μ := by simp only [e]; exact exists_hasShifts (σ.comp ι)
      refine ⟨_, _, fun p j => ?_, by simpa only [pos] using s.shift β, (h ρ μ s).map (·.shift β)⟩
      simp only [Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_left, ← Motives.Induction.trace_pow, ← map_pow]
      rw [cpow_def_of_ne_zero (mod_cast p.2.ne_zero), ← exp_nat_mul, Z.pos_pow, log, Zeros.URep.char]
      push_cast; ring_nf
  obtain rfl : α = fun p => (π (Fr p)).1.charpoly.roots := funext fun p => Motives.Arithmetic.eq_of_power_sums fun j => by
    rw [← e, ← Motives.Induction.trace_pow]; simp
  exact ⟨μ, s, c⟩

end Completion
end FiniteCoverTheory
