import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InnerMapStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.ExtensionByZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages

noncomputable section
namespace ProPGrothendieck.SO.P
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
theorem pl_of (hl : LogarithmsOnPolynomialFunctions) : PlanesFromVectors := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 E _ _ _ _ κ c s θ d U hG o O V T N β γ u m le hV e z n0 n2 n3
  classical
  have H := ad_k hl p Q g a b G h1 h2 h3 h4 h5 E κ c s
  let r : V →ₗ[ℂ_[p]] Q → ℂ_[p] := ⟨⟨fun l => Set.indicator U l.1, fun l l' => Set.indicator_add' _ _ _⟩, fun t l => Set.indicator_const_smul _ t l.1⟩
  have r1 : ∀ l, ∀ y ∈ U, r l y = l.1 y := fun l y => (Set.indicator_of_mem · l.1)
  have r0 : ∀ l, ∀ y ∉ U, r l y = 0 := fun l y => (Set.indicator_of_notMem · l.1)
  have ho : ∀ l, IsZeroExtendedHom U (r l) := fun l => ⟨(hV l).1.1.indicator (by simp [IsClopen.frontier_eq ⟨U.isClosed_of_isOpen o, o⟩]), r0 l, fun y v w x => by
    rw [r1 _ _ v, r1 _ _ x, r1 _ _ (U.mul_mem v x), (hV l).1.2.2 y (le v) w (le x)]⟩
  have lr : ∀ (f : MulAut Q →₀ ℂ_[p]) l (l' : V), (∀ k ∈ f.support, k ∈ κ.range) → lw f l.1 = l' → lw f (r l) = r l' := fun f l l' i w => _root_.funext fun y => (em (y ∈ U)).elim
    (fun v => (logCombination_congr_on_open_subgroup H i o (r1 l) y v).trans ((congrFun w y).trans (r1 _ y v).symm)) fun v => (r0 _ y v).symm ▸ (Finset.sum_apply _ _ _).trans (Finset.sum_eq_zero fun k j => mul_eq_zero_of_right _ (log_apply_eq_zero_of_not_mem H (i k j) o (r0 l) v))
  have lt := fun l => lr θ l _ (fun k j => hG k (Finset.mem_union_left _ j)) (hV l).2.1
  have ld := fun l => lr d l _ (fun k j => hG k (Finset.mem_union_right _ j)) (hV l).2.2
  obtain ⟨ν, hν⟩ : ∃ ν, ν = T - β • 1 := ⟨_, rfl⟩
  rw [← hν] at z
  have nn : ∀ v, N (ν v) = T (N v) - (β - γ) • N v := fun v => by rw [hν, LinearMap.sub_apply, map_sub, ← Module.End.mul_apply, ← e]; simp [sub_smul]; abel
  have nj : ∀ j : ℕ, N ((ν ^ (j + 1)) u) = 0 := fun j => j.rec ((congrArg (fun A : Module.End _ V => N (A u)) (pow_one ν)).trans (by rw [nn, n3, sub_self])) fun j q => by rw [pow_succ', Module.End.mul_apply, nn, q]; simp
  let w := fun j : ℕ => (j.factorial : ℂ_[p])⁻¹ • (ν ^ j) u
  have co : ∀ y n, (∑ j ∈ Finset.range m, monomial j (r (w j) y)).coeff n = r (w n) y := fun y n => by
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    exact ite_eq_left_iff.2 fun i => by simp [w, Module.End.pow_map_zero_of_le (not_lt.1 i) z]
  refine ⟨r (N u), fun y => ∑ j ∈ Finset.range m, monomial j (r (w j) y), ho _, fun i => n0 (Subtype.ext ((Ho_indicator_and_eq_zero_of_restrict (Y := ⟨Q, g, a, b, h1, exists_index_openSubgroup_eq_pow_of_proP Fact.out h2, h3⟩) (hV _).1 o le).2 fun y v => (r1 _ y v).symm.trans (congrFun i y))),
    by rw [lt, n3, map_smul], by rw [ld, n2, map_zero], ⟨m, fun y => natDegree_sum_le_of_forall_le _ _ fun j i => (natDegree_monomial_le _).trans (Finset.mem_range.1 i).le⟩, fun n f i => ?_⟩
  obtain rfl : f = r (w n) := i.trans (_root_.funext fun y => co y n)
  refine ⟨ho _, (ld _).trans (by cases n <;> simp [w, nj]), (lt _).trans (_root_.funext fun y => ?_)⟩
  have : T (w n) = β • w n + ((n : ℂ_[p]) + 1) • w (n + 1) := by
    simp only [w, smul_smul ((n : ℂ_[p]) + 1), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, mul_inv_cancel_left₀ (Nat.cast_add_one_ne_zero (R := ℂ_[p]) n), pow_succ', Module.End.mul_apply, ← map_smul ν]
    simp [hν, smul_sub, smul_comm β]
  rw [this, map_add, map_smul r β, map_smul r (_ + 1), Pi.add_apply, Pi.add_apply, coeff_derivative, co, mul_comm]; rfl
end ProPGrothendieck.SO.P
