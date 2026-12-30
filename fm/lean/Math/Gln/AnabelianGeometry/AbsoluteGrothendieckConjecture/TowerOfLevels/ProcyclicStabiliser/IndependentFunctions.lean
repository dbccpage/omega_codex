import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightDecompositionBounds.Saturation

namespace AbsoluteGrothendieck.LevelTower.Ee
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_points_detecting_independent_functions {T : Type} (Q : T → Prop) (φ : Fin 3 → T → ℂ_[p])
    (h : ∀ r : Fin 3 → ℂ_[p], (∀ u, Q u → ∑ i, r i * φ i u = 0) → r = 0) :
    ∃ (n : Fin 3 → T) (D : ℝ), 0 < D ∧ (∀ b, Q (n b)) ∧
      ∀ t : Fin 3 → ℂ_[p], ‖t‖ ≤ D * ‖fun i => ∑ b, t b * φ i (n b)‖ := by
  classical
  let s : Set (Fin 3 → ℂ_[p]) := {w | ∃ u, Q u ∧ w = fun i => φ i u}
  have top : Submodule.span ℂ_[p] s = ⊤ := by
    by_contra hne
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have e : ∀ w : Fin 3 → ℂ_[p], f w = ∑ i, f (Pi.single i 1) * w i := fun w => by
      conv_lhs => rw [pi_eq_sum_univ' w]
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    have := h (fun i => f (Pi.single i 1)) fun u hu =>
      (e _).symm.trans (hf (Submodule.subset_span ⟨u, hu, rfl⟩))
    refine f0 (LinearMap.ext fun w => ?_)
    rw [e]
    exact Finset.sum_eq_zero fun i _ => by rw [congrFun this i]; simp
  have ex := Submodule.exists_fun_fin_finrank_span_eq ℂ_[p] s
  have r3 : Module.finrank ℂ_[p] (Submodule.span ℂ_[p] s) = 3 := by rw [top]; simp
  rw [r3] at ex
  obtain ⟨w, hw, -, li⟩ := ex
  choose n hn hwn using hw
  obtain ⟨K, hK, hA⟩ := (Fintype.linearCombination ℂ_[p] w).exists_antilipschitzWith
    (LinearMap.ker_eq_bot'.2 fun t ht => funext (Fintype.linearIndependent_iff.1 li t ht))
  refine ⟨n, K, hK, hn, fun t => ?_⟩
  have := hA.le_mul_norm (map_zero _) t
  refine this.trans_eq (congrArg (fun x : Fin 3 → ℂ_[p] => (K : ℝ) * ‖x‖) (funext fun i => ?_))
  simp [Fintype.linearCombination_apply, hwn]

theorem prime_zpow_neg_lt_norm_intCast {m : ℤ} {e : ℕ} (h0 : m ≠ 0) (h : |m| < p ^ e) : (p : ℝ) ^ (-(e : ℤ)) < ‖(m : ℂ_[p])‖ := by
  by_contra hn
  have e1 : ‖(m : ℂ_[p])‖ = ‖(m : ℤ_[p])‖ := by
    rw [← map_intCast (GaussFieldAbelConverse.zc p)]
    exact AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds.norm_padicIntToComplexPadic p _
  rw [not_lt, e1, PadicInt.norm_int_le_pow_iff_dvd] at hn
  exact h0 (Int.eq_zero_of_abs_lt_dvd hn h)

theorem card_le_relIndex_of_distinct_cosets {G : Type} [Group G] (V S : Subgroup G) (h0 : V.relIndex S ≠ 0) {ι : Type} [Fintype ι] (g : ι → G)
    (hg : ∀ m, g m ∈ S) (hi : ∀ m m', (g m)⁻¹ * g m' ∈ V → m = m') : Fintype.card ι ≤ V.relIndex S := by
  have : Finite (S ⧸ V.subgroupOf S) := Subgroup.index_ne_zero_iff_finite.1 h0
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun m => ((⟨g m, hg m⟩ : S) : S ⧸ V.subgroupOf S))
    fun m m' e => hi m m' ((QuotientGroup.eq (s := V.subgroupOf S)).1 e)

end
end AbsoluteGrothendieck.LevelTower.Ee
