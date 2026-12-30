import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.WeightBases
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Stabilisers.StabiliserNeighbourhood
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Steps.DetectingSubgroup

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Ee
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cn
variable {X : Ctx p} {A : Arith X.toBase}

theorem additive_hom_apply_pow {U : Subgroup X.F} {φ : U → ℂ_[p]} (h : isContinuousHomToCp p U φ) (u : U) : ∀ m : ℕ, φ (u ^ m) = m * φ u
  | 0 => by
    have := h.2 1 1
    rw [mul_one] at this
    rw [pow_zero, Nat.cast_zero, zero_mul]
    linear_combination -this
  | m + 1 => by
    rw [pow_succ, h.2, additive_hom_apply_pow h u m]
    push_cast
    ring

theorem weight_one_form_eq_pow_mul_of_pow_dvd_ab (M : L0.Mod X) (hM : M.IsFull) {U : Subgroup X.F} (hU : M.V ≤ U) {φ : U → ℂ_[p]}
    (h : φ ∈ HomsOfWeight₂ p X.ρ U 1) (k : ℕ) (v : U) (hv : (v : X.F) ∈ M.V) (hk : ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab v i) :
    ∃ w : U, φ v = (p : ℂ_[p]) ^ k * φ w := by
  have h1 := AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences.restrict_mem_Hw₃ p X.ρ hU h
  obtain ⟨c, hc⟩ := HodgeTateAction.ht_factor (exists_pair_foxDerivationMatrix₂ M).1 (isHom_ab_coord₇ M) (exists_mem_ab_eq₃ M) h1.choose_spec.2.2.1 fun v hv => (hM v).1 hv _ h1
  choose b hb using hk
  obtain ⟨w, hw, e⟩ := exists_mem_ab_eq₃ M b
  refine ⟨⟨w, hU hw⟩, (hc ⟨v, hv⟩).trans (Eq.trans ?_ (congrArg (_ * ·) (hc ⟨w, hw⟩).symm))⟩
  simp only [hb, e, map_mul, map_pow, map_natCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem pow_four_mul_le_relIndex (hI : In p) (hNL : LevelMatricesCocycle p) (hF : ApproximantFamilyExists p) (Φ : Fam A) (N : Subgroup X.F)
    (hc : IsClosed (N : Set X.F)) (hn : ¬ ∃ c, N ≤ Cyc c) (h0 : N ≤ Φ.V 0) :
    ∃ c i : ℕ, ∀ l, i ≤ l → ∀ S : Subgroup X.F, (Φ.V (l + 1)).relIndex S ≠ 0 → (∀ v ∈ N, v ∈ Φ.V l → v ∈ S) →
      ∀ e : ℕ, e + c + (Φ.V l).relIndex (Φ.V 0) ≤ Φ.k l → p ^ (4 * e) ≤ (Φ.V (l + 1)).relIndex S := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  obtain ⟨U, ⟨-, hUo⟩, φ, hφ, hind⟩ := hI.w1 X.H0 X.F X.ρ _ _ _ X.hyp.1 X.hyp.2.1 X.hyp.2.2 X.w01 N hc hn
    {U | U.Normal ∧ IsOpen (U : Set X.F)} ⟨fun _ h => h, fun W hW => by
      have : Finite (X.F ⧸ W) := W.quotient_finite_of_isOpen hW
      have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      exact ⟨W.normalCore, ⟨W.normalCore_normal, Subgroup.isOpen_of_isClosed_of_finiteIndex _
        (W.normalCore_isClosed (W.isClosed_of_isOpen hW))⟩, W.normalCore_le⟩⟩ 4
  have hh : ∀ j, isContinuousHomToCp p U (φ j) := fun j => (hφ j).1.choose_spec.2.2.1
  obtain ⟨n, D, hD, hnN, hb⟩ := exists_points_norm_le_of_linearIndependent₂ (fun u : U => (u : X.F) ∈ N) φ hind
  have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hUo).isCompact
  obtain ⟨D2, hD2⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_pi fun j => (hh j).1 : Continuous fun (u : U) j => φ j u).continuousOn
  obtain ⟨c, hcD⟩ := pow_unbounded_of_one_lt (D * D2) hp1
  obtain ⟨i, hi⟩ := (hF X A).2 Φ U hUo
  refine ⟨c, i, fun l hl S hS hNS e he => ?_⟩
  have hle : Φ.V l ≤ U := (tower_subgroup_antitone Φ hNL hl).trans hi
  obtain ⟨-, -, -, -, -, -, hV0, hVo, hnm, -⟩ := hNL X A Φ.toSc l
  generalize hr : (Φ.V l).relIndex (Φ.V 0) = r at he
  have hr0 : r ≠ 0 := fun h => by
    have := pow_sum_le_relIndex_levelSubgroup₂ Φ.toSc l
    rw [hr, h] at this
    exact absurd this (not_le.2 (pow_pos (Fact.out : p.Prime).pos _))
  have : ((Φ.V l).subgroupOf (Φ.V 0)).Normal := ⟨fun a ha g => hnm g g.2 a ha⟩
  have hpow : ∀ b m, ((n b ^ (r * m) : U) : X.F) ∈ S := fun b m => by
    rw [pow_mul, Subgroup.coe_pow]
    refine S.pow_mem (hNS _ (N.pow_mem (hnN b) r) ?_) m
    rw [← hr]
    exact Subgroup.pow_index_mem ((Φ.V l).subgroupOf (Φ.V 0)) ⟨n b, h0 (hnN b)⟩
  let g : (Fin 4 → Fin (p ^ e)) → U := fun m => n 0 ^ (r * m 0) * n 1 ^ (r * m 1) * n 2 ^ (r * m 2) * n 3 ^ (r * m 3)
  have hg : ∀ j m, φ j (g m) = ∑ b, (r * (m b : ℕ) : ℂ_[p]) * φ j (n b) := fun j m => by
    simp only [g, (hh j).2, additive_hom_apply_pow (hh j), Fin.sum_univ_four, Nat.cast_mul]
  have := card_le_relIndex_of_distinct_cosets (Φ.V (l + 1)) S hS (fun m => (g m : X.F))
    (fun m => S.mul_mem (S.mul_mem (S.mul_mem (hpow _ _) (hpow _ _)) (hpow _ _)) (hpow _ _)) fun m m' hm => ?_
  · rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm] at this
  have hm' := ((Φ.s l).hV _).1 hm
  have b1 : ‖fun j => ∑ b, (r * ((((m' b : ℕ) : ℤ) - (m b : ℕ) : ℤ) : ℂ_[p])) * φ j (n b)‖ ≤
      (p : ℝ) ^ (-(Φ.k l : ℤ)) * D2 := by
    have hD0 : 0 ≤ D2 := (norm_nonneg _).trans (hD2 1 trivial)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    obtain ⟨w, hw⟩ := weight_one_form_eq_pow_mul_of_pow_dvd_ab (Φ.M l) (Φ.full l) hle (hφ j).1 (Φ.k l) ((g m)⁻¹ * g m') hm'.1 hm'.2
    have e1 := (hh j).2 (g m) ((g m)⁻¹ * g m')
    rw [mul_inv_cancel_left, hw, hg, hg, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib] at e1
    have e2 : ∑ b, (r * ((((m' b : ℕ) : ℤ) - (m b : ℕ) : ℤ) : ℂ_[p])) * φ j (n b) = (p : ℂ_[p]) ^ Φ.k l * φ j w := by
      rw [← e1]
      exact Finset.sum_congr rfl fun b _ => by push_cast; ring
    rw [e2, norm_mul, norm_pow, (SenOperatorRankOne.Stmt.rankOneBaseCp p).norm_p, inv_pow, _root_.zpow_neg, zpow_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (fun j => φ j w) j).trans (hD2 w trivial)) (by positivity)
  funext b
  by_contra hne
  have b2 := (norm_le_pi_norm _ b).trans ((hb _).trans (mul_le_mul_of_nonneg_left b1 hD.le))
  have b3 := prime_zpow_neg_lt_norm_intCast (p := p) (m := ((m' b : ℕ) : ℤ) - (m b : ℕ)) (e := e)
    (fun h => hne (Fin.ext (by omega))) (by
      have h1 : (((m b : ℕ) : ℤ)) < p ^ e := by exact_mod_cast (m b).2
      have h2 : (((m' b : ℕ) : ℤ)) < p ^ e := by exact_mod_cast (m' b).2
      rw [abs_lt]
      constructor <;> omega)
  have b4 := prime_zpow_neg_lt_norm_intCast (p := p) (m := r) (e := r) (by exact_mod_cast hr0) (by
    rw [Nat.abs_cast]
    exact_mod_cast Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  rw [Int.cast_natCast] at b4
  rw [norm_mul, mul_left_comm] at b2
  have b5 := ((mul_lt_mul'' b4 b3 (by positivity) (by positivity)).trans_le b2).trans_le
    (mul_le_mul_of_nonneg_left hcD.le (by positivity))
  rw [← zpow_natCast, ← zpow_add₀ hp0.ne', ← zpow_add₀ hp0.ne', zpow_lt_zpow_iff_right₀ hp1] at b5
  omega

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Ee
end
