import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.NonvanishingClass.SimpleZerosBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.NonvanishingClass.BasePointFree

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Topology
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {e : X.Au → ℤ_[p]} {k r c : ℕ} {d : Fin k → SheetWithZero 2 X} {μ : Fin k → ℕ} (p2 : p ≠ 2)
  (nb : ∀ d, IsPointOnSheet A d → ∃ b, A.IsPadicClass p b ∧ ¬ FormVanishesToOrder A b d 1) (z : HasZerosOfExactOrders A e d μ)
include p2 nb z
theorem exists_class_not_formVanishesToOrder_one : ∃ b, ∀ j, A.IsPadicClass p b ∧ ¬ FormVanishesToOrder A b (d j) 1 := by
  choose E hE nE using fun i => nb (d i) (z i).1.1
  choose Φ hΦ using fun j i => exists_Lz_of_Pn p2 (z j).1.1 (hE i)
  have zi : Function.Injective (zC p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  have ne j : (∑ i : Fin k, monomial i.1 (dv (Φ j i) (d j).z 0) : ℂ_[p][X]) ≠ 0 := fun o => nE j ((Vo_iff_forall_dv_eq_zero p2 (hΦ j j)).2 fun t l => by
    obtain rfl : t = 0 := by omega
    simpa [coeff_monomial, Fin.val_inj] using congrArg (coeff · j.1) o)
  obtain ⟨x, hx⟩ := (eventually_all.2 fun j => zi.tendsto_cofinite.eventually (finite_setOfPred_isRoot (ne j)).compl_mem_cofinite).exists
  refine ⟨e + ∑ i : Fin k, x ^ i.1 • E i, fun j => ?_⟩
  obtain ⟨⟨-, -, -, -, -, -, nz, z0⟩, L, m0, v, -⟩ := (z j).1
  have La := Lz_add_sum_smul p2 L (hΦ j) fun i => x ^ i.1
  refine ⟨La.2.2.1, fun o => hx j ?_⟩
  have q := o _ La 0 one_pos
  have r0 := (norm_pos_iff.2 z0).trans_le nz
  have S := coeffBound_sum_and_derivCoeff_sum (fun i => (hΦ j i).1) nz r0 fun i => x ^ i.1
  rw [← one_smul ℂ_[p] (Finset.sum _ _), dv_eq_raK_mul_succ, taylorCoeff_add_smul S.1 L.1 nz r0, one_mul, add_mul, ← dv_eq_raK_mul_succ, ← dv_eq_raK_mul_succ, v _ L 0 m0.bot_lt, zero_add] at q
  have u := congrArg (PowerSeries.coeff 0) S.2
  simp only [PowerSeries.coeff_mk, map_sum, q] at u
  rw [Set.mem_ofPred_eq, IsRoot, eval_finsetSum, u]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial, ← map_pow, mul_comm, ← coe_padicInt_smul_eq_mul]
  exact congrArg (_ • ·) (PowerSeries.coeff_mk _ _).symm
theorem sum_zero_orders_le_rank (lm : SimpleZerosLiftsValues) (sp : ZeroSplits) (ev : A.RankCuspCondition r c) : ∑ i, μ i ≤ r := by
  obtain ⟨b, hb⟩ := exists_class_not_formVanishesToOrder_one p2 nb z
  have T : Tendsto (fun n : ℕ => (p : ℤ_[p]) ^ n) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one (PadicInt.norm_natCast_lt_one_iff.2 dvd_rfl), .of_forall fun n => pow_ne_zero n (NeZero.ne _)⟩
  obtain ⟨t, ht⟩ := (T.eventually (eventually_all.2 fun j => sp p X p2 A e b (d j) (μ j) 0 (zero_family_single z j) (hb j).1 (Nat.zero_le _) (fun _ _ _ l => absurd l (Nat.not_lt_zero _)) (hb j).2)).exists
  choose n d' μ' z' s' h' using ht
  have m1 j i : μ' j i = 1 := (h' j i).2.resolve_right fun o => (z' j i).1.2.2.1 o.1
  obtain rfl : n = μ := funext fun j => by simpa [m1] using s' j
  have inj : ∀ u v : (j : Fin k) × Fin (n j), ∀ s ∈ A.J, ∀ W ∈ (d' u.1 u.2).P, s • W ∈ (d' v.1 v.2).P → u = v := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ s m W a a'
    obtain rfl := (z j).2 j' s m W ((h' j i).1 a) ((h' j' i').1 a')
    rw [(z' j i).2 i' s m W a a']
  exact card_simple_zeros_le_rank (d := fun y => d' (finSigmaFinEquiv.symm y).1 (finSigmaFinEquiv.symm y).2) p2
    (fun y => ⟨((lm p X p2 A).1 _ _).1 (m1 _ _ ▸ zero_family_single (z' _) _), fun y' s m W a a' => finSigmaFinEquiv.symm.injective (inj _ _ s m W a a')⟩) ev
omit p2 nb z
theorem zeroCountUpperBound_holds_of (lm : SimpleZerosLiftsValues) (sp : ZeroSplits) : ZeroCountUpperBound := by
  intro p hp X p2 A e r c hy _ ev he _ k d μ zm
  obtain ⟨D, le, nb⟩ := exists_level_base_point_free p2 hy
  obtain ⟨k₁, d₁, f, z₁, -, s₁⟩ := ((lm p X p2 A).2 D le).1 e k d μ 0 _ zm (hom_indicator_of_le he le) (by rw [pow_zero, one_smul])
  exact Nat.le_of_mul_le_mul_right (s₁.ge.trans (sum_zero_orders_le_rank p2 nb z₁ lm sp ((ev_holds p X p2 A).2 r c D ev le))) (Nat.pos_of_ne_zero ((levelsRanksParameters_holds p X p2 A).2.1 D le).2.2.2.1)
end ProPGrothendieck.CurvesOverTowers
