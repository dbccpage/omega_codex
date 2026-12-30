import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.MajorArcs.GeometricSideLemmas

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top
namespace MajorArcGeometricSide
variable {r : ℕ} {S : Finset (Pl ℚ)} {R : ℝ}

theorem hb : AdeleComponentProperties ℚ := adelic_analysis_basis_statement ℚ
theorem hl : IdeleLogNormProperties ℚ := adelic_analysis_logarithm_statement ℚ
theorem q_gt (v : Pl ℚ) : 1 < q v := by linarith [(numberFieldPlaces_residueCard_holds ℚ).1 v]
theorem q_pos (v : Pl ℚ) : 0 < q v := one_pos.trans (q_gt v)
def nm (e : Pl ℚ →₀ ℕ) : ℝ := e.prod fun v j => q v ^ j
theorem one_le_divisorNorm (e : Pl ℚ →₀ ℕ) : 1 ≤ nm e := Finset.one_le_prod₀ fun v _ => one_le_pow₀ (q_gt v).le
theorem nm_add (e e' : Pl ℚ →₀ ℕ) : nm (e + e') = nm e * nm e' := Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

theorem idele (e : Pl ℚ →₀ ℕ) : ∃ a : (Ad ℚ)ˣ, pinf a.val = 1 ∧ (∀ v, ‖pv v a.val‖ = (q v ^ e v)⁻¹) ∧ Real.exp (-ln a) = nm e := by
  choose ϖ hϖ using fun v : Pl ℚ => (s_Ve_uniformiserAndDetCompatibility ℚ 1 v).1
  have hn (v : Pl ℚ) : ‖(ϖ v).val‖ = (q v)⁻¹ := by rw [((hb.nrm v _).2.1 1).1 (hϖ v), _root_.zpow_neg_one]
  have hx (u : ∀ v : Pl ℚ, (v.adicCompletion ℚ)ˣ) : ∃ x : Ad ℚ, pinf x = 1 ∧ ∀ v, pv v x = (u v).val ^ e v := by
    refine hb.ex 1 _ (Filter.eventually_cofinite.2 (e.support.finite_toSet.subset fun v hv => ?_))
    by_contra h0
    have : e v = 0 := by simpa using h0
    exact hv (by simp [this])
  obtain ⟨x, x1, x2⟩ := hx ϖ
  obtain ⟨y, y1, y2⟩ := hx fun v => (ϖ v)⁻¹
  have m : x * y = 1 := hb.ext _ _ (by rw [map_mul, x1, y1, map_one, mul_one]) fun v => by
    rw [map_mul, x2, y2, map_one, ← mul_pow, Units.mul_inv, one_pow]
  have h2 v : ‖pv v x‖ = (q v ^ e v)⁻¹ := by rw [x2, norm_pow, hn, inv_pow]
  refine ⟨⟨x, y, m, by rw [mul_comm, m]⟩, x1, h2, ?_⟩
  rw [hl.fin _ e.support x1 fun v hv => by rw [h2, Finsupp.notMem_support_iff.1 hv]; simp, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [h2, Real.log_inv, neg_neg, Real.exp_log (pow_pos (q_pos v) _)]

def cell (R : ℝ) (e : Pl ℚ →₀ ℕ) : Set (Ad ℚ) := {x | ‖pinf x‖ ≤ R ∧ ∀ v, ‖pv v x‖ ≤ q v ^ e v}
theorem cell_le (R : ℝ) (e : Pl ℚ →₀ ℕ) : muA ℚ (cell R e) ≤ .ofReal (nm e * (muA ℚ).real (box R)) := by
  have := (adelicAnalysis_measure_holds ℚ).1
  obtain ⟨a, a1, a2, a3⟩ := idele e
  have sub : cell R e ⊆ (a.val * ·) ⁻¹' box R := fun x hx => ⟨by rw [map_mul, a1, one_mul]; exact hx.1, fun v => by
    rw [map_mul, norm_mul, a2]; exact (inv_mul_le_one₀ (pow_pos (q_pos v) _)).2 (hx.2 v)⟩
  refine (measure_mono sub).trans ((Measure.le_map_apply (continuous_const_mul _).measurable.aemeasurable _).trans (le_of_eq ?_))
  rw [adelic_analysis_aux_three ℚ a, a3, ENNReal.ofReal_mul (zero_le_one.trans (one_le_divisorNorm e)), ofReal_measureReal (adelic_analysis_box_statement ℚ R).measure_lt_top.ne]
  rfl

theorem ord_loc {v : Pl ℚ} (z : Fin r → v.adicCompletion ℚ) : ∃ j : ℕ, max 1 ‖z‖ = q v ^ j := by
  rcases le_or_gt ‖z‖ 1 with h | h
  · exact ⟨0, by rw [max_eq_left h, pow_zero]⟩
  · obtain ⟨i, hi⟩ : ∃ i, ‖z‖ ≤ ‖z i‖ := by
      by_contra c
      exact lt_irrefl _ ((pi_norm_lt_iff (one_pos.trans h)).2 fun i => not_le.1 fun e => c ⟨i, e⟩)
    have e1 : ‖z‖ = ‖z i‖ := le_antisymm hi (norm_le_pi_norm z i)
    have h0 : z i ≠ 0 := norm_pos_iff.1 (one_pos.trans (h.trans_le hi))
    have e := ((hb.nrm v (z i)).2.1 (-WithZero.log (Valued.v (z i)))).1 (by rw [neg_neg, WithZero.exp_log (by simpa using h0)])
    rw [neg_neg, ← e1] at e
    have p : 0 < WithZero.log (Valued.v (z i)) := (one_lt_zpow_iff_right₀ (q_gt v)).1 (e ▸ h)
    exact ⟨(WithZero.log (Valued.v (z i))).toNat, by rw [max_eq_right h.le, e, ← zpow_natCast, Int.toNat_of_nonneg p.le]⟩

theorem ord (S : Finset (Pl ℚ)) (y : Fin r → Ad ℚ) : ∃ e : Pl ℚ →₀ ℕ, den S y = nm e ∧ rowOmega S y = e.support.card ∧ ∀ v ∉ S, ∀ i, ‖pv v (y i)‖ ≤ q v ^ e v := by
  choose j hj using fun v : Pl ℚ => ord_loc fun i => pv v (y i)
  have k v : (if v ∈ S then 0 else j v) ≠ 0 ↔ v ∉ S ∧ 1 < ‖fun i => pv v (y i)‖ := by
    by_cases c : v ∈ S
    · simp [c]
    · rw [ite_eq_right c, and_iff_right c, ← Nat.pos_iff_ne_zero, ← pow_lt_pow_iff_right₀ (q_gt v), pow_zero, ← hj, lt_max_iff, or_iff_right (lt_irrefl _)]
  have f : (Function.support fun v => if v ∈ S then 0 else j v).Finite := by
    refine (Filter.eventually_cofinite.1 (eventually_all.2 fun i => hb.ae (y i))).subset fun v hv c => ?_
    exact ((k v).1 hv).2.not_ge ((pi_norm_le_iff_of_nonneg zero_le_one).2 c)
  obtain ⟨e, he⟩ : ∃ e : Pl ℚ →₀ ℕ, ∀ v, e v = if v ∈ S then 0 else j v := ⟨.ofSupportFinite _ f, fun _ => rfl⟩
  refine ⟨e, ?_, ?_, fun v hv i => ?_⟩
  · have : (fun v => if v ∈ S then 1 else max 1 ‖fun i => pv v (y i)‖) = fun v => q v ^ e v := funext fun v => by
      rw [he, hj]; split_ifs <;> simp
    rw [den, this]
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => Finsupp.mem_support_iff.2 fun c => hv ?_
    simp only [c, pow_zero]
  · rw [rowOmega, ← Set.ncard_coe_finset]
    congr 1
    ext v
    rw [Finset.mem_coe, Finsupp.mem_support_iff, he, k]; rfl
  · rw [he, ite_eq_right hv, ← hj]
    exact (norm_le_pi_norm (fun i => pv v (y i)) i).trans (le_max_right _ _)

theorem one_le_den (y : Fin r → Ad ℚ) : 1 ≤ den S y := let ⟨e, h, _⟩ := ord S y; h ▸ one_le_divisorNorm e

theorem den_congr {y y' : Fin r → Ad ℚ} (h : ∀ v, max 1 ‖fun i => pv v (y i)‖ = max 1 ‖fun i => pv v (y' i)‖) : den S y = den S y' ∧ rowOmega S y = rowOmega S y' := by
  have k (x : ℝ) : 1 < x ↔ 1 < max 1 x := by rw [lt_max_iff, or_iff_right (lt_irrefl _)]
  refine ⟨by simp only [den, h], ?_⟩
  unfold rowOmega
  congr 1
  ext v
  exact and_congr_right fun _ => by rw [k, h, ← k]

theorem den_neg (y : Fin r → Ad ℚ) : den S (-y) = den S y ∧ rowOmega S (-y) = rowOmega S y := den_congr fun v => by
  rw [← norm_neg fun i => pv v (y i)]
  congr 2

theorem within_neg {y : Fin r → Ad ℚ} (h : Within S R y) : Within S R (-y) := fun i => by
  simpa only [Pi.neg_apply, map_neg, norm_neg] using h i

theorem within_meas : MeasurableSet {y : Fin r → Ad ℚ | Within S R y} := by
  refine IsClosed.measurableSet ?_
  simp only [Within, Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter fun i => (isClosed_le (hb.cont.1.comp (continuous_apply i)).norm continuous_const).inter
    (isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_le ((hb.cont.2.2 v).1.comp (continuous_apply i)).norm continuous_const)

theorem den_cont (F : ℕ → ℝ → ℝ) : Continuous fun y : Fin r → Ad ℚ => F (rowOmega S y) (den S y) := by
  refine ((IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_).continuous
  have e i : ∀ᶠ z : Fin r → Ad ℚ in 𝓝 y, IsIntegralAdele₂ (z i - y i) :=
    (hb.opn.isOpen.preimage (f := fun z : Fin r → Ad ℚ => z i - y i) (by fun_prop)).mem_nhds (show IsIntegralAdele₂ (y i - y i) from fun v => by simp)
  filter_upwards [eventually_all.2 e] with z hz
  have := den_congr (S := S) (y := z) (y' := y) fun v => by
    have : IsUltrametricDist (v.adicCompletion ℚ) :=
      IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((hb.nrm v x).2.2 y).2
    refine max_add _ _ ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
    rw [Pi.sub_apply, ← map_sub]; exact hz i v
  rw [this.1, this.2]

end MajorArcGeometricSide
open MajorArcGeometricSide

theorem s_denom : St_denom := by
  intro r _ S C₀ hC
  have C0 : 0 ≤ C₀ := zero_le_one.trans hC
  refine ⟨⌈C₀⌉₊, fun R => ?_⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt R (one_lt_two (α := ℝ))
  obtain ⟨e₀, h₀⟩ : ∃ e₀ : Pl ℚ →₀ ℕ, ∀ v ∈ S, e₀ v = m := ⟨Finsupp.indicator S fun _ _ => m, fun v hv => Finsupp.indicator_of_mem hv _⟩
  obtain ⟨E, hE⟩ := rational_places_aux_one
  have hq (v : Pl ℚ) : q v = ((E.symm v : Nat.Primes) : ℕ) := by rw [q, ← (hE _).1, E.apply_symm_apply]
  have : Countable (Pl ℚ) := E.symm.injective.countable
  have := (adelicAnalysis_measure_holds ℚ).1
  have n0 e : 0 < nm e := one_pos.trans_le (one_le_divisorNorm e)
  set c := (nm e₀ * (muA ℚ).real (box R)) ^ r with hc
  have c0 : 0 ≤ c := pow_nonneg (mul_nonneg (n0 _).le measureReal_nonneg) _
  refine ⟨c * 2 ^ ⌈C₀⌉₊, fun s hs => cover (den_cont fun a b => C₀ ^ a * b ^ (-((r + 1) * s))).aestronglyMeasurable
    (fun y => mul_nonneg (pow_nonneg C0 _) (Real.rpow_nonneg (zero_le_one.trans (one_le_den y)) _)) (fun e : Pl ℚ →₀ ℕ => Set.univ.pi fun _ => cell R (e + e₀))
    (fun e => C₀ ^ e.support.card * nm e ^ (-((r + 1) * s))) (fun e => c * (C₀ ^ e.support.card * nm e ^ (-s))) (fun y hy => ?_) (fun e => ?_)
    (fun e => mul_nonneg c0 (mul_nonneg (pow_nonneg C0 _) (Real.rpow_nonneg (n0 e).le _))) fun u => ?_⟩
  · obtain ⟨e, e1, e2, e3⟩ := ord S y
    refine ⟨e, fun i _ => ⟨(hy i).1, fun v => ?_⟩, by rw [e1, e2]⟩
    by_cases hv : v ∈ S
    · refine ((hy i).2 v hv).trans (hm.le.trans ((pow_le_pow_left₀ zero_le_two ((numberFieldPlaces_residueCard_holds ℚ).1 v) m).trans (pow_le_pow_right₀ (q_gt v).le ?_)))
      rw [Finsupp.add_apply, h₀ v hv]; omega
    · exact (e3 v hv i).trans (pow_le_pow_right₀ (q_gt v).le (Nat.le_add_right _ _))
  · have p : 0 ≤ C₀ ^ e.support.card * nm e ^ (-((r + 1) * s)) := mul_nonneg (pow_nonneg C0 _) (Real.rpow_nonneg (n0 e).le _)
    rw [muP, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_mul_right (pow_le_pow_left' (cell_le R _) r) _).trans ?_
    rw [← ENNReal.ofReal_pow (mul_nonneg (n0 _).le measureReal_nonneg), ← ENNReal.ofReal_mul p, nm_add, mul_assoc (nm e), mul_pow, ← hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have : nm e ^ (-((r + 1) * s)) * nm e ^ r ≤ nm e ^ (-s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (n0 e)]
      refine Real.rpow_le_rpow_of_exponent_le (one_le_divisorNorm e) ?_
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sub_nonneg.2 hs.1.le)]
    calc _ = c * (C₀ ^ e.support.card * (nm e ^ (-((r + 1) * s)) * nm e ^ r)) := by ring
      _ ≤ _ := by gcongr
  · rw [← Finset.mul_sum, mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ c0
    simp only [nm, hq]
    exact denoms (Subtype.val_injective.comp E.symm.injective) (fun v => (E.symm v).2) hs C0 (Nat.le_ceil _) u

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
