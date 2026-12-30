import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.Transfer.ConjugationInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AdjointOperator.ClassUniqueness

namespace AbsoluteGrothendieck.InnerNilpotentPart.TransferCorestriction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_eq_mul_of_approx_mem_line {X : Type} (η κ : X → ℂ_[p]) (D : ℝ) {x0 : X} (h0 : κ x0 ≠ 0)
    (h : ∀ k : ℕ, 1 ≤ k → ∃ a : ℂ_[p], ∀ x, ‖η x - a * κ x‖ * (p : ℝ) ^ k ≤ D * (1 + ‖a‖)) :
    ∃ a : ℂ_[p], ∀ x, η x = a * κ x := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : 0 < ‖κ x0‖ := norm_pos_iff.2 h0
  refine ⟨η x0 / κ x0, fun x => ?_⟩
  have key : η x * κ x0 - η x0 * κ x = 0 := by
    by_contra hne
    have hz := norm_pos_iff.2 hne
    set c := ‖κ x0‖
    set z := ‖η x * κ x0 - η x0 * κ x‖
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hp).eventually_ge_atTop (2 * D / c)).and
      (((tendsto_pow_atTop_atTop_of_one_lt hp).eventually_gt_atTop
        (|D| * (2 + 2 * ‖η x0‖ / c) * (c + ‖κ x‖) / z)).and (eventually_ge_atTop 1)) |>.exists
    obtain ⟨k1, k2, k3⟩ := hk
    obtain ⟨a, ha⟩ := h k k3
    set P := (p : ℝ) ^ k
    have hP : 0 < P := by positivity
    rw [div_le_iff₀ hc] at k1
    rw [div_lt_iff₀ hz] at k2
    have e1 : ‖a‖ * c ≤ ‖η x0‖ + ‖η x0 - a * κ x0‖ := by
      rw [← norm_mul]
      simpa using norm_sub_le (η x0) (η x0 - a * κ x0)
    have e2 : ‖η x0 - a * κ x0‖ ≤ c / 2 * (1 + ‖a‖) := by
      refine le_of_mul_le_mul_right ((ha x0).trans ?_) hP
      nlinarith [norm_nonneg a]
    have e3 : 1 + ‖a‖ ≤ 2 + 2 * ‖η x0‖ / c := by
      have : ‖a‖ - 1 ≤ 2 * ‖η x0‖ / c := by rw [le_div_iff₀ hc]; nlinarith
      linarith
    have e4 : ∀ y, ‖η y - a * κ y‖ * P ≤ |D| * (2 + 2 * ‖η x0‖ / c) := fun y =>
      (ha y).trans (mul_le_mul (le_abs_self D) e3 (by positivity) (abs_nonneg D))
    have e5 : z ≤ ‖η x - a * κ x‖ * c + ‖η x0 - a * κ x0‖ * ‖κ x‖ := by
      rw [← norm_mul, ← norm_mul]
      refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
      exact congrArg norm (by ring)
    have e6 := mul_le_mul_of_nonneg_right (e4 x) hc.le
    have e7 := mul_le_mul_of_nonneg_right (e4 x0) (norm_nonneg (κ x))
    have e8 := mul_le_mul_of_nonneg_right e5 hP.le
    nlinarith
  field_simp
  linear_combination key

theorem norm_prime_padicComplex₄ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), padicComplex_norm_algebraMap, Padic.norm_p]

theorem ne_zero_and_norm_mul_pow_seven_le_one {n m h k : ℕ} (hh : 10 ≤ h) (e : n * m = p ^ (h * k)) (hm : m ≤ p ^ (3 * k)) :
    n ≠ 0 ∧ ‖(n : ℂ_[p])‖ * ((p : ℝ) ^ k) ^ 7 ≤ 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 ⟨m, e.symm⟩
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro_left _ e)
  rw [← pow_add] at e
  have e1 := Nat.pow_right_injective hp.two_le e
  have e2 := (Nat.pow_le_pow_iff_right hp.one_lt).1 hm
  have e3 : k * 7 ≤ j := by nlinarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  refine ⟨pow_ne_zero _ hp.ne_zero, ?_⟩
  rw [Nat.cast_pow, norm_pow, norm_prime_padicComplex₄, ← pow_mul, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
  exact pow_le_pow_right₀ hp1 e3

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] {V : Subgroup F}
  {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {T : Module.End ℂ_[p] (F → ℂ_[p])}

def restrictFromTop (V : Subgroup F) (φ : (⊤ : Subgroup F) → ℂ_[p]) : V → ℂ_[p] := fun v => φ ⟨v, Subgroup.mem_top _⟩

omit [IsTopologicalGroup F] in
theorem restriction_mem_hm {φ : (⊤ : Subgroup F) → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p ⊤) : restrictFromTop V φ ∈ HomsKillingCusps p V :=
  ⟨⟨hφ.1.1.comp (continuous_subtype_val.subtype_mk _), fun u v => hφ.1.2 ⟨u, trivial⟩ ⟨v, trivial⟩⟩,
    fun r hr => hφ.2 ⟨r, trivial⟩ hr⟩

omit [IsTopologicalGroup F] in
theorem restriction_mem_ew (hB : Bas p ρ T ⊤) (hB' : Bas p ρ T V) {k : ℤ} {φ : (⊤ : Subgroup F) → ℂ_[p]}
    (hφ : φ ∈ WeightHomSpan p ρ ⊤ k) : restrictFromTop V φ ∈ WeightHomSpan p ρ V k := by
  have h := (hB.sub k).2 _ hφ
  exact hB'.tw 2 k _ (restriction_mem_hm h) _ (AdjointOperator.ad_pol_le le_top (hB.ext φ h).1) (fun v => AdjointOperator.extendByZero_coe_apply φ ⟨v, trivial⟩)
    fun v => hB.wt 2 k φ hφ _ (hB.ext φ h).1 (AdjointOperator.extendByZero_coe_apply φ) ⟨v, trivial⟩

omit [IsTopologicalGroup F] in
theorem cj_restriction (hV : V.Normal) (q : F) {φ : (⊤ : Subgroup F) → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p ⊤) :
    cj p hV q (restrictFromTop V φ) = restrictFromTop V φ := by
  funext v
  exact congrFun (cj_eq_self_of_mem₂ (V := ⊤) inferInstance (q := q) trivial hφ) ⟨v, trivial⟩

omit [IsTopologicalGroup F] in
theorem map_pow_of_mem_hm {φ : V → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p V) (v : V) (n : ℕ) : φ (v ^ n) = n * φ v := by
  induction n with
  | zero => simp [AdjointOperator.ad_hom1 hφ]
  | succ n ih => rw [pow_succ, hφ.1.2, ih]; push_cast; ring

theorem nn_mem_ew_one (hB : Bas p ρ T V) {φ κ : V → ℂ_[p]} (hφ : φ ∈ WeightHomSpan p ρ V 0) (hκ : κ ∈ WeightHomSpan p ρ V 1)
    {f : F → ℂ_[p]} (h : HasBilinearPart p V ![φ] ![κ] f) (hk : FactorsThroughCuspQuotient f) : (fun v : V => NN p T f v) ∈ WeightHomSpan p ρ V 1 := by
  obtain ⟨n0, h0, n1, h1, e⟩ := hB.dec _ (AdjointOperator.ad_low hB 0 1 (by simpa using hφ) (by simpa using hκ) h hk)
  have e' : ∀ u : V, (T f - f) u = n0 u + n1 u := fun u => by simpa using congrFun e u
  have hf : T f - f ∈ AdjointOperator.quotientPolynomialFunctions p V 3 :=
    Submodule.sub_mem _ ⟨(hB.st 3 f h.1).1, (hB.st 3 f h.1).2.2 hk⟩ ⟨h.1, hk⟩
  have : (fun v : V => NN p T f v) = n1 := funext fun v => AdjointOperator.ad_Thom hB hf h0 h1 e' v
  rw [this]
  exact h1

theorem exists_subgroup_index_le_conj_sub_mem (hcharDecomp : FiniteExponentCharacterDecomposition p) (hV : V.Normal) (hB : Bas p ρ T V) (k : ℕ)
    (h1 : ∀ u v : F, u * v * u⁻¹ * v⁻¹ ∈ V) (h2 : ∀ u : F, u ^ p ^ k ∈ V)
    (hc : ∀ q : F, ∀ φ ∈ WeightHomSpan p ρ V 1, cj p hV q φ ∈ WeightHomSpan p ρ V 1) {K : Submodule ℂ_[p] (V → ℂ_[p])}
    (hK : K ≤ WeightHomSpan p ρ V 1) (hd : Module.finrank ℂ_[p] (WeightHomSpan p ρ V 1) ≤ Module.finrank ℂ_[p] K + 3)
    (hs : ∀ q : F, ∀ κ ∈ K, cj p hV q κ ∈ K) : ∃ V0 : Subgroup F, V ≤ V0 ∧ V0.index ≤ p ^ (3 * k) ∧
      ∀ u ∈ V0, ∀ w ∈ WeightHomSpan p ρ V 1, cj p hV u w - w ∈ K := by
  have := (hB.sub 1).1
  let r : F →* Module.End ℂ_[p] (WeightHomSpan p ρ V 1) :=
    { toFun := fun q =>
        { toFun := fun w => ⟨cj p hV q w, hc q w w.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := LinearMap.ext fun w => Subtype.ext (cj_eq_self_of_mem₂ hV V.one_mem ((hB.sub 1).2 _ w.2))
      map_mul' := fun q q' => LinearMap.ext fun w => Subtype.ext (cj_mul_eq_cj_cj₂ (p := p) hV q q' w.1) }
  obtain ⟨V0, a, -, b, d⟩ := hcharDecomp F (WeightHomSpan p ρ V 1) r V k (K.comap (WeightHomSpan p ρ V 1).subtype)
    (fun m hm => LinearMap.ext fun w => Subtype.ext (cj_eq_self_of_mem₂ hV hm ((hB.sub 1).2 _ w.2))) h1 h2
    (fun u w hw => hs u w hw) (by rw [(Submodule.comapSubtypeEquivOfLe hK).finrank_eq]; exact hd)
  exact ⟨V0, a, b, fun u hu w hw => d u hu ⟨w, hw⟩⟩
end
end AbsoluteGrothendieck.InnerNilpotentPart.TransferCorestriction
