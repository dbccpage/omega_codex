import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.TorsionCocycles.FixedValues
namespace AbsoluteGrothendieck.DeterminantFactorization.TorsionCocycles
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem to_ell (hp : p ≠ 2) (hS : SenWeightRules p) {G : Subgroup (padicInertiaSubgroup p)} (hG : IsOpen (G : Set (padicInertiaSubgroup p)))
    {a : padicInertiaSubgroup p → ℂ_[p]} (hc : ContinuousOn a G) (hm : ∀ σ ∈ G, ∀ τ ∈ G, a (σ * τ) = a σ * a τ)
    (hd : ∀ σ ∈ G, ‖a σ ^ (p - 1) - 1‖ < 1) {w : ℂ_[p]} (hw : HasSenWeight p (fun σ => padicLogSeries p (a σ)) w) :
    ContinuousOn (fun σ => padicLogSeries p (a σ ^ (p - 1))) G ∧
    (∀ σ ∈ G, ∀ τ ∈ G, padicLogSeries p (a (σ * τ) ^ (p - 1)) = padicLogSeries p (a σ ^ (p - 1)) + padicLogSeries p (a τ ^ (p - 1))) ∧
    HasSenWeight p (fun σ => padicLogSeries p (a σ ^ (p - 1))) (((p - 1 : ℕ) : ℂ_[p]) * w) := by
  have h2 := (Fact.out : p.Prime).two_le
  refine ⟨to_log_cont.comp (hc.pow _) hd, fun σ hσ τ hτ => ?_, ?_⟩
  · rw [hm σ hσ τ hτ, mul_pow, LogMul_thm (p := p) _ _ (hd σ hσ) (hd τ hτ)]
  · have h1 : a 1 = 1 := by
      have e := hm 1 G.one_mem 1 G.one_mem
      rw [mul_one] at e
      exact (mul_right_eq_self₀.1 e.symm).resolve_right fun h =>
        ne_zero_of_norm_sub_one_lt_one (hd 1 G.one_mem) (by rw [h, zero_pow (by omega)])
    let K : Subgroup (padicInertiaSubgroup p) :=
      { carrier := (G : Set (padicInertiaSubgroup p)) ∩ a ⁻¹' {u | ‖u - 1‖ < 1}
        mul_mem' := fun {σ τ} hσ hτ => ⟨G.mul_mem hσ.1 hτ.1, by
          show ‖a (σ * τ) - 1‖ < 1
          rw [hm σ hσ.1 τ hτ.1]
          exact norm_mul_sub_one_lt_one₂ hσ.2 hτ.2⟩
        one_mem' := ⟨G.one_mem, by simp [h1]⟩
        inv_mem' := fun {σ} hσ => ⟨G.inv_mem hσ.1, by
          show ‖a σ⁻¹ - 1‖ < 1
          have e := hm σ⁻¹ (G.inv_mem hσ.1) σ hσ.1
          rw [inv_mul_cancel, h1] at e
          rw [eq_inv_of_mul_eq_one_left e.symm]
          exact norm_inv_sub_one_lt_one hσ.2⟩ }
    have hK : IsOpen (K : Set (padicInertiaSubgroup p)) :=
      hc.isOpen_inter_preimage hG (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
    refine (hS hp).2.2.1 _ _ _ K hK (fun σ hσ => ?_) ((hS hp).2.2.2.2.2.1 _ _ ((p - 1 : ℕ) : ℂ_[p]) ⊤ isOpen_univ
      (fun σ _ => map_natCast (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) _) hw)
    have := (padicLogSeries_zpow hσ.2 ((p - 1 : ℕ) : ℤ)).2
    rw [_root_.zpow_natCast, Int.cast_natCast] at this
    exact this.symm

theorem to_nu (hp : p ≠ 2) (hE : GroupRingEvaluationRules p) (hL : IntegralLogarithmRules p) {n : ℕ} (hn : 0 < n) (g : ℂ_[p] → padicIntMvPowerSeries p 1) (k : ℂ_[p] → ℤ)
    (hg : ∀ ζ ∈ primitiveRoots (p ^ n) ℂ_[p], IsUnit (g ζ)) : ∃ ν' : padicIntMvPowerSeries p 1, 2 ≤ ν'.order ∧
      ∀ η : ℂ_[p], IsPrimitiveRoot η (p ^ n) → ∑ i ∈ Finset.range n, ((p : ℂ_[p]) ^ i)⁻¹ * ev p ![η ^ p ^ i] ν' =
        ∑ ζ ∈ primitiveRoots (p ^ n) ℂ_[p], (k ζ : ℂ_[p]) * padicLogSeries p (ev p ![η] (g ζ) ^ (p - 1)) := by
  choose! U hU using hg
  obtain ⟨u, hu1, hu⟩ := to_U hE hn (∏ ζ ∈ primitiveRoots (p ^ n) ℂ_[p], U ζ ^ k ζ).isUnit
  obtain ⟨ν', hν, ho⟩ := (hL hp 1).1 u hu1
  refine ⟨ν', ho, fun η hη => ?_⟩
  have h1 : ∀ i, ev p ![η ^ p ^ i] ν' = padicLogSeries p (ev p ![η ^ p ^ i] u) -
      padicLogSeries p (ev p ![η ^ p ^ (i + 1)] u) / p := fun i => by
    rw [(hL hp 1).2.2.2.2.2.2.2.1 u ν' _ hu1 hν ⟨n, to_lvl (pow_prime_pow_pow_eq_one hη.pow_eq_one i)⟩, vec_pow_prime_pow_succ]
  simp only [h1]
  rw [sum_inv_pow_mul_sub_div_telescope (fun i => padicLogSeries p (ev p ![η ^ p ^ i] u)), pow_zero, pow_one, hη.pow_eq_one, to_one, (hE 1).1, hu1,
    padicIntToComplexPadic, map_one, padicLogSeries_one, mul_zero, sub_zero, hu η hη,
    ← (to_log_prod _ _ k fun ζ hζ => to_disc hE hη.pow_eq_one (hU ζ hζ ▸ (U ζ).isUnit)).2]
  congr 1
  obtain ⟨E, h2, -, -⟩ := ((hE 1).2.2 _ _ (to_lvl hη.pow_eq_one)).1
  have e : ∀ V : (padicIntMvPowerSeries p 1)ˣ, ev p ![η] (V : padicIntMvPowerSeries p 1) = ((Units.map E.toMonoidHom V : ℂ_[p]ˣ) : ℂ_[p]) :=
    fun V => (h2 _).symm
  rw [e, map_prod, Units.coe_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ζ hζ => ?_
  rw [map_zpow, Units.val_zpow_eq_zpow_val, ← e, hU ζ hζ, ← _root_.zpow_natCast, ← _root_.zpow_natCast,
    ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]

theorem to_F (hp : p ≠ 2) (hE : GroupRingEvaluationRules p) (hS : SenWeightRules p) {H : Subgroup (padicInertiaSubgroup p)} {ν : padicInertiaSubgroup p → padicIntMvPowerSeries p 1}
    {γ : (Fin 1 → ℂ_[p]) → ℂ_[p]} (hν : IsAugmentationAddCocycle p H (tw p 1) ν) (hW : HasCocycleWeights p ν γ) {n : ℕ} {η : ℂ_[p]}
    (hη : η ^ p ^ n = 1) :
    ContinuousOn (fun σ => ∑ i ∈ Finset.range n, ((p : ℂ_[p]) ^ i)⁻¹ * ev p ![η ^ p ^ i] (ν σ)) H ∧
    (∀ σ ∈ H, (p : ℤ_[p]) ^ n ∣ inertiaCyclotomicCharVal p σ - 1 → ∀ τ ∈ H,
      ∑ i ∈ Finset.range n, ((p : ℂ_[p]) ^ i)⁻¹ * ev p ![η ^ p ^ i] (ν (σ * τ)) =
        ∑ i ∈ Finset.range n, ((p : ℂ_[p]) ^ i)⁻¹ * ev p ![η ^ p ^ i] (ν σ) +
          ∑ i ∈ Finset.range n, ((p : ℂ_[p]) ^ i)⁻¹ * ev p ![η ^ p ^ i] (ν τ)) ∧
    HasSenWeight p (fun σ => ∑ i ∈ Finset.range n, ((p : ℂ_[p]) ^ i)⁻¹ * ev p ![η ^ p ^ i] (ν σ)) (γ ![η]) := by
  refine ⟨continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
    (((hE 1).2.2 n _ (to_lvl (pow_prime_pow_pow_eq_one hη i))).2.2.2.2.2 _ _ ν hν.1), fun σ hσ hd τ hτ => ?_, ?_⟩
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hν.2.2 σ hσ τ hτ, TelescopingFactorization.ev_add_of_tor hE ⟨n, to_lvl (pow_prime_pow_pow_eq_one hη i)⟩, (to_fix hE (pow_prime_pow_pow_eq_one hη i) hd).2, mul_add]
  · have := (hS hp).2.2.2.2.1 ℕ (Finset.range n) _ _ fun i _ => (hS hp).2.2.2.2.2.1 _ _ ((p : ℂ_[p]) ^ i)⁻¹ ⊤
      isOpen_univ (fun σ _ => by
        show galoisExtendCompletion (σ : padicAbsGaloisGroup p) _ = _
        rw [map_inv₀, map_pow, map_natCast]) (hW.2 _ ⟨n, to_lvl (pow_prime_pow_pow_eq_one hη i)⟩)
    simp only [vec_pow_prime_pow_succ] at this
    rwa [sum_inv_pow_mul_sub_div_telescope (fun i => γ ![η ^ p ^ i]), pow_zero, pow_one, hη, to_one, hW.1, mul_zero, sub_zero] at this
end
end AbsoluteGrothendieck.DeterminantFactorization.TorsionCocycles
