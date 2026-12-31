import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Assembly.KummerExtension
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenWeights


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}

theorem mws_holds_atEveryPrime : ExistsDistinctHodgeTateWeightsInfiniteOrderAtEveryPrime := by
  intro p hp h2 H
  have := Fact.mk hp
  obtain ⟨X, c0, -⟩ := me_holds₃ p
  obtain ⟨c, V, v, hV⟩ := exists_place_tower_value_eq_one c0
  have al := isAlgebraic_padic_adjoin_transcendental c.tr
  have : IsAlgClosure ℚ_[p]⟮c.τ 0⟯ X.Ω := ⟨inferInstance, al⟩
  have tm := mem_adjoin_simple_self (Qb p) (c.τ 0)
  have tq := mem_adjoin_simple_self ℚ_[p] (c.τ 0)
  have t0 := tower_tau_ne_zero c 0
  obtain ⟨g, g1, g2⟩ := exists_aut_scaling_transcendental_lift (tau_transcendental_Qb c 1) 1 ((X.ep 1).1.ne_zero (prime_pow_ne_zero₂ 1))
  have g0 : g ∈ X.PointwiseFixingSubgroup ℚ_[p]⟮c.τ 0⟯ := by
    rw [Fx_adjoin_eq, mem_Fx_singleton_iff, ← tau_pow_prime_pow_eq_tau_zero c 1, map_pow, g1, mul_pow, ← map_pow, (X.ep 1).1.pow_eq_one, map_one, one_mul]
  obtain ⟨s, hs⟩ := (galEquivFixingSubgroup _).surjective ⟨g, g0⟩
  obtain rfl : s.restrictScalars ℚ_[p] = g := congrArg Subtype.val hs
  have fo := H p ℚ_[p]⟮c.τ 0⟯ X.Ω _ 2 (kummerExtensionRep c).toHomUnits h2 (fg_top_iff.2 (essFiniteType_iff.2 (fg_adjoin_of_finite (Set.finite_singleton _))))
    (by have := trdeg_add_eq ℚ_[p] ℚ_[p]⟮c.τ 0⟯ (A := X.Ω); rwa [closedCurveField_trdeg_eq_one, trdeg_eq_zero (A := X.Ω), add_zero] at this)
    ((finite_comap_placesOver_zero c.tr tm).union (finite_comap_placesOver_zero (t := (c.τ 0)⁻¹) (u := c.τ 0) (fun h => c.tr (by simpa using h.inv)) (by simpa using inv_mem (mem_adjoin_simple_self (Qb p) (c.τ 0)⁻¹))))
    (Continuous.of_coeHom_comp (continuous_kummerExtensionRep c)) ?_ rfl V ⟨v, ?_⟩ ![1, 0] 0 1 ⟨1, ⊤, ?_⟩ (by simp) s g2
  · obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 fo
    have x1 : X.χ (s.restrictScalars ℚ_[p]) = 1 := chi_eq_one_of_mem_Fx_Cs (mem_Fx_Cs_iff.2 g2)
    have k : ∀ n : ℕ, kummerExtensionRep c s ^ n = !![1, n * c.κ (s.restrictScalars ℚ_[p]); 0, 1] := fun n => by
      induction n with
      | zero => simp [Matrix.one_fin_two]
      | succ n ih => rw [pow_succ, ih, kummerExtensionRep_apply, x1]; simp [add_mul, add_comm]
    have e1 : kummerExtensionRep c s ^ n = 1 := by simpa using congrArg Units.val e
    have e2 : c.κ (s.restrictScalars ℚ_[p]) = 0 := by simpa [n0.ne'] using congrFun (congrFun ((k n).symm.trans e1) 0) 1
    rw [apply_tau_eq_rootOfUnity_kappa_mul c (restrictScalars_mem_chartGroup c s), e2, rootOfUnityPadicPow_zero] at g1
    exact (X.ep 1).1.ne_one (by simpa using hp.one_lt) (X.c.injective (mul_right_cancel₀ (tower_tau_ne_zero c 1) g1)).symm
  · intro W w d u hu
    have m : c.τ 0 ∈ W := not_not.1 fun m => d (.inr ⟨W, ⟨w, inv_mem_and_ev_inv_eq_zero_of_notMem w m⟩, rfl⟩)
    have pp : W ∈ X.PP (c.τ 0) {0}ᶜ := ⟨w, m, fun z => d (.inl ⟨W, ⟨w, m, z⟩, rfl⟩)⟩
    have x1 : X.χ (u.restrictScalars ℚ_[p]) = 1 := chi_eq_one_of_mem_Fx_Cs (mem_Fx_Cs_iff.2 fun a => by
      have : W.valuation (u.restrictScalars ℚ_[p] (X.c a) - X.c a) < 1 := hu _ (c_mem_valuationSubring w a)
      rw [← c_res_eq_apply_c, ← map_sub, valuation_c_lt_one_iff w, sub_eq_zero] at this
      rw [← c_res_eq_apply_c, this])
    have x2 := kummerCocycle_eq_zero_of_value_eq c (restrictScalars_mem_chartGroup c u) pp fun j => by
      have k : c.τ j ∈ W := by
        have := (W.valuation_le_one_iff _).2 m
        rwa [← tau_pow_prime_pow_eq_tau_zero c j, map_pow, pow_le_one_iff (prime_pow_ne_zero₂ j), W.valuation_le_one_iff] at this
      exact ev_eq_of_valuation_sub_c_lt_one w (by simpa using W.valuation.map_add_lt (hu _ k) (valuation_sub_placeValue_lt_one w k))
    refine Units.ext ((kummerExtensionRep_apply c u).trans ?_)
    rw [x1, x2]; exact Matrix.one_fin_two.symm
  · have i := (inv_mem_and_ev_inv v (hV 0).1 (by simp [(hV 0).2])).1
    rintro (⟨W, w, e⟩ | ⟨W, w, e⟩)
    · exact (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((ev_eq_zero_iff_valuation_lt_one w.1 w.2.1).1 w.2.2)).elim t0 fun n => n ((SetLike.ext_iff.1 e ⟨_, inv_mem tq⟩).2 i)
    · exact (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((ev_eq_zero_iff_valuation_lt_one w.1 w.2.1).1 w.2.2)).elim (inv_ne_zero t0) fun n => n (by rw [inv_inv]; exact (SetLike.ext_iff.1 e ⟨_, tq⟩).2 (hV 0).1)
  · intro u _ hu σ _ _
    have e : u.restrictScalars ℚ_[p] • V = V := smul_valuationSubring_eq_iff₂.2 hu
    have x2 := kummerCocycle_eq_zero_of_value_eq c (restrictScalars_mem_chartGroup c u) (V := V) ⟨v, (hV 0).1, by simp [(hV 0).2]⟩ fun j => by
      have := ev_smul_apply_eq_res_ev v (u.restrictScalars ℚ_[p]) (hV j).1
      rw [e] at this
      rw [this, (hV j).2, map_one]
    have x1 : cyclotomicCharacter X.Ω p u.toRingEquiv = _ := cyclotomicCharacter_eq_chi (u.restrictScalars ℚ_[p])
    rw [x1, MonoidHom.coe_toHomUnits, kummerExtensionRep_apply, x2, Units.val_one, Matrix.map_one σ (map_zero _) (map_one _), mul_one, one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

end ProPGrothendieck.SenTheoryCharts
