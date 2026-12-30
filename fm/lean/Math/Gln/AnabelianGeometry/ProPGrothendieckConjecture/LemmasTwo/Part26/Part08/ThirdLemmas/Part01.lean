import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField Polynomial ProPGrothendieck.SurfaceActionLimitTower.A ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
theorem pole_removal_holds : RemovingPoles := by
  intro p hp Y O u uL ut
  by_cases D0 : Y.D u = 0
  · exact ⟨1, one_ne_zero, by simp [D0], fun O' _ _ => ⟨0, 0, fun m y _ => ⟨0, zero_mem _, fun V _ _ _ _ => by simp, by simp [D0]⟩⟩⟩
  let _ : Algebra (Qb p)[X] Y.T.KK := (aeval u).toRingHom.toAlgebra
  have hu : ∀ q, algebraMap (Qb p)[X] Y.T.KK q = aeval u q := fun _ => rfl
  have : Algebra.IsAlgebraic (Qb p)[X] Y.T.KK := ⟨fun a => let ⟨_, l, m⟩ := exists_le_mem_fixedField Y.T O a; (exists_finite_span_and_integral_generator_mem hu ut _ (finiteDimensional_adjoin_fixedField Y.T (fixedField_le_of_le Y.T l uL) ut)).1 a m⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Derivation (Qb p) Y.T.KK Y.T.KK, ∀ a, θ a = Y.D a / Y.D u := ⟨(Y.D u)⁻¹ • Y.D, fun a => by simp [div_eq_inv_mul]⟩
  have θ1 : θ u = 1 := by rw [hθ, div_self D0]
  obtain ⟨δ, δ0, d1, z, zL, P, mP, z0, d2, γ, γL, γi, d3⟩ := exists_conductor_dvd_derivative hu ut uL (finiteDimensional_adjoin_fixedField Y.T uL ut) θ1
  have p1 : ∀ {V}, IsPlaceTrivialOnConstants (Qb p) V → u ∈ V → ∀ a ∈ V, aeval u δ * θ a ∈ V := fun h m a n => mul_derivation_mem_place Y.T hu uL ut Y.auxiliaryFullCondition θ d1 h m n
  refine ⟨δ ^ 2, pow_ne_zero _ δ0, fun V h m a n => ?_, fun O' l _ => ?_⟩
  · rw [map_pow, sq, mul_div_assoc, ← hθ, mul_assoc]; exact mul_mem (place_aeval_mem h m δ) (p1 h m a n)
  obtain ⟨A, a0, sk⟩ := exists_separating_generator_values hu ut zL mP z0 γL γi
  obtain ⟨B, b0, sg⟩ := exists_integral_separating_conjugate_places Y.T hu uL ut Y.auxiliaryFullCondition l
  have uL' := fixedField_le_of_le Y.T l uL
  refine ⟨A * B / ‖δ.leadingCoeff‖, δ.natDegree + 1, fun m y ym => ?_⟩
  have e : (p : Y.T.KK) ^ m * Y.D y / y / Y.D u = p ^ m * (θ y / y) := by rw [hθ]; ring
  have gL : (p : Y.T.KK) ^ m * (θ y / y) ∈ fx (Qb p) Y.T.af O' := by
    have k : ∀ a ∈ fx (Qb p) Y.T.af O', Y.D a ∈ fx (Qb p) Y.T.af O' := fun a r => (tower_mem_fixedField_iff _ _ _).2 fun d n => by rw [← derivation_action_comm₂, (tower_mem_fixedField_iff _ _ _).1 r d n]
    obtain rfl | y0 := eq_or_ne y 0
    · simp
    convert div_mem (div_mem (k _ ym) ym) (k _ uL') using 1
    rw [← e, Derivation.leibniz_pow, ← pow_sub_one_mul (pow_ne_zero m hp.out.ne_zero) y]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_pow]; field_simp
  obtain ⟨β, β0, βi⟩ := (this.1 (p ^ m * (θ y / y))).exists_integral_multiple
  obtain ⟨T, f, hT⟩ := finite_places_inter_over_roots hu ut uL' (finiteDimensional_adjoin_fixedField Y.T uL' ut) β0
  obtain ⟨φ, φL, φ1, φ2⟩ := exists_approx_removing_simple_poles uL' ut (δ := δ) (ε := 1 / p ^ m) (mul_nonneg a0 b0) (by positivity) (fun V c h E n a => valuation_le_valuation_sub_of_eval_ne_zero θ1 (p1 h (mem_place_of_valuation_sub_lt_one₃ h E)) h E n) (fun V₀ c h o E n => by
    obtain ⟨a, a1, a2, a3, a4, a5⟩ := sk V₀ c h o E
    obtain ⟨b, b1, b2, b3, b4, b5⟩ := sg V₀ c h E
    refine ⟨a * b, mul_mem (fixedField_le_of_le Y.T l a1) b1, fun V h' m => mem_valuationSubring_of_isIntegral₁₄ hu h' m (a2.mul b2), fun w j k => by rw [map_mul]; exact mul_le_mul (a3 w j k) (b5 o w j k) (w.nonneg _) a0, ?_, fun V h' E' => ?_⟩
    · convert V₀.valuation.map_add_lt (valuation_mul_lt_one_of_mem₄ (mem_valuationSubring_of_isIntegral₁₄ hu h (mem_place_of_valuation_sub_lt_one₃ h E) a2) b3) a4 using 2
      rw [d3, map_one]; ring
    rcases a5 V h' E' with s | ⟨e, s, s'⟩
    · exact .inl (mul_comm a b ▸ valuation_mul_lt_one_of_mem₄ (mem_valuationSubring_of_isIntegral₁₄ hu h' (mem_place_of_valuation_sub_lt_one₃ h' E') b2) s)
    obtain ⟨d, dO, x⟩ := exists_conj_place_of_eq_on_fx Y.T (O := O) h' h fun a r => ⟨mem_of_hasValueAt_generators hu ut h h' E E' uL n d2 (by simpa using ⟨e, s', s⟩) r, mem_of_hasValueAt_generators hu ut h' h E' E uL n d2 (by simpa using ⟨e, s, s'⟩) r⟩
    by_cases r : d ∈ O'
    · exact .inr (Set.ext fun a => and_congr_left fun j => (x a).trans (by rw [(tower_mem_fixedField_iff _ _ _).1 j d r]; rfl))
    · exact .inl (valuation_mul_lt_one_of_mem₄ (mem_valuationSubring_of_isIntegral₁₄ hu h' (mem_place_of_valuation_sub_lt_one₃ h' E') a2) ((valuation_map_lt_one_iff_of_mem_iff₂ (e := (Y.T.af d : Y.T.KK →+* Y.T.KK)) (fun z => (x z).symm) b).1 (b4 d dO r)))) f _ gL fun V c h o E => by
      have uV := mem_place_of_valuation_sub_lt_one₃ h E
      by_cases n : β.eval c = 0
      swap
      · have b1 := valuation_eq_one_of_hasValueAt h (hasValueAt_aeval h E β) n
        have := div_mem_of_valuation_eq_one (mem_valuationSubring_of_isIntegral₁₄ hu h uV βi) b1
        rw [Algebra.smul_def, hu, mul_div_cancel_left₀ _ fun q => by simp [q] at b1] at this
        exact .inl (mul_mem (pow_mem (place_aeval_mem h uV δ) 2) this)
      obtain ⟨N, x⟩ := exists_int_residue_logDeriv₂ hu ut θ1 (p1 h uV) h E y
      by_cases n' : δ.eval c = 0
      · left
        convert mul_mem (pow_mem (natCast_mem V p) m) (add_mem x (mul_mem (mul_mem (intCast_mem V N) (place_aeval_mem h uV δ)) (div_mem_of_valuation_le₃ (valuation_aeval_le_valuation_sub_of_root h E n')))) using 1
        ring
      refine .inr ⟨hT V c h E n, n', p ^ m * N, ?_, ?_⟩
      · rw [norm_mul, norm_pow, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p, inv_pow, one_div]
        exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_intCast_le_one _ N)
      · convert mul_mem (pow_mem (natCast_mem V p) m) x using 1
        simp only [map_mul, map_pow, map_natCast, map_intCast]; ring
  refine ⟨φ, φL, by rwa [map_pow], fun w r I => ?_⟩
  rw [e, div_right_comm, le_div_iff₀ (norm_pos_iff.2 (leadingCoeff_ne_zero.2 δ0))]
  exact (le_of_eq (by ring)).trans ((φ2 w r I).trans_eq (by ring))
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
