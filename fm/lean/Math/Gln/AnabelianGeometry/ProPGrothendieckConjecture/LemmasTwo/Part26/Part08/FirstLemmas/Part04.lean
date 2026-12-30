import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part32
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part31

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.T.L Multiplicative
open ProPGrothendieck.CurveTowers.F (st_lt g2_dp)
open ProPGrothendieck.CurveTowers.C (norm_natCast_prime_eq_inv₂)
open AbsoluteGrothendieck.L0 (Qb)
theorem dp_of : F1 → LastStepIsDerivationSeries := by
  intro f1 p hp Y T v D x ζ O hv hc sx dx iv hi hz τ T₀ cτ t1
  have hζ : IsPrimitiveRoot (ζ 1) p := by simpa only [pow_one] using (hz 1).1
  have c' : Continuous (τ.comp (⊤ : Subgroup _).subtype) := cτ.comp continuous_subtype_val
  by_cases ex : ∃ ξ, CurveTowers.T.L.IsLocalLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) ξ (v ξ)
  swap
  · exact .of_forall fun k ε _ => .of_forall fun N => ⟨1, one_pos, fun ω _ θ h => absurd ⟨ω, by rwa [one_mul] at h⟩ ex⟩
  obtain ⟨ξ, hξ⟩ := ex
  have su : Function.Surjective τ := fun s => PadicInt.denseRange_natCast.induction_on (p := fun s : ℤ_[p] => ofAdd s ∈ Set.range τ) s.toAdd
    ((isCompact_range cτ).isClosed.preimage continuous_ofAdd) fun n => ⟨T₀ ^ n, congrArg ofAdd (character_generator_pow_toAdd t1 n)⟩
  obtain ⟨C, hC⟩ := f1 p Y T v D x ζ O hv hc sx dx iv hi hz τ ξ su hξ
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.1.one_lt
  have vp : v p = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap (Qb p) T.KK), hc, norm_natCast_prime_eq_inv₂]
  have pK : (p : T.KK) ≠ 0 := v.ne_zero_iff.1 (by rw [vp]; positivity)
  have dc := section12_lemma6 T D fun a ha => (sx.2.2.2.2 a ha).1
  refine (((tendsto_pow_atTop_atTop_of_one_lt p1).comp (tendsto_pow_atTop_atTop_of_one_lt hp.1.one_lt)).eventually_gt_atTop C).mono fun k hk ε e0 => ?_
  obtain ⟨s, hs⟩ := (allLocalLayersSmooth_holds p Y T v D x ζ ⟨_, c2_op c' k⟩ hv hc sx dx iv hi hz).2
  obtain ⟨s', hs'⟩ := (allLocalLayersSmooth_holds p Y T v D x ζ ⟨_, c2_op c' (k + 1)⟩ hv hc sx dx iv hi hz).2
  have r1 : v (p ^ (k + 1) * D s / ξ) < 1 := by
    rw [pow_succ', mul_assoc, mul_div_assoc, map_mul, vp, inv_mul_lt_one₀ (by positivity)]
    exact lt_of_pow_lt_pow_left₀ _ (by positivity) ((hC k s hs).trans_lt hk)
  refine (dp_core hv hc hζ (max_lt r1 (by rw [norm_natCast_prime_eq_inv₂]; exact inv_lt_one_of_one_lt₀ p1)) (le_max_right _ _) e0).mono ?_
  rintro N ⟨γ, g0, g1, H⟩
  refine ⟨γ, g0, fun ω hω θ ld hθ a ha => ?_⟩
  obtain ⟨M, ⟨m1, m2⟩, le⟩ := ((ld.2.and hξ.2).and (eventually_ge_atTop (k + 1))).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨w, hw⟩ := (localKummerRootsExist_holds p Y T v D x ζ ⊤ hv hc sx dx iv hi hz (k + 1 + j)).1 _ c'
  have hy := isLocalKummerRoot_pow_prime_pow_of_add hz hw
  have m1 := m1 w hw
  have m2 := m2 w hw
  rw [pow_add, mul_div_assoc, mul_assoc, ← Nat.cast_pow p j, ← g2_dp D hw.1] at m1 m2
  generalize w ^ p ^ j = y at hy m1 m2
  have y0 := hy.1
  obtain ⟨u, hu⟩ : ∃ u, u = D y / y := ⟨_, rfl⟩
  rw [← hu] at m1 m2
  have uT : ∀ d, T.af d u = u := fun d => by
    rw [hu, map_div₀, ← dc, hy.2 ⟨d, trivial⟩, D.map_smul, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 (pow_ne_zero _ ((hz _).1.ne_zero (pow_ne_zero _ hp.1.ne_zero))))]
  have ω0 : 0 < v ω := (mul_pos_iff_of_pos_left g0).1 ((v.nonneg _).trans_lt m1)
  have m3 : v ξ ≤ v (p ^ (k + 1) * u) := by
    by_contra! h
    have := st_lt hv h ((v.map_sub _ _).trans_lt m2)
    rw [add_sub_cancel] at this
    exact this.false
  have ξ0 := (v.nonneg _).trans_lt m2
  have u0 : u ≠ 0 := right_ne_zero_of_mul (v.pos_iff.1 (ξ0.trans_le m3))
  have act : T.af (T₀ ^ p ^ k) y = ζ 1 • y := c2_act hz t1 (by rwa [add_comm])
  have yL := isLocalKummerRoot_mem_fixedField_level hz hy
  have mem : ∀ z, z ∈ fx _ T.af (CyclicTowerLevel₂ τ k) ↔ T.af (T₀ ^ p ^ k) z = z ∧ z ∈ fx _ T.af (CyclicTowerLevel₂ τ (k + 1)) := fun z => by
    rw [← c2_sup t1 k, section12_lemma19 T, section12_lemma19 T]
    refine ⟨fun h => ⟨h _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)), fun c hc => h c (Subgroup.mem_sup_right hc)⟩, fun h c hc => ?_⟩
    exact (sup_le (Subgroup.zpowers_le.2 h.1) h.2 : _ ≤ (MulAction.stabilizer (RingAut T.KK) z).comap T.af) hc
  let σ : Module.End (Qb p) T.KK := ⟨⟨T.af (T₀ ^ p ^ k), map_add _⟩, section12_lemma23 T _⟩
  have σn : ∀ n b, (σ ^ n) b = T.af ((T₀ ^ p ^ k) ^ n) b := fun n b => by
    induction n with
    | zero => simp
    | succ n i => rw [pow_succ', pow_succ', map_mul, Module.End.mul_apply, i]; rfl
  refine H (Subalgebra.toSubmodule (fx _ T.af (CyclicTowerLevel₂ τ (k + 1))).toSubalgebra) (LinearMap.mulRight _ u⁻¹ ∘ₗ D.toLinearMap) θ σ (fun b m => ⟨(section12_lemma19 T _ _).2 fun d o => ?_, by rw [one_mul]; exact (iv _ b).le⟩)
    (fun b m => (σn p b).trans ((section12_lemma19 T _ _).1 m _ (generator_pow_pow_mem_levelSubgroup_succ₃ t1 k))) (fun i _ b m => ?_) (fun b m => ⟨?_, ?_⟩) a ha
  · have := congrArg (T.af (T₀ ^ p ^ k)) ((section12_lemma19 T _ _).1 m _ (conj_mem_levelSubgroup₅ o (T₀ ^ p ^ k)))
    rw [← RingAut.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul] at this
    exact this
  · have yi := pow_ne_zero i y0
    have zi : algebraMap (Qb p) T.KK (ζ 1 ^ i) ≠ 0 := (map_ne_zero _).2 (pow_ne_zero _ (hζ.ne_zero hp.1.ne_zero))
    have b1 : T.af (T₀ ^ p ^ k) b = ζ 1 ^ i • b := Module.End.mem_eigenspace_iff.1 m.2
    have b2 : b / y ^ i ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) := (mem _).2 ⟨by rw [map_div₀, b1, map_pow _ y, act, smul_pow, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ zi], div_mem m.1 (pow_mem yL i)⟩
    obtain ⟨c, rfl⟩ : ∃ c, b = c * y ^ i := ⟨b / y ^ i, (div_mul_cancel₀ _ yi).symm⟩
    rw [mul_div_cancel_right₀ _ yi] at b2
    have e : (LinearMap.mulRight (Qb p) u⁻¹ ∘ₗ D.toLinearMap - (i : Module.End (Qb p) T.KK)) (c * y ^ i) = D c / u * y ^ i := by
      have := (div_eq_iff yi).1 (g2_dp D y0 i)
      rw [← hu] at this
      show D (c * y ^ i) * u⁻¹ - i • (c * y ^ i) = _
      rw [D.leibniz, this, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
      field_simp
      ring
    obtain ⟨c1, c2⟩ := hs.2.2.2.2 c b2
    have c3 := (mem _).1 (div_mem c1 ((section12_lemma19 T _ u).2 fun d _ => uT d))
    have c4 := mul_mem c3.2 (pow_mem yL i)
    rw [e]
    refine ⟨⟨c4, Module.End.mem_eigenspace_iff.2 ?_⟩, ?_⟩
    · show T.af _ _ = _
      rw [map_mul, c3.1, map_pow _ y, act, smul_pow, mul_smul_comm]
    · rw [map_mul, map_mul v c, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (v.nonneg _))) (v.nonneg _)
      rw [← mul_div_mul_left (D c) u (pow_ne_zero (k + 1) pK), map_div₀, map_div₀, div_mul_eq_mul_div, map_mul, map_mul v _ (D s), mul_assoc, mul_comm _ (v c)]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left c2 (v.nonneg _)) ξ0 m3
  · have := div_mem (mul_mem (pow_mem (IntermediateField.natCast_mem _ p) (k + 1)) (hs'.2.2.2.2 b m).1) hω
    rw [hθ]
    exact this
  · show v (θ b - D b * u⁻¹) ≤ γ * v (D b * u⁻¹)
    have := v.pos_iff.1 ω0
    rw [hθ, show p ^ (k + 1) * D b / ω - D b * u⁻¹ = (p ^ (k + 1) * u - ω) / ω * (D b * u⁻¹) by field_simp, map_mul, map_div₀]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ ω0).2 m1.le) (v.nonneg _)
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
