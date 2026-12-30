import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.Density
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter NormedSpace Polynomial
open scoped Topology
variable {p : ℕ} [hp : Fact p.Prime] (T : Subgroup (padicInertiaSubgroup p))
variable {T}

theorem exists_norm_pow_eq_zpow_of_mem_cyclotomicLayer_atEveryPrime (hT : IsTameOpenInertiaSubgroupAtEveryPrime T) {m : ℕ} {x : ℂ_[p]} (h : x ∈ cyclotomicLayer₂ T (m + 1)) (h0 : x ≠ 0) :
    ∃ (r e : ℕ) (n : ℤ), 0 < r ∧ r ≤ p ^ m ∧ ¬ p ∣ e ∧ ‖x‖ ^ (r * e) = (p : ℝ) ^ n := by
  obtain ⟨μ, hμ⟩ := exists_isPrimitiveRoot_prime_pow₄ (p := p) (m + 1)
  obtain ⟨f, c⟩ := orbit_rootOfUnity_sub_one_ncard_le (T := T) hμ.pow_eq_one
  have d := Subgroup.index_dvd_of_le (show MulAction.stabilizer (cyclotomicCongruenceSubgroup T 1) (μ - 1) ≤ MulAction.stabilizer _ x from
    fun s hs => mem_cyclotomicLayer_iff.1 h _ (l1c_restoreUnknown hμ hs))
  rw [MulAction.index_stabilizer _ (μ - 1)] at d
  have c0 := (Set.ncard_pos f).2 (MulAction.nonempty_orbit _)
  have r0 := Nat.pos_of_dvd_of_pos d c0
  obtain ⟨y, hy, hn⟩ := exists_fixed_norm_eq_pow_index (G := cyclotomicCongruenceSubgroup T 1) (fun s => norm_galoisExtendCompletion_apply s.1) x r0.ne'
  have d' := Subgroup.index_dvd_of_le (show T ≤ MulAction.stabilizer _ y from
    fun s hs => hy ⟨⟨s, hs⟩, mem_cyclotomicCongruenceSubgroup_iff.2 (by simpa using hT.2.2.2 _)⟩)
  have e : ¬ p ∣ (MulAction.stabilizer (padicInertiaSubgroup p) y).index := fun h' => hT.2.2.1 (h'.trans d')
  obtain ⟨z, hz, hn'⟩ := exists_fixed_norm_eq_pow_index (G := padicInertiaSubgroup p) (fun s => norm_padicAbsGalois_smul s.1) y (fun h' => e (h' ▸ dvd_zero _))
  rw [hn, ← pow_mul] at hn'
  obtain ⟨n, hn⟩ := exists_norm_eq_zpow_of_inertia_fixed z (by rw [← norm_ne_zero_iff, hn']; exact pow_ne_zero _ (norm_ne_zero_iff.2 h0)) hz
  exact ⟨_, _, n, r0, (Nat.le_of_dvd c0 d).trans c, e, hn'.symm.trans hn⟩

theorem norm_ne_norm_primitiveRoot_sub_one_pow_atEveryPrime (hT : IsTameOpenInertiaSubgroupAtEveryPrime T) {m d i : ℕ} {μ x : ℂ_[p]} (hμ : IsPrimitiveRoot μ (p ^ (d + m + 1))) (h : x ∈ cyclotomicLayer₂ T (m + 1)) (i0 : 0 < i) (hi : i < p ^ d) :
    ‖x‖ ≠ ‖μ - 1‖ ^ i := fun e => by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have p0 : (0 : ℝ) < p := by positivity
  rw [norm_primitiveRoot_sub_one₂ hμ] at e
  obtain ⟨r, f, n, r0, r1, hf, hn⟩ := exists_norm_pow_eq_zpow_of_mem_cyclotomicLayer_atEveryPrime hT h (by rw [← norm_ne_zero_iff, e]; positivity)
  rw [e, ← pow_mul, ← Real.rpow_mul_natCast p0.le, ← Real.rpow_intCast, Real.rpow_right_inj p0 p1.ne'] at hn
  have : ((i * r * f : ℕ) : ℝ) = (p : ℝ) ^ (d + m) * ((p - 1) * -n) := by
    have := (sub_pos.2 p1).ne'
    rw [← hn]; push_cast; field_simp
  have : ((p ^ (d + m) : ℕ) : ℤ) ∣ (i * r * f : ℕ) := ⟨(p - 1) * -n, by exact_mod_cast this⟩
  have := Nat.le_of_dvd (by positivity) ((Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hf)).dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.1 this))
  rw [pow_add] at this
  exact absurd (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hi r1 i0.le (r0.trans_le r1)) (not_lt.2 this)

theorem exists_orthogonal_expansion_primitiveRoot_atEveryPrime (hT : IsTameOpenInertiaSubgroupAtEveryPrime T) {m d : ℕ} {μ x : ℂ_[p]} (hμ : IsPrimitiveRoot μ (p ^ (d + m + 1))) (h : x ∈ cyclotomicLayer₂ T (d + m + 1)) :
    ∃ (S : Finset ℕ) (a : ℕ → ℂ_[p]), x = ∑ i ∈ S, a i * (μ - 1) ^ i ∧ ∀ i ∈ S, a i ∈ cyclotomicLayer₂ T (m + 1) ∧ i < p ^ d ∧ ‖a i * (μ - 1) ^ i‖ ≤ ‖x‖ := by
  obtain ⟨f, c⟩ := orbit_rootOfUnity_sub_one_ncard_le (T := T) (m := m + 1) hμ.pow_eq_one
  obtain ⟨P, h1, rfl, h3⟩ := exists_invariant_polynomial_eval_eq (μ - 1) x f fun s hs => mem_cyclotomicLayer_iff.1 h _ (l1c_restoreUnknown hμ hs)
  have lt : ∀ i ∈ P.support, i < p ^ d := fun i hi => by
    have := (le_degree_of_mem_supp i hi).trans_lt h1
    exact lt_of_lt_of_le (by exact_mod_cast this) c
  have π0 : 0 < ‖μ - 1‖ := by rw [norm_primitiveRoot_sub_one₂ hμ]; exact Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _
  have ne : ∀ i ∈ P.support, ∀ j ∈ P.support, i < j → ‖P.coeff i * (μ - 1) ^ i‖ ≠ ‖P.coeff j * (μ - 1) ^ j‖ := fun i hi j hj hij e => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij.le
    have := lt _ hj
    refine norm_ne_norm_primitiveRoot_sub_one_pow_atEveryPrime hT hμ (div_mem (fun s => h3 s i) (fun s => h3 s (i + k))) (by omega) (show k < _ by omega) ?_
    have := norm_pos_iff.2 (mem_support_iff.1 hj)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_add] at e
    rw [norm_div]
    field_simp at e ⊢
    exact e
  refine ⟨P.support, P.coeff, eval_eq_sum, fun i hi => ⟨fun s => h3 s i, lt i hi, ?_⟩⟩
  rw [eval_eq_sum, Polynomial.sum, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i, hi⟩ fun i hi j hj hij =>
    (lt_or_gt_of_ne hij).elim (ne i hi j hj) fun h => (ne j hj i hi h).symm]
  exact Finset.le_sup' (fun i => ‖P.coeff i * (μ - 1) ^ i‖) hi

theorem exists_mem_cyclotomicLayer_norm_sub_lt_atEveryPrime (hT : IsTameOpenInertiaSubgroupAtEveryPrime T) {f : ℂ_[p]} (hf : f ∈ Lw T) {ε : ℝ} (hε : 0 < ε) : ∃ l, ∃ y ∈ cyclotomicLayer₂ T l, ‖f - y‖ < ε := by
  obtain ⟨y, hy, hn⟩ := ProPGrothendieck.SenTheoryCharts.exists_algebraic_approx_fixed_by_stabilizer f ε hε
  have : CompactSpace T := isCompact_iff_compactSpace.1 (T.isClosed_of_isOpen hT.2.1).isCompact
  have hc : IsClosed {s : T | s.1.1 y = y}ᶜ :=
    ((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) y).preimage (continuous_subtype_val.comp continuous_subtype_val)).isClosed_compl
  have hi := (hc.isCompact.image ((inertiaCyclotomicChar_cont (p := p)).comp continuous_subtype_val)).isClosed.isOpen_compl
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 hi 1 (by
    rintro ⟨s, hs, e⟩
    exact hs (hy _ (hf s (Units.ext e))))
  obtain ⟨l, hl⟩ := PadicInt.exists_pow_neg_lt p r0
  refine ⟨l, y, mem_cyclotomicLayer_iff.2 fun s hs => ?_, hn⟩
  by_contra h
  refine hr (a := (cH s : ℤ_[p])) ?_ ⟨s, fun e => h ((padicAbsGalois_smul_coe s.1.1 y).trans (congrArg _ e)), rfl⟩
  rw [mem_ball_iff_norm]
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (Ideal.mem_span_singleton.2 (mem_cyclotomicCongruenceSubgroup_iff.1 hs))).trans_lt hl

end ProPGrothendieck.SurfaceGroupOuterActions.C
