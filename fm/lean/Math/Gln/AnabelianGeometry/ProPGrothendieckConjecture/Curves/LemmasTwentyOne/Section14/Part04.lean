import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section14.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter
variable {p : ℕ} [hp : Fact p.Prime]

theorem padicAlgCl_norm_prime_eq_inv : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
theorem one_lt_prime_cast_real₂ : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
theorem padicAlgCl_norm_prime_lt_one : ‖(p : PadicAlgCl p)‖ < 1 := by rw [padicAlgCl_norm_prime_eq_inv]; exact inv_lt_one_of_one_lt₀ one_lt_prime_cast_real₂
theorem exists_norm_pow_index_eq_zpow (U : Subgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (hU : U.index ≠ 0) {x : PadicAlgCl p} (hx : ∀ σ ∈ U, σ x = x) (x0 : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ ^ U.index = (p : ℝ) ^ k := by
  have := Subgroup.fintypeOfIndexNeZero hU
  have h1 : ∀ σ, (QuotientGroup.mk σ : _ ⧸ U).out x = σ x := fun σ => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul U σ
    rw [e, AlgEquiv.mul_apply, hx _ h.2]
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) (∏ q : _ ⧸ U, q.out x)).2 fun g => by
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm g) fun q : _ ⧸ U => q.out x]
    refine Finset.prod_congr rfl fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | H σ => rw [h1]; exact (h1 (g * σ)).symm
  have h2 : ‖c‖ = ‖x‖ ^ U.index := by
    rw [← norm_algebraMap' (PadicAlgCl p) c, hc, norm_prod, Finset.prod_congr rfl (g := fun _ => ‖x‖) fun q _ => (spectralNorm_eq_of_equiv q.out x).symm]
    simp [Subgroup.index]
  exact ⟨_, h2 ▸ Padic.norm_eq_zpow_neg_valuation (norm_pos_iff.1 (h2 ▸ pow_pos (norm_pos_iff.2 x0) _))⟩
theorem padicAlgCl_norm_sub_lt_one_of_pow_sub (k : ℕ) {u w : PadicAlgCl p} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : ‖u ^ p ^ k - w ^ p ^ k‖ < 1) : ‖u - w‖ < 1 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul] at h
    obtain ⟨e, e0, e1, he⟩ := exists_nonneg_lt_one_pow_eq hp.out.ne_zero ((norm_nonneg _).trans (le_max_left _ _)) (max_lt (padicAlgCl_norm_prime_lt_one (p := p)) h)
    exact ih ((norm_sub_le_of_norm_pow_prime_sub_le hp.out (norm_pow_le_one_of_norm_le_one₂ hu _) (norm_pow_le_one_of_norm_le_one₂ hw _) e0 (he ▸ le_max_left _ _) (he ▸ le_max_right _ _)).trans_lt e1)
theorem exists_norm_pow_prime_pow_sub_self_lt_one {x : PadicAlgCl p} (hx : ‖x‖ ≤ 1) : ∃ d, ‖(x ^ p ^ d) ^ p - x‖ < 1 := by
  let S := (Algebra.adjoin ℚ_[p] {x}).toSubmodule
  have : FiniteDimensional ℚ_[p] S := Module.Finite.iff_fg.2 (Algebra.IsAlgebraic.isAlgebraic x).isIntegral.fg_adjoin_singleton
  have := FiniteDimensional.proper ℚ_[p] S
  obtain ⟨a, -, φ, h1, h2⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : S)) (r := 1))
    (x := fun m => ⟨x ^ p ^ m, pow_mem (Algebra.self_mem_adjoin_singleton _ x) _⟩) fun m => mem_closedBall_zero_iff.2 (norm_pow_le_one_of_norm_le_one₂ hx _)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 h2.cauchySeq 1 one_pos
  have h3 : ‖x ^ p ^ φ (N + 1) - x ^ p ^ φ N‖ < 1 := by
    have := hN (N + 1) N.le_succ
    rw [dist_eq_norm] at this; exact this
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (h1 N.lt_succ_self)
  refine ⟨d, padicAlgCl_norm_sub_lt_one_of_pow_sub (φ N) (norm_pow_le_one_of_norm_le_one₂ (norm_pow_le_one_of_norm_le_one₂ hx _) _) hx ?_⟩
  rw [← pow_mul, ← pow_mul, show p ^ d * (p * p ^ φ N) = p ^ (φ N + d + 1) by ring, ← hd]; exact h3
theorem exists_norm_generator_of_pow_eq_zpow (L : Subfield (PadicAlgCl p)) {d : ℕ} (d0 : d ≠ 0) (h : ∀ x ∈ L, x ≠ 0 → ∃ k : ℤ, ‖x‖ ^ d = (p : ℝ) ^ k) :
    ∃ π ∈ L, π ≠ 0 ∧ ∀ x ∈ L, x ≠ 0 → ∃ i : ℤ, ‖x‖ = ‖π‖ ^ i := by
  have p0 : (p : ℝ) ≠ 0 := (one_pos.trans one_lt_prime_cast_real₂).ne'
  let B : AddSubgroup ℤ :=
    { carrier := {k | ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ ^ d = (p : ℝ) ^ k}
      add_mem' := fun ⟨x, a, b, c⟩ ⟨y, a', b', c'⟩ => ⟨x * y, mul_mem a a', mul_ne_zero b b', by rw [norm_mul, mul_pow, c, c', zpow_add₀ p0]⟩
      zero_mem' := ⟨1, one_mem _, one_ne_zero, by simp⟩
      neg_mem' := fun ⟨x, a, b, c⟩ => ⟨x⁻¹, inv_mem a, inv_ne_zero b, by rw [norm_inv, inv_pow, c, zpow_neg]⟩ }
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic B
  obtain ⟨π, a, b, c⟩ : g ∈ B := hg ▸ AddSubgroup.subset_closure rfl
  refine ⟨π, a, b, fun x h1 h2 => ?_⟩
  obtain ⟨k, hk⟩ := h x h1 h2
  have : k ∈ B := ⟨x, h1, h2, hk⟩
  rw [hg, AddSubgroup.mem_closure_singleton] at this
  obtain ⟨i, rfl⟩ := this
  refine ⟨i, (pow_left_inj₀ (norm_nonneg _) (by positivity) d0).1 ?_⟩
  rw [hk, smul_eq_mul, mul_comm, zpow_mul, ← c, ← zpow_natCast, ← zpow_natCast, zpow_comm]
omit hp in
theorem closureStatement_holds : N.RootsModuloP := by
  intro p hp H l ρ hS ⟨⟨c, c1, hc⟩, hl⟩ r0 r1 hρ a n ha hfix
  let F : ℕ → Subfield (PadicAlgCl p) := fun n => (IntermediateField.fixedField (H n).toSubgroup).toSubfield
  have hm : ∀ n x, x ∈ F n ↔ ∀ σ ∈ H n, σ x = x := fun n x => IntermediateField.mem_fixedField_iff _ x
  have hF : Monotone F := monotone_nat_of_le_succ fun n x hx => (hm _ _).2 fun σ h => (hm _ _).1 hx σ ((hS n).1 h)
  have i0 : ∀ n, (H n).toSubgroup.index ≠ 0 := fun n => by
    have := Subgroup.quotient_finite_of_isOpen _ (H n).isOpen
    exact Subgroup.index_ne_zero_of_finite
  have i1 : ∀ n, (H n).toSubgroup.index ≤ p ^ n * (H 0).toSubgroup.index := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Subgroup.relIndex_mul_index (show (H (n + 1)).toSubgroup ≤ (H n).toSubgroup from (hS n).1), pow_succ', mul_assoc]
      exact Nat.mul_le_mul (hS n).2 ih
  have hv : ∀ n, ∀ x ∈ F n, x ≠ 0 → ∃ k : ℤ, ‖x‖ ^ (H n).toSubgroup.index = (p : ℝ) ^ k := fun n x h x0 => exists_norm_pow_index_eq_zpow _ (i0 n) ((hm _ _).1 h) x0
  obtain ⟨ρ₀, s0, s1, hs⟩ := exists_nonneg_lt_one_pow_eq (i0 0) (norm_nonneg _) (padicAlgCl_norm_prime_lt_one (p := p))
  have hb : ∀ n, ∀ x ∈ F n, ‖x‖ < 1 → ‖x‖ ^ p ^ n ≤ ρ₀ := fun n x h x1 => by
    rcases eq_or_ne x 0 with rfl | x0
    · simpa [hp.out.ne_zero] using s0
    obtain ⟨k, hk⟩ := hv n x h x0
    have k0 : k < 0 := (zpow_lt_one_iff_right₀ one_lt_prime_cast_real₂).1 (hk ▸ pow_lt_one₀ (norm_nonneg _) x1 (i0 n))
    refine le_of_pow_le_pow_left₀ (i0 0) s0 ?_
    rw [hs, padicAlgCl_norm_prime_eq_inv, ← pow_mul, ← zpow_neg_one]
    exact (pow_le_pow_of_le_one (norm_nonneg _) x1.le (i1 n)).trans (hk ▸ zpow_le_zpow_right₀ one_lt_prime_cast_real₂.le (by omega))
  have hG : ∀ n, pfG p (F n) := fun n => by
    refine ⟨?_, fun x h x1 => (exists_norm_pow_prime_pow_sub_self_lt_one x1).elim fun d hd => ⟨_, pow_mem h _, hd⟩, exists_norm_generator_of_pow_eq_zpow _ (i0 n) (hv n)⟩
    obtain ⟨q, q0, q1, hq⟩ := exists_nonneg_lt_one_pow_eq (pow_ne_zero n hp.out.ne_zero) s0 s1
    exact ⟨q, q0, q1, fun x h x1 => le_of_pow_le_pow_left₀ (pow_ne_zero n hp.out.ne_zero) q0 (hq ▸ hb n x h x1)⟩
  have p0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one s0 s1).comp (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)).eventually_lt_const r0).exists
  have hl' := hl.mono fun n h => (hm n _).2 h
  obtain ⟨e, e0, e1, he⟩ := fieldTower_ind hp.out p0 padicAlgCl_norm_prime_lt_one F hF hG (le_iSup F) hb k l ρ c hk r0 r1 c1 hc hl' hρ
  have hI : ∀ x, x ∈ iSup F ↔ ∃ n, x ∈ F n := fun x => Subfield.mem_iSup_of_directed hF.directed_le
  obtain ⟨f, f0, f1, rfl⟩ := exists_nonneg_lt_one_pow_eq hp.out.ne_zero e0 e1
  obtain ⟨m, ⟨m1, m2⟩, m3⟩ := ((eventually_lt_and_lt_one_of_pow_eq hp.out (fun n => norm_nonneg (l n)) r0 r1 f0 f1 hρ).and hl').exists
  obtain ⟨b, b1, -, b2⟩ := approx_root_mod_p_of_approx hp.out p0 e0 (fun a h => ((hI a).1 h).elim fun n h => he n a h) ((hI _).2 ⟨m, m3⟩) m2
    (pow_lt_pow_left₀ m1 f0 hp.out.ne_zero) ((hI a).2 ⟨n, (hm _ _).2 hfix⟩) ha
  obtain ⟨j, hj⟩ := (hI b).1 b1
  exact ⟨b, j, (hm _ _).1 hj, padicAlgCl_norm_prime_eq_inv (p := p) ▸ b2⟩
end ProPGrothendieck.CurveTowers.U
