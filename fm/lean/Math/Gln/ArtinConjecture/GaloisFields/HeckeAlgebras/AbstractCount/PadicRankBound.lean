import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
set_option autoImplicit false
open scoped Classical Topology
open Filter AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.B3abs
variable {p : ℕ} [Fact p.Prime]

theorem one_le_max {x : Ql p} (h : ‖x - 1‖ ≤ 1) : ‖x‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (x - 1) 1
  rw [sub_add_cancel, norm_one] at this
  exact this.trans (max_le h le_rfl)

theorem npow_sub {x : Ql p} (hx : ‖x‖ ≤ 1) : ∀ i : ℕ, ‖x ^ i - 1‖ ≤ ‖x - 1‖ := by
  intro i; induction i with
  | zero => simp
  | succ i ih =>
    have e : x ^ (i + 1) - 1 = x ^ i * (x - 1) + (x ^ i - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)

theorem ppow_sub {x : Ql p} {r : ℝ} (h1 : ‖x - 1‖ ≤ r) (hr : r < 1) (hp : ‖(p : Ql p)‖ ≤ r) :
    ‖x ^ p - 1‖ ≤ r * ‖x - 1‖ := by
  have hx : ‖x‖ ≤ 1 := one_le_max (h1.trans hr.le)
  rw [← geom_sum_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have : (∑ i ∈ Finset.range p, x ^ i) = (∑ i ∈ Finset.range p, (x ^ i - 1)) + (p : Ql p) := by
    simp [Finset.sum_sub_distrib]
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hp)
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans h1)
    fun i _ => (npow_sub hx i).trans h1

theorem tend_one {x : Ql p} (h : ‖x - 1‖ < 1) : Tendsto (fun n : ℕ => x ^ p ^ n) atTop (𝓝 1) := by
  set r := max ‖x - 1‖ ‖(p : Ql p)‖ with hr_def
  have hr : r < 1 := max_lt h norm_l
  have h0 : 0 ≤ r := (norm_nonneg _).trans (le_max_left _ _)
  have key : ∀ n : ℕ, ‖x ^ p ^ n - 1‖ ≤ r ^ (n + 1) := by
    intro n; induction n with
    | zero => simp [hr_def]
    | succ n ih =>
      have h2 : r ^ (n + 1) ≤ r := pow_le_of_le_one h0 hr.le (Nat.succ_ne_zero n)
      rw [pow_succ p n, pow_mul]
      refine (ppow_sub (ih.trans h2) hr (le_max_right _ _)).trans ?_
      rw [pow_succ r (n + 1), mul_comm (r ^ (n + 1)) r]
      exact mul_le_mul_of_nonneg_left ih h0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) key
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 hr).comp (tendsto_add_atTop_nat 1))

theorem tend_zero {x : Ql p} (h : ‖x‖ < 1) : Tendsto (fun n : ℕ => x ^ p ^ n) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).comp
    (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt)

theorem unit_pow {u : Ql p} (hu : ‖u‖ = 1) : ∃ N : ℕ, 0 < N ∧ ‖1 - u ^ N‖ < 1 := by
  let K : Cf p := IntermediateField.adjoin ℚ_[p] {u}
  have : FiniteDimensional ℚ_[p] K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral u)
  have hm : ∀ n : ℕ, u ^ n ∈ (OE K : Set (Ql p)) := fun n => mem_coefficientRing_iff.2
    ⟨pow_mem (IntermediateField.mem_adjoin_simple_self _ u) n, by simp [norm_pow, hu]⟩
  obtain ⟨L, -, φ, hφ, h⟩ := (isCompact_coefficientRing this).tendsto_subseq hm
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 h.cauchySeq 1 one_pos
  have hlt := hφ (Nat.lt_succ_self M)
  refine ⟨φ (M + 1) - φ M, Nat.sub_pos_of_lt hlt, ?_⟩
  have e : u ^ φ M * (1 - u ^ (φ (M + 1) - φ M)) = u ^ φ M - u ^ φ (M + 1) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le]
  have h3 := hM M le_rfl (M + 1) (Nat.le_succ M)
  simp only [Function.comp, dist_eq_norm, ← e, norm_mul, norm_pow, hu, one_pow, one_mul] at h3
  exact h3

theorem isClosed_OE (E : Cf p) (fd : FiniteDimensional ℚ_[p] E) : IsClosed (OE E : Set (Ql p)) :=
  (isCompact_coefficientRing fd).isClosed

theorem scale (z : Ql p) : ∃ N : ℕ, ∀ m, N ≤ m → ‖(p : Ql p) ^ m * z‖ ≤ 1 := by
  have h : Tendsto (fun m : ℕ => (p : Ql p) ^ m * z) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_l (l := p))).mul_const z
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h 1 one_pos
  exact ⟨N, fun m hm => by simpa [dist_eq_norm] using (hN m hm).le⟩

theorem isPrincipalIdealRing_OE (E : Cf p) (fd : FiniteDimensional ℚ_[p] E) : IsPrincipalIdealRing (OE E) := by
  have : IsNoetherianRing (OE E) := noethO fd
  have : ValuationRing (OE E) := ValuationRing.iff_dvd_total.2 ⟨fun a b => by
    by_cases ha : (a : Ql p) = 0
    · right; rw [show a = 0 from Subtype.ext ha]; exact dvd_zero b
    by_cases hb : (b : Ql p) = 0
    · left; rw [show b = 0 from Subtype.ext hb]; exact dvd_zero a
    rcases le_total ‖(b : Ql p)‖ ‖(a : Ql p)‖ with h | h
    · exact Or.inl (dvd_of_norm ha h)
    · exact Or.inr (dvd_of_norm hb h)⟩
  exact ((IsBezout.TFAE (R := OE E)).out 1 2).1 ‹_›

theorem indep {E : Cf p} {ι X : Type} [Fintype ι] (v : ι → X → Ql p) (hv : ∀ j x, v j x ∈ OE E)
    (h : LinearIndependent (OE E) v) : LinearIndependent (Ql p) v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j0
  by_contra hj
  obtain ⟨lam, hlam⟩ : ∃ lam : Ql p →ₗ[E] E, lam (c j0) ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hj ((Module.forall_dual_apply_eq_zero_iff E (c j0)).1 h')
  choose N hN using fun j => scale ((lam (c j) : E) : Ql p)
  let m := ∑ j, N j
  have hp : (p : Ql p) ∈ E := natCast_mem E p
  let a : ι → OE E := fun j => ⟨(p : Ql p) ^ m * (lam (c j) : E), mem_coefficientRing_iff.2
    ⟨mul_mem (pow_mem hp _) (lam (c j)).2, hN j m (Finset.single_le_sum (fun i _ => Nat.zero_le (N i))
      (Finset.mem_univ j))⟩⟩
  have ha : ∑ j, a j • v j = 0 := by
    funext x
    have h1 := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1
    have h2 : ∑ j, ((lam (c j) : E) : Ql p) * v j x = 0 := by
      have h3 : ∀ j, c j * v j x = (⟨v j x, (mem_coefficientRing_iff.1 (hv j x)).1⟩ : E) • c j := fun j => mul_comm _ _
      simp only [h3] at h1
      have h4 := congrArg (fun z => ((lam z : E) : Ql p)) h1
      simp only [map_sum, map_smul, map_zero, ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum,
        smul_eq_mul, MulMemClass.coe_mul] at h4
      rw [← h4]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Subring.smul_def, smul_eq_mul, a,
      mul_assoc, ← Finset.mul_sum, h2, mul_zero]
  have := congrArg Subtype.val (Fintype.linearIndependent_iff.1 h a ha j0)
  simp only [a, ZeroMemClass.coe_zero, mul_eq_zero] at this
  rcases this with h5 | h5
  · exact pow_ne_zero _ (l_ne (l := p)) h5
  · exact hlam (Subtype.ext h5)

end ArtinGaloisProofs.B3abs
