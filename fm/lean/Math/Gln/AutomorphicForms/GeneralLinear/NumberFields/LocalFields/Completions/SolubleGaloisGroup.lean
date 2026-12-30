import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Main

open Filter
open scoped Topology commutatorElement

noncomputable section
namespace GeneralLinearForms.LocalBijection
namespace LocalGaloisGroupSoluble
variable {F G : Type} [NormedField F] [IsUltrametricDist F] [Group G] [MulSemiringAction G F] (iso : ∀ (g : G) (x : F), ‖g • x‖ = ‖x‖)

theorem norm_sub_le' {x y z : F} {c : ℝ} (h : ‖x - y‖ ≤ c) (h' : ‖y - z‖ ≤ c) : ‖x - z‖ ≤ c :=
  sub_add_sub_cancel x y z ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')

def near (S : Set ℝ) (c : NNReal) : Subgroup G where
  carrier := {g | ∀ x : F, ‖x‖ ∈ S → ‖g • x - x‖ ≤ c * ‖x‖}
  one_mem' x _ := by simp only [one_smul, sub_self, norm_zero]; positivity
  mul_mem' {a b} ha hb x hx := norm_sub_le' (y := a • x) (by rw [mul_smul, ← smul_sub, iso]; exact hb x hx) (ha x hx)
  inv_mem' {a} ha x hx := by rw [← iso a, smul_sub, smul_inv_smul, norm_sub_rev]; exact ha x hx

theorem comm_le {H : Subgroup G} {S c} (h : ∀ a ∈ H, ∀ b ∈ H, ∀ x : F, ‖x‖ ∈ S → ‖a • b • x - b • a • x‖ ≤ (c : NNReal) * ‖x‖) : ⁅H, H⁆ ≤ near iso S c :=
  Subgroup.commutator_le.2 fun a ha b hb x hx => by
    simpa [iso, commutatorElement_def, mul_smul] using h a ha b hb (a⁻¹ • b⁻¹ • x) (by simpa [iso] using hx)

theorem wild (c : NNReal) : ⁅near iso Set.univ c, near iso Set.univ c⁆ ≤ near iso Set.univ (c * c) := comm_le iso fun a ha b hb x _ => by
  have k {a b : G} (ha : a ∈ near iso Set.univ c) (hb : b ∈ near iso Set.univ c) : ‖a • b • x - (a • x + b • x - x)‖ ≤ (c * c : NNReal) * ‖x‖ := by
    have := (ha (b • x - x) trivial).trans (mul_le_mul_of_nonneg_left (hb x trivial) c.2)
    rw [smul_sub, sub_sub, ← add_sub_assoc] at this
    simpa [mul_assoc] using this
  exact norm_sub_le' (k ha hb) (by rw [norm_sub_rev, add_comm]; exact k hb ha)

theorem tame (c : NNReal) : ⁅near iso {1} c, near iso {1} c⁆ ≤ near iso Set.univ c := comm_le iso fun a ha b hb x _ => by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  have k {a : G} (ha : a ∈ near iso {1} c) (b : G) : ‖a • b • x - a • x * b • x / x‖ ≤ c * ‖x‖ := by
    have u : ‖b • x / x‖ = 1 := by rw [norm_div, iso, div_self (norm_ne_zero_iff.2 h)]
    have e : a • b • x - a • x * b • x / x = (a • (b • x / x) - b • x / x) * a • x := by
      rw [sub_mul, ← smul_mul', div_mul_cancel₀ _ h]; ring
    rw [e, norm_mul, iso]
    exact mul_le_mul_of_nonneg_right (by simpa only [u, mul_one] using ha _ u) (norm_nonneg _)
  exact norm_sub_le' (k ha b) (by rw [norm_sub_rev, mul_comm (a • x)]; exact k hb a)

variable [ProperSpace F]
theorem discrete : ∃ c : NNReal, c < 1 ∧ ∀ x : F, ‖x‖ < 1 → ‖x‖ ≤ c := by
  obtain ⟨y, hy, h⟩ := (Metric.isCompact_of_isClosed_isBounded (IsUltrametricDist.isClosed_ball (0 : F) 1) Metric.isBounded_ball).exists_isMaxOn
    ⟨0, by simp⟩ continuous_norm.continuousOn
  exact ⟨‖y‖₊, show ‖y‖ < 1 by simpa using hy, fun x hx => h (by simpa using hx)⟩

theorem order {x : F} (h : ‖x‖ = 1) : ∃ n ≠ 0, ‖x ^ n - 1‖ < 1 := by
  obtain ⟨y, -, φ, hφ, l⟩ := (isCompact_closedBall (0 : F) 1).tendsto_subseq (x := fun n => x ^ n) (by simp [h])
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 l.cauchySeq 1 one_pos
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_lt (hφ (Nat.lt_succ_self N))
  refine ⟨k + 1, by simp, ?_⟩
  have := hN (N + 1) (by simp)
  rwa [Function.comp, Function.comp, e, dist_eq_norm, add_assoc, pow_add, ← mul_sub_one, norm_mul, norm_pow, h, one_pow, one_mul] at this

include iso
theorem power (g : G) {x : F} (h : ‖x‖ = 1) : ∃ a : ℕ, ‖g • x - x ^ a‖ < 1 := by
  let O := (NormedField.valuation (K := F)).valuationSubring
  have r (y z : O) : IsLocalRing.residue O y = IsLocalRing.residue O z ↔ ‖y.1 - z.1‖ < 1 := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]; rfl
  obtain ⟨n, n0, hn⟩ := order h
  let y : O := ⟨x, h.le⟩
  let z : O := ⟨g • x, ((iso g x).trans h).le⟩
  have f : IsOfFinOrder (IsLocalRing.residue O y) := isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0.bot_lt, by simpa using (r (y ^ n) 1).2 hn⟩
  have : NeZero (orderOf (IsLocalRing.residue O y)) := ⟨f.orderOf_pos.ne'⟩
  obtain ⟨a, -, e⟩ := (IsPrimitiveRoot.orderOf (IsLocalRing.residue O y)).eq_pow_of_pow_eq_one (ξ := IsLocalRing.residue O z) (by
    have := (r (y ^ _) 1).1 (by rw [map_pow, pow_orderOf_eq_one, map_one])
    rw [← iso g, smul_sub] at this
    rw [← map_pow, ← map_one (IsLocalRing.residue O)]
    exact (r _ _).2 (by simpa [z, y, smul_pow'] using this))
  exact ⟨a, (r z (y ^ a)).1 (by rw [map_pow, e])⟩

theorem solvable [Finite G] [FaithfulSMul G F] : Group.IsSolvable G := by
  obtain ⟨c, c1, hc⟩ := discrete (F := F)
  have h0 : derivedSeries G 1 ≤ near iso {1} c := comm_le iso fun a _ b _ x (h : ‖x‖ = 1) => by
    obtain ⟨i, hi⟩ := power iso a h
    obtain ⟨j, hj⟩ := power iso b h
    have k {a b : G} {i j : ℕ} (hi : ‖a • x - x ^ i‖ < 1) (hj : ‖b • x - x ^ j‖ < 1) : ‖a • b • x - x ^ (i * j)‖ ≤ c :=
      norm_sub_le' (y := (a • x) ^ j) (by rw [← smul_pow', ← smul_sub, iso]; exact hc _ hj)
        (pow_mul x i j ▸ (QuaternionForms.PadicAbsoluteGaloisGroup.norm_pow_sub_le (by simp [iso, h]) (by simp [h]) j).trans (hc _ hi))
    rw [h, mul_one]
    exact norm_sub_le' (k hi hj) (by rw [norm_sub_rev, mul_comm]; exact k hj hi)
  have hn (n : ℕ) : derivedSeries G (n + 2) ≤ near iso Set.univ (c ^ 2 ^ n) := by
    induction n with
    | zero => simpa using (Subgroup.commutator_mono h0 h0).trans (tame iso c)
    | succ n ih => rw [pow_succ 2, pow_mul, sq]; exact (Subgroup.commutator_mono ih ih).trans (wild iso _)
  have l : Tendsto (fun n : ℕ => (c : ℝ) ^ 2 ^ n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one c.2 c1).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have e (g : G) : ∀ᶠ n in atTop, g ∈ derivedSeries G (n + 2) → g = 1 := by
    by_cases h : ∀ x : F, g • x = (1 : G) • x
    · exact .of_forall fun _ _ => eq_of_smul_eq_smul h
    obtain ⟨x, hx⟩ := not_forall.1 h
    filter_upwards [(l.mul_const ‖x‖).eventually_lt_const (u := ‖g • x - x‖) (by simpa [sub_eq_zero] using hx)] with n h' hg
    exact absurd (hn n hg x trivial) (by simpa using h')
  obtain ⟨n, h⟩ := (eventually_all.2 e).exists
  exact ⟨n + 2, eq_bot_iff.2 h⟩
end LocalGaloisGroupSoluble

theorem s_soluble : St_soluble := fun p F _ => by
  have : ProperSpace F := FiniteDimensional.proper ℚ_[p] F
  exact LocalGaloisGroupSoluble.solvable (F := F) fun g x => by
    have := QuaternionForms.PadicAbsoluteGaloisGroup.norm_apply (g.liftNormal (PadicAlgCl p)) (algebraMap F _ x)
    rwa [g.liftNormal_commutes] at this

end GeneralLinearForms.LocalBijection
