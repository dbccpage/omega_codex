import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.PlaneRepresentation.InertiaFixedRoot

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open IntermediateField ProPGrothendieck.CurveTowers.R ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem c4_p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
theorem c4_up {K : IntermediateField ℚ_[p] (Qb p)} {E : ℕ} {ϖ : Qb p} (ba : Ba K E ϖ) (F : IntermediateField K (Qb p)) [FiniteDimensional K F] :
    ∃ z, Ba (F.restrictScalars ℚ_[p]) (E * Module.finrank K F) z := by
  obtain ⟨p2, e0, te, m, w, h⟩ := ba
  have d0 := (Module.finrank_pos (R := K) (M := F)).ne'
  have p0 := zero_lt_one.trans (c4_p1 (p := p))
  have k : ∀ n : ℤ, ((p : ℝ) ^ (-(1 / (E * Module.finrank K F : ℕ) : ℝ))) ^ n = (p : ℝ) ^ (-(n / (E * Module.finrank K F : ℕ) : ℝ)) := fun n => by
    rw [← Real.rpow_mul_intCast p0.le]; congr 1; ring
  have b0 := Real.rpow_pos_of_pos p0 (-(1 / (E * Module.finrank K F : ℕ) : ℝ))
  have hK : ∀ a ∈ K, a ≠ 0 → ∃ n : ℤ, ‖a‖ = ((p : ℝ) ^ (-(1 / (E * Module.finrank K F : ℕ) : ℝ))) ^ (Module.finrank K F * n) := fun a i o => (h a i o).imp fun n e => by
    rw [k, e]; congr 1; push_cast; field_simp
  obtain ⟨z, e⟩ := exists_norm_eq_of_norm_eq_pow_finrank b0 (Real.rpow_lt_one_of_one_lt_of_neg c4_p1 (neg_lt_zero.2 (by positivity))) hK te ⟨ϖ, m⟩ (by
    rw [← zpow_natCast, k, w]; congr 1; push_cast; field_simp)
  exact ⟨z, p2, mul_ne_zero e0 d0, fun a t => F.algebraMap_mem ⟨a, te a t⟩, z.2, e, fun a i o => (exists_norm_eq_zpow_of_finrank b0 hK ⟨a, i⟩ fun t => o (congrArg Subtype.val t)).imp fun n e => e.trans (k n)⟩
theorem norm_prime_padicAlgCl_eq_inv : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by simpa using PadicAlgCl.norm_extends p (p : ℚ_[p])
theorem c4_k0 (p2 : p ≠ 2) : Ba (maxUnramified p) 1 p := by
  refine ⟨p2, one_ne_zero, fun a ⟨n, n0, e⟩ => ?_, _root_.natCast_mem _ p, by simp [HasValuationEq, norm_prime_padicAlgCl_eq_inv, Real.rpow_neg_one], fun a i o => ?_⟩
  · by_cases o : a = 0
    · exact o ▸ zero_mem _
    have l := Nat.one_lt_pow n0 hp.out.one_lt
    refine subset_adjoin _ _ ⟨p ^ n - 1, by omega, fun t => hp.out.not_dvd_one ((Nat.dvd_sub_iff_right l.le (dvd_pow_self p n0)).1 t), mul_right_cancel₀ o ?_⟩
    rw [pow_sub_one_mul (by omega), e, one_mul]
  · obtain ⟨n, e⟩ := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0.discrete_exists_norm_eq_zpow_of_mem_maxUnramified₂ (AbsoluteGrothendieck.PadicGaloisTowers.Red.integralSpanReduction_holds p) a i o
    exact ⟨-n, by simp [HasValuationEq, e]⟩
theorem exists_teichmuller_norm_sub_pow_lt_one {c : Qb p} (h : ‖c‖ ≤ 1) (n : ℕ) : ∃ t, PadicElementCondition t ∧ PadicElementCondition (t ^ p ^ n) ∧ ‖t‖ ≤ 1 ∧ ‖c - t ^ p ^ n‖ < 1 := by
  obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos hp.out.pos n)
  rw [norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_pos hp.out.pos n).ne'] at h
  obtain ⟨t, a, b⟩ : ∃ t, PadicElementCondition t ∧ ‖d - t‖ < 1 := by
    rcases h.eq_or_lt with h | h
    · obtain ⟨N, ω, a, b, c⟩ := AbsoluteGenusZero.exists_teichmuller_rootOfUnity_near h
      exact ⟨ω, Te_of_pow_eq_one a b, c⟩
    · exact ⟨0, ⟨1, one_ne_zero, by simp [hp.out.ne_zero]⟩, by simpa using h⟩
  have t1 : ‖t‖ ≤ 1 := by simpa [ValuationAtLeast₂] using cl_te' a
  refine ⟨t, a, a.imp fun m e => ⟨e.1, by rw [← pow_mul, mul_comm, pow_mul, e.2]⟩, t1, ?_⟩
  obtain ⟨r, e⟩ := sub_dvd_pow_sub_pow (⟨d, h⟩ : unitBallValuationSubring₂ p) ⟨t, t1⟩ (p ^ n)
  rw [show d ^ p ^ n - t ^ p ^ n = (d - t) * r from congrArg Subtype.val e, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) b r.2
theorem exists_localFieldPairCondition (p2 : p ≠ 2) (K₀ : IntermediateField ℚ_[p] (Qb p)) [FiniteDimensional ℚ_[p] K₀] : ∃ K₁ ≥ K₀, ∃ e, ∀ n, ∃ K ϖ, LocalFieldPairCondition K₁ K e n ϖ := by
  obtain ⟨S, rfl⟩ : K₀.FG := essFiniteType_iff.1 inferInstance
  have : FiniteDimensional (maxUnramified p) (adjoin (maxUnramified p) (S : Set (Qb p))) := finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  obtain ⟨π, ba⟩ := c4_up (c4_k0 p2) (adjoin (maxUnramified p) (S : Set (Qb p)))
  generalize 1 * _ = e at ba
  refine ⟨(adjoin (maxUnramified p) (S : Set (Qb p))).restrictScalars ℚ_[p], adjoin_le_iff.2 (subset_adjoin (maxUnramified p) _), e, fun n => ?_⟩
  generalize (adjoin (maxUnramified p) (S : Set (Qb p))).restrictScalars ℚ_[p] = K₁ at ba
  obtain ⟨ϖ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π (pow_pos hp.out.pos n)
  have i := Algebra.IsIntegral.isIntegral (R := K₁) ϖ
  have := adjoin.finiteDimensional i
  obtain ⟨-, -, -, te, -, -, h⟩ := c4_up ba K₁⟮ϖ⟯
  obtain ⟨-, e0, t1, m, w, h1⟩ := ba
  have p0 := zero_lt_one.trans (c4_p1 (p := p))
  have q0 := (pow_pos hp.out.pos n).ne'
  have w' : HasValuationEq ϖ (1 / (e * p ^ n : ℕ)) := (pow_left_inj₀ (norm_nonneg _) (by positivity) q0).1 (by
    rw [← norm_pow, w, ← Real.rpow_mul_natCast p0.le]; congr 1; push_cast; field_simp)
  have z0 : ϖ ≠ 0 := norm_pos_iff.1 (w'.symm ▸ by positivity)
  have mm : ϖ ∈ K₁⟮ϖ⟯.restrictScalars ℚ_[p] := mem_adjoin_simple_self K₁ ϖ
  have d : Module.finrank K₁ K₁⟮ϖ⟯ = p ^ n := by
    have d0 := Module.finrank_pos (R := K₁) (M := K₁⟮ϖ⟯)
    refine le_antisymm ?_ (Nat.le_of_dvd d0 ?_)
    · rw [adjoin.finrank i, ← Polynomial.natDegree_X_pow_sub_C (n := p ^ n) (r := (⟨_, m⟩ : K₁))]
      exact Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ (by simp)) (Polynomial.X_pow_sub_C_ne_zero (pow_pos hp.out.pos n) _)
    · obtain ⟨k, a⟩ := h ϖ mm z0
      have := (Real.rpow_right_inj p0 c4_p1.ne').1 (w'.symm.trans a)
      push_cast at this
      field_simp at this
      exact Int.natCast_dvd_natCast.1 ⟨k, by exact_mod_cast (by linear_combination -this : (Module.finrank K₁ K₁⟮ϖ⟯ : ℝ) = (p : ℝ) ^ n * k)⟩
  rw [d] at h
  refine ⟨K₁⟮ϖ⟯.restrictScalars ℚ_[p], ϖ, fun a o => K₁⟮ϖ⟯.algebraMap_mem ⟨a, o⟩, ⟨p2, mul_ne_zero e0 q0, te, mm, w', h⟩, m, fun a o => ⟨h1 a o, ?_⟩⟩
  generalize K₁⟮ϖ⟯.restrictScalars ℚ_[p] = K at te mm
  have b0 : 0 < ‖ϖ ^ p ^ n‖ := norm_pos_iff.2 (pow_ne_zero _ z0)
  have b1 : ‖ϖ ^ p ^ n‖ < 1 := w.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg c4_p1 (neg_lt_zero.2 (by positivity)))
  have b2 : ‖ϖ‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) q0).1 (norm_pow ϖ _ ▸ b1.le)
  have k : ∀ j : ℤ, ‖ϖ ^ p ^ n‖ ^ j = (p : ℝ) ^ (-(j / e : ℝ)) := fun j => by
    rw [w, ← Real.rpow_mul_intCast p0.le]; congr 1; ring
  have key : ∀ j : ℕ, ∀ a ∈ K₁, ‖a‖ ≤ 1 → ∃ a' ∈ K, ‖a'‖ ≤ 1 ∧ ‖a' ^ p ^ n - a‖ ≤ max (‖ϖ ^ p ^ n‖ ^ j) (p : ℝ)⁻¹ := fun j => by
    induction j with
    | zero => exact fun a _ l => ⟨0, zero_mem _, by simp, by simp [zero_pow q0, l]⟩
    | succ j ih =>
      intro a o l
      obtain ⟨t, c1, c2, c3, c4⟩ := exists_teichmuller_norm_sub_pow_lt_one l n
      have o' := sub_mem o (t1 _ c2)
      obtain ⟨b, d1, d2, d3⟩ := ih _ (div_mem o' m) (by
        rw [norm_div, div_le_one b0]
        by_cases z : a - t ^ p ^ n = 0
        · simp [z]
        obtain ⟨u, s⟩ := h1 _ o' z
        rw [s, ← k] at c4 ⊢
        simpa using zpow_le_mul_zpow_of_lt b0 b1 (j := 0) c4)
      have d4 : ‖ϖ * b‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ b2 (norm_nonneg _) d2
      refine ⟨t + ϖ * b, add_mem (te t c1) (mul_mem mm d1), (IsUltrametricDist.norm_add_le_max _ _).trans (max_le c3 d4), ?_⟩
      obtain ⟨r, s⟩ := exists_add_pow_prime_pow_eq hp.out (⟨t, c3⟩ : unitBallValuationSubring₂ p) ⟨_, d4⟩ n
      generalize hr : (⟨t, c3⟩ : unitBallValuationSubring₂ p) * ⟨_, d4⟩ * r = r'
      have s' : (t + ϖ * b) ^ p ^ n = t ^ p ^ n + (ϖ * b) ^ p ^ n + p * r' := by
        rw [mul_assoc, mul_assoc, ← mul_assoc _ _ r, hr] at s
        exact congrArg Subtype.val s
      rw [show (t + ϖ * b) ^ p ^ n - a = ϖ ^ p ^ n * (b ^ p ^ n - (a - t ^ p ^ n) / ϖ ^ p ^ n) + p * r' by rw [s']; field]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (le_max_of_le_right ?_)) <;> rw [norm_mul]
      · refine (mul_le_mul_of_nonneg_left d3 b0.le).trans ?_
        rw [mul_max_of_nonneg _ _ b0.le, pow_succ']
        exact max_le_max le_rfl (mul_le_of_le_one_left (by positivity) b1.le)
      · exact norm_prime_padicAlgCl_eq_inv (p := p) ▸ mul_le_of_le_one_right (norm_nonneg _) r'.2
  by_cases z : a = 0
  · exact ⟨0, zero_mem _, by simp [z, zero_pow q0]⟩
  obtain ⟨u, s⟩ := h1 a o z
  rw [HasValuationEq, ← k, ← norm_zpow] at s
  obtain ⟨b, d1, -, d3⟩ := key e _ (div_mem o (zpow_mem m u)) (by rw [norm_div, s]; exact div_self_le_one _)
  refine ⟨ϖ ^ u * b, mul_mem (zpow_mem mm u) d1, ?_⟩
  rw [← zpow_natCast ‖_‖, k, Int.cast_natCast, div_self (Nat.cast_ne_zero.2 e0), Real.rpow_neg_one, max_self] at d3
  rw [show (ϖ ^ u * b) ^ p ^ n - a = (ϖ ^ p ^ n) ^ u * (b ^ p ^ n - a / (ϖ ^ p ^ n) ^ u) by
    rw [mul_pow, ← zpow_natCast (ϖ ^ u), zpow_comm, zpow_natCast]; field, norm_mul, s]
  exact mul_le_mul_of_nonneg_left d3 (norm_nonneg _)
end ProPGrothendieck.CurveTowers.C
