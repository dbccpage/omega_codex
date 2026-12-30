import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.ExpLog
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.SmallLattice
noncomputable section
set_option linter.unusedSectionVars false
open scoped Polynomial
namespace ArtinAllFields.EF.An.WeightCharacter
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p e e' : ℕ} [P : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {φ ψ : ℂ_[p] → ℂ_[p]} {Q Q' : (NormalClosureIntegers K)[X]} {w : ℂ_[p]}

theorem coeff_le {F : ℂ_[p][X]} {r : ℝ} (h : ∀ w : ℂ_[p], ‖w‖ = 1 → ‖F.eval w‖ ≤ r) (k) : ‖F.coeff k‖ ≤ r := by
  obtain ⟨n, lt, one⟩ : ∃ n > F.natDegree + k, ‖(n : ℂ_[p])‖ = 1 := ⟨(F.natDegree + k) * p + 1, Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ P.out.pos),
    Pow.norm_of_sub_one (by
      rw [Nat.cast_succ, add_sub_cancel_right, Nat.cast_mul]
      exact (mul_le (IsUltrametricDist.norm_natCast_le_one _ _) norm_p.le).trans_lt (Pow.inv_p_lt p))⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] n
  have z1 : ‖ζ‖ = 1 := (z.isOfFinOrder this.1).norm_eq_one
  have z0 := pow_ne_zero k (z.ne_zero this.1)
  have e : ∑ j ∈ .range n, F.eval (ζ ^ j) / (ζ ^ k) ^ j = F.coeff k * n := by
    simp only [Polynomial.eval_eq_sum_range' (show F.natDegree < n by omega), Finset.sum_div]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem k (Finset.mem_range.2 (by omega))]
    · simp [pow_right_comm ζ _ k, pow_ne_zero _ z0, mul_comm]
    intro i m ne
    simp only [pow_right_comm ζ _ i, mul_div_assoc, ← div_pow, ← Finset.mul_sum]
    rw [geom_sum_eq fun e => ne (z.pow_inj (Finset.mem_range.1 m) (by omega) (eq_of_div_eq_one e))]
    simp [div_pow, pow_right_comm ζ _ n, z.pow_eq_one]
  rw [← mul_one ‖_‖, ← one, ← norm_mul, ← e]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (h ζ z1)) fun j _ => by simpa [z1] using h (ζ ^ j)

theorem norm_alg (a : NormalClosureIntegers K) : ‖algebraMap _ ℂ_[p] a‖ = ‖a.1‖ := norm_up a.1

theorem norm_aeval (hw : ‖w‖ ≤ 1) (Q : (NormalClosureIntegers K)[X]) : ‖Q.aeval w‖ ≤ 1 := by
  induction Q using Polynomial.induction_on' with
  | add _ _ a b => exact Pow.add_le a b (map_add ..)
  | monomial n a => rw [Polynomial.aeval_monomial]; exact mul_le ((norm_alg a).trans_le (mem_OK_iff.1 a.2).2) ((C.Rec.padicComplexIntegers₄ p).pow_mem hw n)

theorem near_poly (e) (Q : (NormalClosureIntegers K)[X]) : Near K e (Q.aeval ·) Q := fun _ _ => by simp
theorem near_mono (h : Near K e' φ Q) (le : e ≤ e') : Near K e φ Q := fun w hw =>
  (h w hw).trans (pow_le_pow_of_le_one (by positivity) (Pow.inv_p_lt p).le le)
theorem near_add (h : Near K e φ Q) (k : Near K e ψ Q') : Near K e (φ + ψ) (Q + Q') := fun w hw => Pow.add_le (h w hw) (k w hw) (by simp; ring)
theorem near_mul (h : Near K e φ Q) (k : Near K e ψ Q') : Near K e (φ * ψ) (Q * Q') := fun w hw =>
  Pow.add_le (mul_le (norm_aeval hw Q') (h w hw))
    (mul_le (w := φ w) (Pow.add_le ((near_mono h e.zero_le w hw).trans_eq (pow_zero _)) (norm_aeval hw Q) (by simp)) (k w hw)) (by simp; ring)

theorem near_dvd (h : Near K e φ Q) (k : Near K e φ Q') : (p : (NormalClosureIntegers K)[X]) ^ e ∣ Q - Q' := by
  rw [← Polynomial.C_eq_natCast, ← map_pow, Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  rw [dvd_iff, norm_p_pow, ← norm_alg, ← Polynomial.coeff_map]
  exact coeff_le (fun w hw => Pow.sub_le (k w hw.le) (h w hw.le) (by simp)) i

variable {R : Type} [CommRing R] [Algebra (NormalClosureIntegers K)[X] R] [c : PComplete p R]

theorem smod_iff {a b : R} : a ≡ b [SMOD (Ideal.span {(p : R)} ^ e • ⊤ : Submodule R R)] ↔ (p : R) ^ e ∣ a - b := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem pow_dvd_evalAtWeight_sub_of_near (h : ∀ e, ∃ Q, Near K e φ Q) (k : Near K e φ Q) : (p : R) ^ e ∣ atW K R φ - algebraMap _ R Q := by
  choose F h using h
  have d {e Q Q'} (h : Near K e φ Q) (k : Near K e φ Q') : (p : R) ^ e ∣ algebraMap _ R Q - algebraMap _ R Q' := by
    simpa using map_dvd (algebraMap _ R) (near_dvd h k)
  obtain ⟨a, ha⟩ := c.out.prec (f := fun e => algebraMap _ R (F e)) fun le => smod_iff.2 (d (h _) (near_mono (h _) le))
  exact Classical.epsilon_spec (p := fun a : R => ∀ e Q, Near K e φ Q → (p : R) ^ e ∣ a - algebraMap _ R Q)
    ⟨a, fun e Q k => by simpa using dvd_sub (d (h e) k) (smod_iff.1 (ha e))⟩ e Q k

theorem evalAtWeight_eq_of_forall_dvd {a : R} (h : ∀ e, ∃ Q, Near K e φ Q ∧ (p : R) ^ e ∣ a - algebraMap _ R Q) : atW K R φ = a :=
  sub_eq_zero.1 <| c.out.haus _ fun e => smod_iff.2 <| (h e).elim fun Q k => by
    simpa using dvd_sub (pow_dvd_evalAtWeight_sub_of_near (fun e => (h e).imp fun _ => And.left) k.1) k.2

theorem near_exp (hp : 2 < p) {l : NormalClosureIntegers K} (h : ‖l.1‖ ≤ (p : ℝ)⁻¹) (eq : ∀ w, φ w = NormedSpace.exp (w * algebraMap _ ℂ_[p] l)) :
    ∃ ψ, ∀ e, ∃ Q, Near K e ψ Q ∧ Near K e φ (1 + .C l * .X * Q) := by
  rw [← norm_alg] at h
  have m (k : ℕ) : ∃ a : NormalClosureIntegers K, algebraMap _ ℂ_[p] a = algebraMap _ ℂ_[p] l ^ k / (k + 1).factorial := by
    have : algebraMap _ ℂ_[p] (l.1 ^ k / (k + 1).factorial) = algebraMap _ ℂ_[p] l ^ k / (k + 1).factorial := by rw [map_div₀, map_pow, map_natCast]; rfl
    exact ⟨⟨_, mem_OK_iff.2 ⟨div_mem (pow_mem (mem_OK_iff.1 l.2).1 k) (natCast_mem _ (k + 1).factorial), by
      rw [← norm_up, this]; exact (norm_term hp h k).trans (sqrt_pow_le k)⟩⟩, this⟩
  choose a ha using m
  refine ⟨fun w => ∑' k, (w * algebraMap _ ℂ_[p] l) ^ k / (k + 1).factorial, fun e => ⟨∑ k ∈ .range (2 * e), .X ^ k * .C (a k), (and_iff_left_of_imp fun k w hw => ?_).2 fun w hw => ?_⟩⟩
  · convert near_add (near_poly e 1) (near_mul (near_poly e (.C l * .X)) k) w hw using 3
    rw [eq, exp_eq hp (mul_le hw h), Pi.add_apply, Pi.mul_apply, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm _ w]
  have b := norm_term hp (mul_le hw h)
  simp only [map_sum, map_mul, Polynomial.aeval_X_pow, Polynomial.aeval_C, ha, ← mul_div_assoc, ← mul_pow]
  rw [← ((summable_sqrt p).of_norm_bounded b).sum_add_tsum_nat_add (2 * e), add_sub_cancel_left, inv_eq, ← pow_mul]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le fun k => (b _).trans (by rw [pow_add]; exact mul_le_of_le_one_left (by positivity) (sqrt_pow_le k))

theorem dvd_exp (hp : 2 < p) {l : NormalClosureIntegers K} (h : ‖l.1‖ ≤ (p : ℝ)⁻¹ ^ (e + 1)) (eq : ∀ w, φ w = NormedSpace.exp (w * algebraMap _ ℂ_[p] l)) :
    (p : R) ^ (e + 1) * algebraMap (NormalClosureIntegers K)[X] R .X ∣ atW K R φ - 1 := by
  obtain ⟨ψ, k⟩ := near_exp hp (h.trans (pow_le_of_le_one (by positivity) (Pow.inv_p_lt p).le e.succ_ne_zero)) eq
  choose Q a b using k
  rw [evalAtWeight_eq_of_forall_dvd (a := 1 + algebraMap (NormalClosureIntegers K)[X] R (.C l * .X) * atW K R ψ) fun e => ⟨_, b e, by
    simpa [← mul_sub] using (pow_dvd_evalAtWeight_sub_of_near (R := R) (fun e => ⟨_, a e⟩) (a e)).mul_left _⟩, add_sub_cancel_left, map_mul]
  exact (mul_dvd_mul_right (by simpa using map_dvd ((algebraMap (NormalClosureIntegers K)[X] R).comp Polynomial.C) (dvd_iff.2 (h.trans (norm_p_pow _).ge))) _).mul_right _

variable {u : ℂ_[p]}

theorem sq_ne : p ^ 2 - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow two_ne_zero P.out.one_lt)

theorem norm_sq_sub : ‖((p ^ 2 - 1 : ℕ) : ℂ_[p])‖ = 1 := by
  rw [Nat.cast_pred (pow_pos P.out.pos 2), norm_sub_rev]
  refine Pow.norm_of_sub_one ?_
  rw [sub_sub_cancel_left, norm_neg, Nat.cast_pow, norm_pow, norm_p]
  exact pow_lt_one₀ (by positivity) (Pow.inv_p_lt p) two_ne_zero

theorem hasLog_of_pow (h : ‖u ^ (p ^ 2 - 1) - 1‖ ≤ (p : ℝ)⁻¹) : HasLog p u :=
  (hasLog h).elim fun n k => ⟨(p ^ 2 - 1) * n, mul_ne_zero sq_ne k.1, by rw [pow_mul]; exact k.2⟩

theorem norm_log_of_pow (hp : 2 < p) (h : ‖u ^ (p ^ 2 - 1) - 1‖ ≤ (p : ℝ)⁻¹) : ‖ArtinSoluble.P.padicLogarithm u‖ = ‖u ^ (p ^ 2 - 1) - 1‖ := by
  rw [← norm_log hp h, (hasLog_of_pow h).padicLog_pow, norm_mul, norm_sq_sub, one_mul]

theorem intLog_eq {k : ℤ} (h : ‖(u * (p : ℂ_[p]) ^ k) ^ (p ^ 2 - 1) - 1‖ ≤ (p : ℝ)⁻¹) : Int.log p ‖u‖ = k := by
  have := (hasLog_of_pow h).norm_eq
  rw [norm_mul, norm_zpow, norm_p, inv_zpow] at this
  rw [eq_of_mul_inv_eq_one this, Int.log_zpow P.out.one_lt]

theorem exists_log (hp : 2 < p) {a : PadicAlgCl p} (m : a ∈ K) {k : ℤ} (e : algebraMap _ _ a = u) (h : ‖(u * (p : ℂ_[p]) ^ k) ^ (p ^ 2 - 1) - 1‖ ≤ (p : ℝ)⁻¹) :
    ∃ l : NormalClosureIntegers K, ‖l.1‖ = ‖(u * (p : ℂ_[p]) ^ k) ^ (p ^ 2 - 1) - 1‖ ∧ ∀ w, pw w u = NormedSpace.exp (w * algebraMap _ ℂ_[p] l) := by
  obtain ⟨z, hz⟩ : ∃ z : K, embIn ℂ_[p] K.val z = u * (p : ℂ_[p]) ^ k := ⟨⟨a, m⟩ * (p : K) ^ k, by rw [map_mul, map_zpow₀, map_natCast, ← e]; rfl⟩
  obtain ⟨A, B⟩ := LocalCharacterWeights.hasLog_emb_and_emb_padicLog K.val (x := z) (by rw [← norm_embIn K.val, hz, (hasLog_of_pow h).norm_eq])
  have E : algebraMap _ ℂ_[p] (K.val (ArtinSoluble.P.padicLogarithm z)) = ArtinSoluble.P.padicLogarithm (u * (p : ℂ_[p]) ^ k) := by
    rw [B, ← hz]; exact (A.padicLog_map _ (continuous_algebraMap _ ℂ_[p])).symm
  have n := norm_log_of_pow hp h
  rw [← E, norm_up] at n
  exact ⟨⟨_, emb_mem K.val (z := ArtinSoluble.P.padicLogarithm z) (n.trans_le (h.trans (Pow.inv_p_lt p).le))⟩, n, fun w => by rw [pw, intLog_eq h, ← E]; rfl⟩

end ArtinAllFields.EF.An.WeightCharacter
