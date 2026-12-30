import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative Subgroup
open ProPGrothendieck.CurveTowers.T.K (isNearInDegree isNearInDegree_pow_refl m2_of' m2_tr m2_mu isNearInDegree_pow m2_dp)
open AbsoluteGrothendieck.L0 (Qb)

theorem transfer_eq_prod_conj_of_normal {G A : Type} [Group G] [CommGroup A] (H : Subgroup G) [H.FiniteIndex] (nH : H.Normal) (l : H →* A) {n : ℕ} (f : Fin n → G)
    (b : Function.Bijective fun i => (f i : G ⧸ H)) (h : H) :
    MonoidHom.transfer l h = ∏ i, l ⟨(f i)⁻¹ * h * f i, by simpa [mul_assoc] using nH.conj_mem h h.2 (f i)⁻¹⟩ := by
  let _ := H.fintypeQuotientOfFiniteIndex
  let β := Equiv.ofBijective _ b
  have hf : ∀ q, (f (β.symm q) : G ⧸ H) = q := β.apply_symm_apply
  rw [← β.symm.prod_comp, MonoidHom.transfer_def l ⟨_, Subgroup.isComplement_range_left hf⟩, Subgroup.leftTransversals.diff]
  refine Finset.prod_congr rfl fun q _ => congrArg l (Subtype.ext ?_)
  have e : (h.1)⁻¹ • q = q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using nH.conj_mem h h.2 g⁻¹)
  simp only [Subgroup.smul_apply_eq_smul_apply_inv_smul, Subgroup.IsComplement.leftQuotientEquiv_apply hf, smul_eq_mul, e, mul_assoc]

variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {ζ : ℕ → Qb p} (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)
variable {O : Subgroup X.P} {e : O →* Multiplicative ℤ_[p]} {s y y' : X.T.KK} {r c : ℝ}

theorem tower_absoluteValue_normalized : H.NormalizedValueCondition p X.v := ⟨X.gd.1, X.gd.2.1⟩
theorem valuation_prime_pos_and_le_half : 0 < X.v p ∧ X.v p ≤ 2⁻¹ := by
  refine ⟨(H.val_prime_pos_and_lt_one tower_absoluteValue_normalized).1, ?_⟩
  rw [H.val_prime_eq_inv₂ tower_absoluteValue_normalized]
  exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.out.two_le)

theorem valuation_mul_logDeriv_le_of_pow_mem (sm : IsSmoothWithCoordinate X.v X.D (fx _ X.T.af O) s) {n : ℕ} (n0 : n ≠ 0) (h : y ^ n ∈ fx (Qb p) X.T.af O) : X.v (n * X.D y / y) ≤ X.v (X.D s) := by
  have := abv_mul_logDeriv_le_abv_mul_deriv sm h 1
  rwa [one_mul, one_mul, m2_dp X.D y n0] at this

include z
theorem kummerRoot_pow_mem_fixedField₂ {m : ℕ} (h : Km X.T ζ e m y) : y ^ p ^ m ∈ fx (Qb p) X.T.af O := (tower_mem_fixedField_iff X.T _ _).2 fun d o => (g2_kf z (isKummerRoot_pow z h _) ⟨d, o⟩).2 (by simp)

theorem tw_cmp (sm : IsSmoothWithCoordinate X.v X.D (fx _ X.T.af O) s) {j k : ℕ} (h : Km X.T ζ e j y) (h' : Km X.T ζ e (j + k) y') :
    X.v (p ^ (j + k) * X.D y' / y' - p ^ j * X.D y / y) ≤ X.v (p ^ j * X.D s) := by
  have a := isKummerRoot_pow_prime_pow z h k
  have b := isKummerRoot_pow z h' (p ^ k)
  have f0 : y' ^ p ^ k / y ≠ 0 := div_ne_zero b.1 h.1
  have fm : y' ^ p ^ k / y ∈ fx (Qb p) X.T.af O := (tower_mem_fixedField_iff X.T _ _).2 fun d o => by
    rw [map_div₀, a.2 ⟨d, o⟩, b.2 ⟨d, o⟩, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left]
    exact (map_ne_zero _).2 (pow_ne_zero _ ((z _).1.ne_zero (pow_ne_zero _ hp.out.ne_zero)))
  have e1 : X.D (y' ^ p ^ k / y) / (y' ^ p ^ k / y) = p ^ k * (X.D y' / y') - X.D y / y := by
    have := derivation_mul_div_mul_eq_add X.D f0 h.1
    rw [div_mul_cancel₀ _ h.1, g2_dp X.D h'.1] at this
    rw [eq_sub_iff_add_eq, ← this]; push_cast; ring
  have := abv_mul_logDeriv_le_abv_mul_deriv sm fm ((p : X.T.KK) ^ j)
  rw [e1] at this
  refine le_of_eq_of_le (congrArg X.v ?_) this
  rw [pow_add]; ring

theorem leafData_pow_mul_logDeriv (sm : IsSmoothWithCoordinate X.v X.D (fx _ X.T.af O) s) (ce : Continuous e) {j : ℕ} (h : Km X.T ζ e j y) (l : X.v (p ^ j * X.D s) < r) :
    IsLeadApproximation X.T X.v X.D ζ e (p ^ j * X.D y / y) r :=
  ⟨ce, eventually_atTop.2 ⟨j, fun m hm y' h' => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact (tw_cmp z sm h h').trans_lt l⟩⟩

end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
