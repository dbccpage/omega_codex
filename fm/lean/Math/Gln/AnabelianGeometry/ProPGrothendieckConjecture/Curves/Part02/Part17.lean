import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F}
  {W : ValuationSubring F} {R : Subring F} {u a b G y : F} {η η' ζ : Qb p}
theorem val_mul_lt_of_le_one_of_lt (h : v a ≤ 1) {r : ℝ} (k : v b < r) : v (a * b) < r := (v.map_mul a b).trans_lt ((mul_le_of_le_one_left (v.nonneg _) h).trans_lt k)
theorem mul_deriv_div_mem_and_val_le (h : IsSmoothWithCoordinate v D L u) (m : a ∈ L) : u * D a / D u ∈ L ∧ v (u * D a / D u) ≤ v a := by
  refine ⟨div_mem (mul_mem h.1.1 (h.2.2.2.2 a m).1) (h.2.2.2.2 u h.1.1).1, ?_⟩
  rw [map_div₀, map_mul, div_le_iff₀ (v.pos h.2.2.2.1)]
  exact (mul_le_of_le_one_left (v.nonneg _) h.1.2.1).trans (h.2.2.2.2 a m).2
theorem val_mul_deriv_div_sub_lt_one (h : IsSmoothWithCoordinate v D L u) (m : a ∈ L) (n : b ∈ L) (k : v (a - b) < 1) : v (u * D a / D u - u * D b / D u) < 1 := by
  have := (mul_deriv_div_mem_and_val_le h (sub_mem m n)).2.trans_lt k
  rwa [map_sub, mul_sub, sub_div] at this
variable (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
include vc
theorem val_prime_eq_norm : v p = ‖(p : Qb p)‖ := by rw [← vc, map_natCast (algebraMap (Qb p) F)]
theorem exists_val_smul_eq_one (h : IsSmoothWithCoordinate v D L u) (m : a ∈ L) (o : a ≠ 0) : ∃ c : Qb p, v (c • a) = 1 := by
  obtain ⟨N, ϖ, -, n1, -, n2⟩ := h.2.1 {⟨a, m⟩}
  obtain ⟨n, hn⟩ := (n2 _ (n1 _ (Finset.mem_singleton_self _))).1 o
  exact ⟨(ϖ ^ n)⁻¹, by rw [abv_smul_eq_norm_mul vc, norm_inv, norm_zpow, ← hn, inv_mul_cancel₀ (v.ne_zero o)]⟩
include na
omit [Algebra (Qb p) F] vc in
theorem val_sum_pow_sub_sum_pow_le {I : Type} (s : Finset I) (f : I → F) (h : ∀ i, v (f i) ≤ 1) : v ((∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p) ≤ v p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.out.ne_zero]
  | insert i s n e =>
    rw [Finset.sum_insert n, Finset.sum_insert n]
    convert abv_add_le_of_le_of_le na (abv_add_pow_sub_pow_sub_pow_le_abv_prime na hp.out (h i) ((integralElementsSubring₂ na).sum_mem fun j _ => h j)) e using 2
    ring
theorem val_sub_pow_le_val_prime_of_nearly_regular_root (pt : IsSpecialFibrePoint₂ p v W) (h : IsSmoothWithCoordinate v D L u) (rc : ∀ c, algebraMap (Qb p) F c ∈ R) (rw : ∀ a ∈ R, a ∈ L → v a ≤ 1 → a ∈ W) (mG : G ∈ R) (lG : G ∈ L) (lb : b ∈ L) (vb : v b ≤ 1) (e : v (G - b ^ p) ≤ v p)
    (ma : a ∈ R) (la : a ∈ L) (k : ∀ c : Qb p, c • (b - a) ∈ W → v (c • (b - a)) < 1) : v a ≤ 1 ∧ v (b - a) < 1 ∧ v (G - a ^ p) ≤ v p := by
  have rs : ∀ (c : Qb p) {x}, x ∈ R → c • x ∈ R := fun c x m => Algebra.smul_def c x ▸ mul_mem (rc c) m
  have va : v a ≤ 1 := not_lt.1 fun l => by
    obtain ⟨c, o⟩ := exists_val_smul_eq_one vc h la (v.pos_iff.1 (one_pos.trans l))
    have q : v (c • b) < 1 := by
      rw [abv_smul_eq_norm_mul vc] at o ⊢
      nlinarith [norm_nonneg c, v.nonneg b]
    have := abv_sub_lt_of_lt_of_lt na q (k c (smul_sub c b a ▸ sub_mem (pt.2.1 _ q) (rw _ (rs c ma) (L.smul_mem la) o.le)))
    rw [smul_sub, sub_sub_cancel] at this
    exact this.ne o
  have f : v (G - a ^ p - (b - a) ^ p) ≤ v p := by
    convert abv_add_le_of_le_of_le na e (abv_add_pow_sub_pow_sub_pow_le_abv_prime na hp.out va (abv_sub_le_of_le_of_le na vb va)) using 2
    rw [add_sub_cancel]; ring
  have g : v ((b - a) ^ p) ≤ v p := not_lt.1 fun l => by
    obtain ⟨c, o⟩ := exists_val_smul_eq_one vc h (sub_mem lb la) fun z => (v.nonneg _).not_gt (by simpa [z, hp.out.ne_zero] using l)
    have o' : v (c ^ p • (b - a) ^ p) = 1 := by rw [← smul_pow, map_pow, o, one_pow]
    have q : v (c ^ p • (G - a ^ p - (b - a) ^ p)) < 1 := by
      rw [← o', abv_smul_eq_norm_mul vc, abv_smul_eq_norm_mul vc]
      exact mul_lt_mul_of_pos_left (f.trans_lt l) (norm_pos_iff.2 fun z => by simp [z] at o')
    have := sub_mem (rw _ (rs (c ^ p) (sub_mem mG (pow_mem ma p))) (L.smul_mem (sub_mem lG (pow_mem la p))) (by simpa [smul_sub] using abv_add_le_of_le_of_le na q.le o'.le)) (pt.2.1 _ q)
    rw [← smul_sub, sub_sub_cancel, ← smul_pow, ← W.valuation_le_one_iff, map_pow, pow_le_one_iff hp.out.ne_zero, W.valuation_le_one_iff] at this
    exact (k c this).ne o
  refine ⟨va, lt_of_pow_lt_pow_left₀ p zero_le_one ?_, by simpa using abv_add_le_of_le_of_le na f g⟩
  rw [← map_pow, one_pow]
  exact g.trans_lt (val_prime_eq_norm vc ▸ AbsoluteGenusZero.padicAlgCl_norm_prime_lt_one₂)
theorem exists_root_mod_p_level_succ (p2 : p ≠ 2) (h : IsSmoothWithCoordinate v D L (u ^ p)) (h' : IsSmoothWithCoordinate v D L' u) (le : L ≤ L') (lG : G ∈ L) (vG : v G ≤ 1) :
    ∃ b ∈ L', v b ≤ 1 ∧ v (G - b ^ p) ≤ v p ∧ v ((u * D b / D u) ^ p - u ^ p * D G / D (u ^ p)) < 1 := by
  obtain ⟨s1, s2⟩ := s0_holds p F v D L p2 na vc _ h
  obtain ⟨b, e⟩ := (s2 G lG).1
  have vp : v p < 1 := val_prime_eq_norm vc ▸ AbsoluteGenusZero.padicAlgCl_norm_prime_lt_one₂
  replace e := e.trans (mul_le_of_le_one_left (v.nonneg _) vG)
  have vb : ∀ i, v (b i) ≤ 1 := fun i => (pow_le_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 ((s1 b i).trans (by simpa using abv_sub_le_of_le_of_le na vG (e.trans vp.le)))
  have mS : ∑ i, (u ^ p) ^ i.1 * (b i).1 ^ p ∈ L := sum_mem fun i _ => mul_mem (pow_mem h.1.1 _) (pow_mem (b i).2 _)
  have q := val_mul_deriv_div_sub_lt_one h lG mS (e.trans_lt vp)
  simp only [pow_right_comm u p, ← mul_pow] at e q
  have vf : ∀ i : Fin p, v (u ^ i.1 * b i) ≤ 1 := fun i => (integralElementsSubring₂ na).mul_mem (pow_mem h'.1.2.1 _) (vb i)
  have mf : ∀ i : Fin p, u ^ i.1 * b i ∈ L' := fun i => mul_mem (pow_mem h'.1.1 _) (le (b i).2)
  have d0 := h'.2.2.2.1
  have d1 := h.2.2.2.1
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 hp.out.pos
  have d2 : ∀ a : F, D (a ^ p) = p * a ^ n * D a := fun a => by rw [D.leibniz_pow, show p - 1 = n by omega]; simp [mul_assoc]
  have d3 : ∀ a : F, a ^ p = a ^ n * a := fun a => by rw [hn, pow_succ]
  rw [d2, mul_ne_zero_iff, mul_ne_zero_iff] at d1
  obtain ⟨⟨p0, u0⟩, -⟩ := d1
  have k : ∀ i : Fin p, v ((u * D (u ^ i.1 * b i) / D u) ^ p - u ^ p * D ((u ^ i.1 * b i) ^ p) / D (u ^ p)) < 1 := fun i => by
    have k1 : v (u * D (u ^ i.1 * b i) / D u - i.1 * (u ^ i.1 * b i)) < 1 := by
      convert val_mul_lt_of_le_one_of_lt ((integralElementsSubring₂ na).mul_mem (pow_mem h'.1.2.1 i.1) ((mul_deriv_div_mem_and_val_le h (b i).2).2.trans (vb i))) vp using 2
      rw [d2, d3, D.leibniz, D.leibniz_pow]
      cases i.1 <;> simp [pow_succ] <;> field
    have k2 := (mul_deriv_div_mem_and_val_le h' (mf i)).2.trans (vf i)
    obtain ⟨r, hr⟩ := Int.prime_dvd_pow_self_sub hp.out i.1
    replace hr : (i.1 : F) ^ p - i.1 = p * r := by exact_mod_cast congrArg (Int.cast : ℤ → F) hr
    rw [show u ^ p * D ((u ^ i.1 * b i) ^ p) / D (u ^ p) = (u ^ i.1 * b i) ^ n * (u * D (u ^ i.1 * b i) / D u) by rw [d2, d2, d3 u]; field]
    have k3 := vf i
    generalize u * D (u ^ i.1 * b i) / D u = θ at *
    generalize u ^ i.1 * b i = f at *
    convert abv_sub_lt_of_lt_of_lt na (abv_add_lt_of_lt_of_lt na ((abv_pow_sub_pow_le_abv_sub na k2 ((integralElementsSubring₂ na).mul_mem (natCast_mem _ _) k3) p).trans_lt k1) (val_mul_lt_of_le_one_of_lt ((integralElementsSubring₂ na).mul_mem (pow_mem k3 p) (intCast_mem _ r)) vp)) (val_mul_lt_of_le_one_of_lt ((integralElementsSubring₂ na).pow_mem k3 n) k1) using 2
    rw [mul_pow, d3 f]; linear_combination f ^ n * f * hr
  refine ⟨_, sum_mem fun i _ => mf i, (integralElementsSubring₂ na).sum_mem fun i _ => vf i, by simpa using abv_sub_le_of_le_of_le na e (val_sum_pow_sub_sum_pow_le na Finset.univ _ vf), ?_⟩
  have := abv_sub_lt_of_lt_of_lt na (abv_add_lt_of_lt_of_lt na ((val_sum_pow_sub_sum_pow_le na Finset.univ _ fun i => (mul_deriv_div_mem_and_val_le h' (mf i)).2.trans (vf i)).trans_lt vp)
    (Finset.sum_induction _ (v · < 1) (fun _ _ => abv_add_lt_of_lt_of_lt na) (by simp) fun i (_ : i ∈ Finset.univ) => k i)) q
  simp only [map_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_sub_distrib] at this ⊢
  convert this using 2
  ring
theorem val_normalForm_quotient_sub_lt_one (h0 : η ≠ 0) (h1 : ‖η‖ < 1) (e' : η' ^ p = -(p * η)) (va : v a ≤ 1) (q : v (G - a ^ p) ≤ v p) :
    v (η • a) < 1 ∧ v ((η' ^ p)⁻¹ • ((1 + η ^ p • G) / (1 + η • a) ^ p - 1) - a) < 1 := by
  have v1 : v (algebraMap _ F η) < 1 := vc η ▸ h1
  have x1 : v (η • a) < 1 := by rw [Algebra.smul_def, mul_comm]; exact val_mul_lt_of_le_one_of_lt va v1
  have x2 : v (1 + η • a) = 1 := (abv_eq_of_abv_sub_lt₂ na (by simpa using x1)).trans v.map_one
  have p0 : (p : F) ≠ 0 := v.ne_zero_iff.1 (by rw [val_prime_eq_norm vc]; simpa using hp.out.ne_zero)
  obtain ⟨c, c1, c2⟩ := exists_one_add_pow_prime_eq₂ na hp.out x1.le
  have g := (abv_pow_sub_pow_le_abv_sub na x2.le v.map_one.le p).trans_lt (by simpa using x1)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hp.out.two_le
  refine ⟨x1, lt_of_eq_of_lt (congrArg v ?_) (val_mul_lt_of_le_one_of_lt (a := ((1 + η • a) ^ p)⁻¹) (by simp [x2]) (abv_sub_lt_of_lt_of_lt na (abv_sub_lt_of_lt_of_lt na (val_mul_lt_of_le_one_of_lt ((integralElementsSubring₂ na).mul_mem va c1) x1)
    (val_mul_lt_of_le_one_of_lt (a := (G - a ^ p) / p * algebraMap _ F η ^ n) ((integralElementsSubring₂ na).mul_mem ((map_div₀ v _ _).trans_le (div_le_one_of_le₀ q (v.nonneg _))) (pow_mem v1.le _)) v1)) (val_mul_lt_of_le_one_of_lt va g)))⟩
  have := pow_ne_zero p (v.ne_zero_iff.1 (x2 ▸ one_ne_zero))
  have := (map_ne_zero (algebraMap _ F)).2 h0
  generalize (1 + η • a) ^ p = w at *
  rw [e', one_pow]
  simp only [Algebra.smul_def, map_inv₀, map_neg, map_mul, map_pow, map_natCast, mul_pow] at c2 ⊢
  generalize algebraMap _ F η = e at *
  rw [show e ^ p = e ^ n * e * e by rw [hn]; ring] at c2 ⊢
  field_simp
  linear_combination c2
theorem val_pow_sub_self_sub_lt_one_of_one_add_smul_pow (z : IsPrimitiveRoot ζ p) (e : (1 + (ζ - 1) • y) ^ p = 1 + (ζ - 1) ^ p • a) (l : ‖ζ - 1‖ * v a < 1) : v (y ^ p - y - a) < 1 := by
  obtain ⟨z0, z1⟩ := norm_sub_one_pos_and_lt_one z
  obtain ⟨κ, k1, k2, k3⟩ := exists_smul_p_eq_pow_smul_abv_eq_one na vc z
  have x1 : v ((ζ - 1) • y) ≤ 1 := by
    have : v (1 + (ζ - 1) • y) ^ p ≤ 1 := by
      rw [← map_pow, e]
      refine abv_add_le_of_le_of_le na v.map_one.le ?_
      rw [abv_smul_eq_norm_mul vc, norm_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_of_le_one z0.le z1.le hp.out.ne_zero) (v.nonneg _)).trans l.le
    simpa using abv_sub_le_of_le_of_le na ((pow_le_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 this) v.map_one.le
  obtain ⟨c, c1, c2⟩ := exists_one_add_pow_prime_eq₂ na hp.out x1
  have q : a - y ^ p = κ * (1 + (ζ - 1) • y * c) * y := by
    refine smul_right_injective F (pow_ne_zero p (norm_pos_iff.1 z0)) ?_
    simp only [Algebra.smul_def, map_pow, mul_pow] at *
    linear_combination c2 - e + y * (1 + algebraMap _ F (ζ - 1) * y * c) * k1
  have y0 := v.nonneg y
  have k : ‖ζ - 1‖ * v y < 1 ∧ ‖ζ - 1‖ * v y * v y < 1 := by
    obtain o | o := le_or_gt (v y) 1
    · constructor <;> nlinarith [mul_nonneg z0.le y0]
    have := pow_le_pow_right₀ o.le hp.out.two_le
    rw [abv_eq_of_abv_sub_lt₂ na (b := y ^ p) (q ▸ val_mul_lt_of_le_one_of_lt ((integralElementsSubring₂ na).mul_mem k2.le (add_mem (one_mem _) (mul_mem x1 c1))) (by rw [map_pow]; nlinarith)), map_pow] at l
    constructor <;> nlinarith [mul_pos z0 (one_pos.trans o)]
  have := abv_add_lt_of_lt_of_lt na (((v.map_mul (κ + 1) y).trans_le (mul_le_mul_of_nonneg_right k3 y0)).trans_lt k.1) (val_mul_lt_of_le_one_of_lt ((integralElementsSubring₂ na).mul_mem k2.le c1) (b := (ζ - 1) • y * y) (by rw [map_mul, abv_smul_eq_norm_mul vc]; exact k.2))
  rw [← v.map_neg]
  convert this using 2
  linear_combination q
omit na vc in
theorem exists_seq_pow_eq_neg_prime_mul (z : IsPrimitiveRoot ζ p) {ε : Qb p} (e1 : ‖ζ - 1‖ ^ p < ‖ε‖) (e2 : ‖ε‖ < 1) : ∃ η : ℕ → Qb p, η 0 ^ p = ε ∧ ∀ i, η (i + 1) ^ p = -(p * η i) ∧ η i ≠ 0 ∧ ‖η i‖ < 1 ∧ ∀ c, c = η (i + 1) ^ p / (ζ - 1) ^ p →
    1 < ‖c‖ ∧ ‖ζ - 1‖ * ‖c‖ < 1 ∧ ‖c‖ ^ p ^ i ≤ p := by
  obtain ⟨z0, z1⟩ := norm_sub_one_pos_and_lt_one z
  obtain ⟨κ, k1, k2, -⟩ := exists_smul_p_eq_pow_smul_abv_eq_one (v := NormedField.toAbsoluteValue (Qb p)) (PadicAlgCl.isNonarchimedean p) (fun _ => rfl) z
  replace k1 := congrArg norm k1
  rw [norm_smul, norm_smul, show ‖κ‖ = 1 from k2, mul_one, norm_pow] at k1
  choose r h using fun y : Qb p => IsAlgClosed.exists_pow_nat_eq y hp.out.pos
  let η : ℕ → Qb p := Nat.rec (r ε) fun _ y => r (-(p * y))
  have s : ∀ i, η (i + 1) ^ p = -(p * η i) := fun i => h _
  have p0 : 0 < ‖(p : Qb p)‖ := by simpa using hp.out.ne_zero
  have a : ∀ i, (‖η (i + 1)‖ / ‖ζ - 1‖) ^ p = ‖η i‖ / ‖ζ - 1‖ := fun i => by rw [div_pow, ← norm_pow, s, norm_neg, norm_mul, ← k1]; field
  have b0 : ‖η 0‖ < 1 := lt_of_pow_lt_pow_left₀ p zero_le_one (by rwa [← norm_pow, show η 0 ^ p = ε from h _, one_pow])
  have b : ∀ i, 1 < ‖η i‖ / ‖ζ - 1‖ ∧ ‖η i‖ < 1 ∧ (‖η i‖ / ‖ζ - 1‖) ^ p ^ i ≤ p := fun i => by
    induction i with
    | zero =>
      refine ⟨(one_lt_div z0).2 (lt_of_pow_lt_pow_left₀ p (norm_nonneg _) (by rwa [← norm_pow (η 0), show η 0 ^ p = ε from h _])), b0, ?_⟩
      have := k1.trans_le (pow_le_pow_of_le_one z0.le z1.le hp.out.two_le)
      rw [sq, mul_le_mul_iff_right₀ z0, R.hasValuationEq_prime_one, Real.rpow_neg_one, inv_le_iff_one_le_mul₀' (one_pos.trans R.cl_p)] at this
      rw [pow_zero, pow_one, div_le_iff₀ z0]
      linarith
    | succ i k =>
      have o := (one_lt_pow_iff_of_nonneg (by positivity) hp.out.ne_zero).1 (a i ▸ k.1)
      exact ⟨o, ((div_le_div_iff_of_pos_right z0).1 ((le_self_pow₀ o.le hp.out.ne_zero).trans_eq (a i))).trans_lt k.2.1, by rw [pow_succ', pow_mul, a]; exact k.2.2⟩
  refine ⟨η, h _, fun i => ⟨s i, fun o => by simpa [o] using one_pos.trans (b i).1, (b i).2.1, fun c e => ?_⟩⟩
  rw [e, ← div_pow, norm_pow, norm_div, a, mul_div_cancel₀ _ z0.ne']
  exact b i
end ProPGrothendieck.CurveTowers.C
