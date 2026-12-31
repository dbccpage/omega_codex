import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Inertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
section
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (na : IsNonarchimedean v) {a b c : K}
theorem abv_mul_lt_one_of_le_one_of_lt_one (h : v a ≤ 1) (k : v b < 1) : v (a * b) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right h (v.nonneg _) k
theorem g2_p1 (h : v a ≤ 1) (n : ℕ) : v (a ^ n) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) h
theorem g2_ev (h : v a < 1) (b : K) : ∀ᶠ m in atTop, v (a ^ m * b) < 1 := by
  simp only [map_mul, map_pow]
  exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg a) h).mul_const (v b)).eventually_lt_const (by simp)
include na
theorem g2_ad (h : v a < 1) (k : v b < 1) : v (a + b) < 1 := (na a b).trans_lt (max_lt h k)
theorem abv_sub_lt_one_of_lt_one (h : v a < 1) (k : v b < 1) : v (a - b) < 1 := by rw [sub_eq_add_neg]; exact g2_ad na h (by rwa [v.map_neg])
theorem g2_one (h : v (a - b) < 1) (k : v b = 1) : v a = 1 := by
  rw [← sub_add_cancel a b, (CompatibilityTheory.IsNonarchimedean.add_eq_right_of_lt na) (h.trans_eq k.symm), k]
theorem abv_pow_sub_pow_lt_one (h : v a ≤ 1) (k : v b ≤ 1) (l : v (a - b) < 1) (n : ℕ) : v (a ^ n - b ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n i =>
    rw [show a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + b ^ n * (a - b) by ring]
    exact g2_ad na (abv_mul_lt_one_of_le_one_of_lt_one h i) (abv_mul_lt_one_of_le_one_of_lt_one (g2_p1 k n) l)
variable {p : ℕ} [Fact p.Prime] (vp : v p < 1)
include vp
set_option synthInstance.maxSize 640 in
theorem g2_dep (h : v a ≤ 1) (k : v b ≤ 1) {n : ℤ} (l : v (b - n * a) < 1) : v (b ^ p - a ^ (p - 1) * b) < 1 := by
  obtain ⟨r, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ p - n) p).1 (by simp)
  have e' : (n : K) ^ p = n + p * r := by exact_mod_cast congrArg (Int.cast : ℤ → K) (sub_eq_iff_eq_add'.1 e)
  have i := fun n => na.apply_intCast_le_one (n := n) (by simp) (map_one v) (map_neg_eq_map v)
  have : b ^ p - a ^ (p - 1) * b = (b ^ p - (n * a) ^ p) + (r * a ^ p * p - a ^ (p - 1) * (b - n * a)) := by
    rw [mul_pow, e', ← pow_sub_one_mul (Fact.out : p.Prime).ne_zero a]; ring
  rw [this]
  exact g2_ad na (abv_pow_sub_pow_lt_one na k (by rw [map_mul]; exact mul_le_one₀ (i _) (v.nonneg _) h) l p)
    (abv_sub_lt_one_of_lt_one na (abv_mul_lt_one_of_le_one_of_lt_one (by rw [map_mul]; exact mul_le_one₀ (i _) (v.nonneg _) (g2_p1 h _)) vp) (abv_mul_lt_one_of_le_one_of_lt_one (g2_p1 h _) l))
set_option synthInstance.maxSize 768 in
theorem not_abv_intCast_lt_one_of_not_dvd {n : ℤ} (h : ¬ (p : ℤ) ∣ n) : ¬ v n < 1 := fun l => by
  obtain ⟨u, w, e⟩ := (Nat.prime_iff_prime_int.1 Fact.out).irreducible.coprime_iff_not_dvd.2 h
  have := g2_ad na (abv_mul_lt_one_of_le_one_of_lt_one (by first | simpa using ((na.apply_intCast_le_one (n := u))) | exact_mod_cast ((na.apply_intCast_le_one (n := u))) | exact fun _ _ _ _ _ => ((na.apply_intCast_le_one (n := u))) _ ‹_› _ ‹_› | exact fun _ => ((na.apply_intCast_le_one (n := u))) | (convert ((na.apply_intCast_le_one (n := u))) <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | with_unfolding_all exact ((na.apply_intCast_le_one (n := u))) | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) vp) (abv_mul_lt_one_of_le_one_of_lt_one (by first | simpa using ((na.apply_intCast_le_one (n := w))) | exact_mod_cast ((na.apply_intCast_le_one (n := w))) | exact fun _ _ _ _ _ => ((na.apply_intCast_le_one (n := w))) _ ‹_› _ ‹_› | exact fun _ => ((na.apply_intCast_le_one (n := w))) | (convert ((na.apply_intCast_le_one (n := w))) <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | with_unfolding_all exact ((na.apply_intCast_le_one (n := w))) | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) l)
  rw [show (u : K) * p + w * n = 1 by exact_mod_cast congrArg (Int.cast : ℤ → K) e] at this
  simp at this
set_option synthInstance.maxSize 640 in
theorem g2_ind (h : v a = 1) (k : v b ≤ 1) (l : ∀ n : ℤ, ¬ v (b - n * a) < 1) (m n : ℤ) : v (m * a + n * b) = max (v m) (v n) := by
  have i := fun n => na.apply_intCast_le_one (n := n) (by simp) (map_one v) (map_neg_eq_map v)
  obtain ⟨g, m, n, c, rfl, rfl⟩ : ∃ g m' n' : ℤ, IsCoprime m' n' ∧ m = g * m' ∧ n = g * n' := by
    obtain ⟨m', n', e, e', c⟩ := extract_gcd m n
    exact ⟨_, m', n', (gcd_isUnit_iff _ _).1 c, e, e'⟩
  have q : ∀ n : ℤ, (p : ℤ) ∣ n → v n < 1 := by
    rintro _ ⟨r, rfl⟩
    simpa [mul_comm] using abv_mul_lt_one_of_le_one_of_lt_one (i r) vp
  have o : ¬ ((p : ℤ) ∣ m ∧ (p : ℤ) ∣ n) := fun o => (Nat.prime_iff_prime_int.1 Fact.out).not_isUnit (c.isUnit_of_dvd' o.1 o.2)
  have e1 : max (v m) (v n) = 1 := (max_le (i _) (i _)).eq_of_not_lt fun s => o ⟨by_contra fun t => not_abv_intCast_lt_one_of_not_dvd na vp t (max_lt_iff.1 s).1, by_contra fun t => not_abv_intCast_lt_one_of_not_dvd na vp t (max_lt_iff.1 s).2⟩
  have e2 : v (m * a + n * b) = 1 := ((na _ _).trans (max_le (by simpa [h] using i m) (by rw [map_mul]; exact mul_le_one₀ (i _) (v.nonneg _) k))).eq_of_not_lt fun s => by
    by_cases t : (p : ℤ) ∣ n
    · exact not_abv_intCast_lt_one_of_not_dvd na vp (fun u => o ⟨u, t⟩) (by simpa [h, mul_comm] using abv_sub_lt_one_of_lt_one na s (abv_mul_lt_one_of_le_one_of_lt_one k (q n t)))
    obtain ⟨u, w, e⟩ := (Nat.prime_iff_prime_int.1 Fact.out).irreducible.coprime_iff_not_dvd.2 t
    have e' : (u : K) * p + w * n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → K) e
    refine l (-(w * m)) (lt_of_eq_of_lt (congrArg v ?_) (g2_ad na (abv_mul_lt_one_of_le_one_of_lt_one (i w) s) (abv_mul_lt_one_of_le_one_of_lt_one k (abv_mul_lt_one_of_le_one_of_lt_one (i u) vp))))
    push_cast
    linear_combination -b * e'
  push_cast
  rw [mul_assoc, mul_assoc, ← mul_add, map_mul, map_mul, map_mul, ← mul_max_of_nonneg _ _ (v.nonneg _), e1, e2]
end
theorem act_prod_eq_transfer_mul_prod {G A K : Type} [Group G] [CommGroup A] [Field K] (a : G →* RingAut K) (H : Subgroup G) [H.FiniteIndex] (l : H →* A) (χ : A →* K) (hχ : ∀ g x, a g (χ x) = χ x) {w : K}
    (hw : ∀ h : H, a h w = χ (l h) * w) {n : ℕ} (f : Fin n → G) (b : Function.Bijective fun i => (f i : G ⧸ H)) (g : G) : a g (∏ i, a (f i) w) = χ (MonoidHom.transfer l g) * ∏ i, a (f i) w := by
  let _ := H.fintypeQuotientOfFiniteIndex
  let β := Equiv.ofBijective _ b
  have hf : ∀ q, (f (β.symm q) : G ⧸ H) = q := β.apply_symm_apply
  rw [← β.symm.prod_comp, MonoidHom.transfer_def l ⟨_, Subgroup.isComplement_range_left hf⟩, Subgroup.leftTransversals.diff, map_prod, map_prod, ← Finset.prod_mul_distrib, ← Equiv.prod_comp (MulAction.toPerm g⁻¹)]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← hχ (f (β.symm q)), ← map_mul, ← hw, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
  simp only [Subgroup.smul_apply_eq_smul_apply_inv_smul, Subgroup.IsComplement.leftQuotientEquiv_apply hf, smul_eq_mul, mul_inv_cancel_left, MulAction.toPerm_apply]
variable {p : ℕ} [Fact p.Prime]
theorem g2_nz {ζ : Qb p} (z : IsPrimitiveRoot ζ p) : ‖ζ - 1‖ < 1 ∧ ‖(p : Qb p)‖ ^ 2 ≤ ‖ζ - 1‖ ^ p := by
  have pp : p.Prime := Fact.out
  have l : ‖ζ - 1‖ < 1 := norm_sub_one_lt_one_of_pow_prime_pow_eq_one₁₀ (n := 1) (by rw [pow_one, z.1])
  have u : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) pp.ne_zero).1 (by rw [← norm_pow, z.1, norm_one])
  have e : p - 1 + 1 = p := Nat.sub_add_cancel pp.pos
  have h := (e.symm ▸ z : IsPrimitiveRoot ζ (p - 1 + 1)).prod_one_sub_pow_eq_order
  rw [← Nat.cast_add_one, e] at h
  have k : ‖(p : Qb p)‖ ≤ ‖ζ - 1‖ ^ (p - 1) := by
    rw [← h, norm_prod, ← Finset.card_range (p - 1), ← Finset.prod_const, Finset.card_range]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_sub_rev, ← mul_geom_sum, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by simp [u])
  refine ⟨l, (pow_le_pow_left₀ (norm_nonneg _) k 2).trans ?_⟩
  rw [← pow_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) l.le (by have := pp.two_le; omega)
section
variable {K : Type} [CommMonoid K] {θ : K} {m : ℕ}
theorem g2_ap (h : θ ^ p ^ m = 1) {a : ℕ} {z : ℤ_[p]} (e : (p : ℤ_[p]) ^ m ∣ z - a) : θ ^ z.appr m = θ ^ a := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at e
  exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).1 e) h
theorem g2_as (z : ℤ_[p]) (m : ℕ) : (p : ℤ_[p]) ^ m ∣ z - z.appr m := Ideal.mem_span_singleton.1 (z.appr_spec m)
def g2c (h : θ ^ p ^ m = 1) : Multiplicative ℤ_[p] →* K where
  toFun a := θ ^ a.toAdd.appr m
  map_one' := (g2_ap h (a := 0) (by simp)).trans (pow_zero _)
  map_mul' a b := (g2_ap h (by rw [toAdd_mul, Nat.cast_add, add_sub_add_comm]; exact dvd_add (g2_as _ m) (g2_as _ m))).trans (pow_add _ _ _)
theorem g2_c1 (h : IsPrimitiveRoot θ (p ^ m)) (z : ℤ_[p]) : θ ^ z.appr m = 1 ↔ (p : ℤ_[p]) ^ m ∣ z :=
  ⟨fun e => by
    have : (p : ℤ_[p]) ^ m ∣ z.appr m := by exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) (h.2 _ e)
    have := dvd_add (g2_as z m) this
    rwa [sub_add_cancel] at this, fun e => (g2_ap h.1 (a := 0) (by simpa using e)).trans (pow_zero _)⟩
end
section
variable {G : Type} [Group G] (e : G →* Multiplicative ℤ_[p])
theorem toAdd_pow_prime_pow_apply (j : ℕ) (d : G) : ((e ^ p ^ j) d).toAdd = p ^ j * (e d).toAdd := by simp
theorem pow_add_dvd_toAdd_pow_prime_pow_iff (i j : ℕ) (d : G) : (p : ℤ_[p]) ^ (i + j) ∣ ((e ^ p ^ j) d).toAdd ↔ (p : ℤ_[p]) ^ i ∣ (e d).toAdd := by
  rw [toAdd_pow_prime_pow_apply, pow_add, mul_comm, mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
variable [TopologicalSpace G] {e} (c : Continuous e) (j : ℕ)
include c
theorem g2_op : ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ d, d ∈ U ↔ (p : ℤ_[p]) ^ j ∣ (e d).toAdd :=
  ⟨((PadicInt.toZModPow j).toAddMonoidHom.toMultiplicative.comp e).ker, ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ j).comp_continuous (continuous_toAdd.comp c)).isOpen_fiber 0, fun d => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]; rfl⟩
theorem g2_div (h : ∀ d, (p : ℤ_[p]) ^ j ∣ (e d).toAdd) : ∃ f : G →* Multiplicative ℤ_[p], Continuous f ∧ f ^ p ^ j = e := by
  choose f hf using h
  have n : (p : ℚ_[p]) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have q : ∀ d, (f d : ℚ_[p]) = (e d).toAdd / p ^ j := fun d => by rw [hf, eq_div_iff n, mul_comm]; simp
  refine ⟨.mk' (fun d => ofAdd (f d)) fun a b => congrArg ofAdd (Subtype.ext (by simp [q, add_div])), continuous_ofAdd.comp (continuous_induced_rng.2 ?_), MonoidHom.ext fun d => toAdd.injective ((toAdd_pow_prime_pow_apply _ j d).trans (hf d).symm)⟩
  exact ((continuous_subtype_val.comp (continuous_toAdd.comp c)).div_const _).congr fun d => (q d).symm
end
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] {T : BranchedGaloisCover (Qb p) Q} {ζ : ℕ → Qb p} (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {O : Subgroup Q} {e e' : O →* Multiplicative ℤ_[p]} {m : ℕ} {y y' : T.KK}
include z
theorem isKummerRoot_mul (h : Km T ζ e m y) (h' : Km T ζ e' m y') : Km T ζ (e * e') m (y * y') := ⟨mul_ne_zero h.1 h'.1, fun d => by
  rw [map_mul, h.2, h'.2, smul_mul_smul_comm]
  exact congrArg (· • (y * y')) ((g2c (z m).1.1).map_mul _ _).symm⟩
theorem isKummerRoot_pow (h : Km T ζ e m y) (n : ℕ) : Km T ζ (e ^ n) m (y ^ n) := ⟨pow_ne_zero _ h.1, fun d => by
  rw [map_pow, h.2, smul_pow]
  exact congrArg (· • (y ^ n)) ((g2c (z m).1.1).map_pow _ _).symm⟩
theorem isKummerRoot_pow_prime_pow (h : Km T ζ e m y) (j : ℕ) : Km T ζ (e ^ p ^ j) (m + j) y := ⟨h.1, fun d => by
  have : ζ (m + j) ^ p ^ j = ζ m := by
    induction j with
    | zero => simp
    | succ j i => rw [pow_succ', pow_mul, ← add_assoc, (z _).2, i]
  rw [h.2, ← this, ← pow_mul, g2_ap (z _).1.1]
  rw [toAdd_pow_prime_pow_apply, Nat.cast_mul, Nat.cast_pow, ← mul_sub, pow_add, mul_comm]
  exact mul_dvd_mul_left _ (g2_as _ m)⟩
theorem g2_kf (h : Km T ζ e m y) (d : O) : T.af d y = y ↔ (p : ℤ_[p]) ^ m ∣ (e d).toAdd := by
  rw [h.2, ← g2_c1 (z m).1, Algebra.smul_def, mul_eq_right₀ h.1, map_eq_one_iff _ (algebraMap (Qb p) T.KK).injective]
end
theorem derivation_mul_div_mul_eq_add {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) {x y : F} (a : x ≠ 0) (b : y ≠ 0) : D (x * y) / (x * y) = D x / x + D y / y := by
  simp only [D.leibniz, smul_eq_mul]
  field_simp
  ring
theorem g2_dp {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) {x : F} (a : x ≠ 0) (n : ℕ) : D (x ^ n) / x ^ n = n * (D x / x) := by
  induction n with
  | zero => simp
  | succ n i => rw [pow_succ, derivation_mul_div_mul_eq_add D (pow_ne_zero _ a) a, i]; push_cast; ring
end ProPGrothendieck.CurveTowers.F
