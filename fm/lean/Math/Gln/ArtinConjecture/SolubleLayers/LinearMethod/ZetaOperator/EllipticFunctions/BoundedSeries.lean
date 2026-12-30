import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
noncomputable section
namespace ArtinSoluble.L.Op.EllipticFunctions.Ser
open Filter Topology Finset PowerSeries

section
variable {K : Type} [Field K] (f g h : K⟦X⟧)

theorem hasSubst : HasSubst (f - C (constantCoeff f)) := .of_constantCoeff_zero' (by simp)

def sb : K⟦X⟧ →ₐ[K] K⟦X⟧ := substAlgHom (hasSubst f)

theorem sb_eq_subst_sub_constantCoeff : sb f g = subst (f - C (constantCoeff f)) g := congrFun (coe_substAlgHom _) g

theorem sb_eq_subst₂ {f : K⟦X⟧} (h : constantCoeff f = 0) (g) : sb f g = subst f g := by simp [sb_eq_subst_sub_constantCoeff, h]

theorem substitution_X : sb f X = f - C (constantCoeff f) := substAlgHom_X _

@[simp] theorem substitution_C (a : K) : sb f (C a) = C a := (sb f).commutes a

theorem dvd_sub_sum (n : ℕ) : X ^ n ∣ g - ∑ d ∈ range n, C (coeff d g) * X ^ d :=
  X_pow_dvd_iff.2 fun m hm => by simp [coeff_X_pow, hm]

theorem coeff_hom (φ : K⟦X⟧ →+* K⟦X⟧) (hC : ∀ a, φ (C a) = C a) (hX : constantCoeff (φ X) = 0) (n : ℕ) :
    coeff n (φ g) = ∑ d ∈ range (n + 1), coeff d g * coeff n (φ X ^ d) := by
  have := map_dvd φ (dvd_sub_sum g (n + 1))
  rw [map_pow] at this
  simpa [sub_eq_zero, hC] using X_pow_dvd_iff.1 ((pow_dvd_pow_of_dvd (X_dvd_iff.2 hX) _).trans this) n n.lt_succ_self

theorem coeff_substitution (n : ℕ) : coeff n (sb f g) = ∑ d ∈ range (n + 1), coeff d g * coeff n ((f - C (constantCoeff f)) ^ d) := by
  simpa [substitution_X] using coeff_hom g (sb f).toRingHom (substitution_C f) (by simp [substitution_X]) n

theorem hom_eq (φ : K⟦X⟧ →+* K⟦X⟧) (hC : ∀ a, φ (C a) = C a) (hX : constantCoeff (φ X) = 0) : φ g = sb (φ X) g := by
  ext n; simp [coeff_hom g φ hC hX, coeff_substitution, hX]

@[simp] theorem constantCoeff_sb₂ : constantCoeff (sb f g) = constantCoeff g := by simpa using coeff_substitution f g 0

@[simp] theorem coeff_one_sb : coeff 1 (sb f g) = coeff 1 g * coeff 1 f := by simpa [sum_range_succ] using coeff_substitution f g 1

@[simp] theorem X_substitution : sb X g = g := (hom_eq g (.id _) (by simp) (by simp)).symm

theorem substitution_substitution : sb h (sb f g) = sb (sb h f) g := by
  refine (hom_eq g ((sb h).comp (sb f)).toRingHom (by simp) (by simp)).trans ?_
  rw [sb_eq_subst_sub_constantCoeff _ g, sb_eq_subst_sub_constantCoeff _ g]; simp [substitution_X]

theorem rescale_eq_sb (a : K) : rescale a g = sb (C a * X) g := by rw [rescale_eq_subst, sb_eq_subst₂ (by simp), smul_eq_C_mul]

theorem expand_eq_sb {q : ℕ} (hq : q ≠ 0) : expand q hq g = sb (X ^ q) g := by
  simpa using hom_eq g (expand q hq).toRingHom (expand q hq).commutes (by simp [hq])

theorem derivative_sb : d⁄dX (sb f g) = sb f (d⁄dX g) * d⁄dX f := by
  rw [sb_eq_subst_sub_constantCoeff, sb_eq_subst_sub_constantCoeff, derivative_subst (hasSubst f)]; simp

theorem sb_congr_of_derivative_eq [CharZero K] {f h : K⟦X⟧} (e : d⁄dX f = d⁄dX h) : sb f g = sb h g := by
  rw [sb_eq_subst_sub_constantCoeff, sb_eq_subst_sub_constantCoeff, show f - C (constantCoeff f) = h - C (constantCoeff h) from derivative.ext (by simpa) (by simp)]

theorem exists_inv (h0 : constantCoeff f = 0) (h1 : coeff 1 f ≠ 0) : ∃ g, sb g f = X := by
  let _ := invertibleOfNonzero h1
  exact ⟨substInv f, by rw [sb_eq_subst₂ (by simp), subst_substInv_right _ h0]⟩

variable {f h} in
theorem X_pow_dvd_sb_sub {n : ℕ} (e : X ^ n ∣ f - h) : X ^ n ∣ sb f g - sb h g := X_pow_dvd_iff.2 fun m hm => by
  have e0 : constantCoeff f = constantCoeff h := by simpa [sub_eq_zero] using X_pow_dvd_iff.1 e 0 (by omega)
  rw [map_sub, coeff_substitution, coeff_substitution, ← sum_sub_distrib]
  refine sum_eq_zero fun d _ => ?_
  rw [← mul_sub, ← map_sub, X_pow_dvd_iff.1 (.trans (by simpa [e0]) (sub_dvd_pow_sub_pow _ _ d)) m hm, mul_zero]

variable {f h} in
theorem X_pow_succ_dvd_sb_sub_linear {n : ℕ} (f0 : constantCoeff f = 0) (h0 : constantCoeff h = 0) (e : X ^ n ∣ f - h) :
    X ^ (n + 1) ∣ sb f g - sb h g - C (coeff 1 g) * (f - h) := by
  obtain ⟨k, hk⟩ : X ∣ g - C (constantCoeff g) := X_dvd_iff.2 (by simp)
  rw [sub_eq_iff_eq_add] at hk
  have a : X ∣ sb f k - C (coeff 1 g) := X_dvd_iff.2 (by rw [hk]; simp)
  generalize coeff 1 g = c at a
  convert (mul_dvd_mul e a).add (mul_dvd_mul (X_pow_dvd_sb_sub k e) (X_dvd_iff.2 h0)) using 1
  all_goals first | exact pow_succ _ _ | (rw [hk]; simp [substitution_X, f0, h0]; ring)

variable {f g} in
theorem eq_of_sq [CharZero K] (e : f ^ 2 = g ^ 2) (f0 : constantCoeff f = 1) (g0 : constantCoeff g = 1) : f = g :=
  (sq_eq_sq_iff_eq_or_eq_neg.1 e).resolve_right fun e => by norm_num [e, g0] at f0

theorem exists_sqrt [CharZero K] (f0 : constantCoeff f = 1) : ∃ g, constantCoeff g = 1 ∧ g ^ 2 = f := by
  refine ⟨sb f (binomialSeries K (1 / 2 : ℚ)), by simp, ?_⟩
  rw [sq, ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat]
  simp [substitution_X, f0]

end

variable {K : Type} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧} {r r' : ℝ} {x y z a : K}

theorem add_le (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x + y‖ ≤ r := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)

theorem sub_le (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by rw [sub_eq_add_neg]; exact add_le h (by simpa)

theorem norm_eq (l : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  rw [← sub_add_cancel x y, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne, max_eq_right l.le]

variable (K) in
def O : ValuationSubring K where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' := add_le
  mul_mem' h k := (norm_mul_le _ _).trans (mul_le_one₀ h (norm_nonneg _) k)
  mem_or_inv_mem' x := (le_total ‖x‖ 1).imp id fun h => by simpa using inv_le_one_of_one_le₀ h

theorem isUnit_O (x : O K) : IsUnit x ↔ ‖x.1‖ = 1 := by
  rw [isUnit_iff_exists_inv]
  refine ⟨fun ⟨y, e⟩ => le_antisymm x.2 ?_, fun h => ⟨⟨x.1⁻¹, show ‖_‖ ≤ _ by simp [h]⟩,
    Subtype.ext (mul_inv_cancel₀ fun e => by simp [e] at h)⟩⟩
  have : ‖x.1 * y.1‖ = 1 := by rw [show x.1 * y.1 = 1 from congrArg Subtype.val e, norm_one]
  rw [← this, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) y.2

theorem residue_O (x : O K) : IsLocalRing.residue _ x = 0 ↔ ‖x.1‖ < 1 := by
  rw [← not_iff_not, ← ne_eq, IsLocalRing.residue_ne_zero_iff_isUnit, isUnit_O, not_lt]
  exact ⟨Eq.ge, le_antisymm x.2⟩

def CoeffsBoundedBy₂ (r : ℝ) (f : K⟦X⟧) : Prop := ∀ n, ‖coeff n f‖ ≤ r

theorem CoeffsBoundedBy₂.nonneg (h : CoeffsBoundedBy₂ r f) : 0 ≤ r := (norm_nonneg _).trans (h 0)

theorem CoeffsBoundedBy₂.C (h : ‖a‖ ≤ r) : CoeffsBoundedBy₂ r (C a) := fun n => by
  rw [coeff_C]; split_ifs; exacts [h, by simpa using (norm_nonneg a).trans h]

theorem CoeffsBoundedBy₂.add (h : CoeffsBoundedBy₂ r f) (k : CoeffsBoundedBy₂ r' g) : CoeffsBoundedBy₂ (max r r') (f + g) := fun n =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (h n) (k n))

theorem CoeffsBoundedBy₂.mul (h : CoeffsBoundedBy₂ r f) (k : CoeffsBoundedBy₂ r' g) : CoeffsBoundedBy₂ (r * r') (f * g) := fun n => by
  rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg h.nonneg k.nonneg) fun i _ => norm_mul_le_of_le (h _) (k _)

variable (K) in
def IntegralSeries₂ : Subring K⟦X⟧ where
  carrier := {f | CoeffsBoundedBy₂ 1 f}
  zero_mem' n := by simp
  one_mem' := by simpa using CoeffsBoundedBy₂.C (a := (1 : K)) le_rfl
  neg_mem' := by simp [CoeffsBoundedBy₂]
  add_mem' h k := by simpa using h.add k
  mul_mem' h k := by simpa using h.mul k

variable (K) in
def Bdd : Subalgebra K K⟦X⟧ where
  carrier := {f | ∃ r, CoeffsBoundedBy₂ r f}
  add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.add k⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.mul k⟩
  algebraMap_mem' _ := ⟨_, .C le_rfl⟩

theorem bdd (h : f ∈ IntegralSeries₂ K) : f ∈ Bdd K := ⟨1, h⟩

theorem C_mem (h : ‖a‖ ≤ 1) : C a ∈ IntegralSeries₂ K := CoeffsBoundedBy₂.C h

theorem X_mem : X ∈ IntegralSeries₂ K := fun n => by rw [coeff_X]; split_ifs <;> simp

theorem mem_iff : f ∈ IntegralSeries₂ K ↔ ∃ F : (O K)⟦X⟧, map (O K).subtype F = f :=
  ⟨fun h => ⟨mk fun n => ⟨_, h n⟩, by ext; simp⟩, by rintro ⟨F, rfl⟩ n; exact (coeff n F).2⟩

theorem CoeffsBoundedBy₂.sb (h : CoeffsBoundedBy₂ r g) (k : f ∈ IntegralSeries₂ K) : CoeffsBoundedBy₂ r (sb f g) := fun n => by
  rw [coeff_substitution]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h.nonneg fun i _ => ?_
  simpa using norm_mul_le_of_le (h i) (pow_mem (sub_mem k (C_mem (k 0))) i n)

theorem sb_mem (h : g ∈ IntegralSeries₂ K) (k : f ∈ IntegralSeries₂ K) : sb f g ∈ IntegralSeries₂ K := CoeffsBoundedBy₂.sb h k

theorem exists_mul (h : f ∈ IntegralSeries₂ K) (h0 : ‖constantCoeff f‖ = 1) : ∃ g ∈ IntegralSeries₂ K, f * g = 1 := by
  obtain ⟨F, rfl⟩ := mem_iff.1 h
  obtain ⟨G, e⟩ := (isUnit_iff_constantCoeff.2 ((isUnit_O (constantCoeff F)).2 h0)).exists_right_inv
  exact ⟨_, mem_iff.2 ⟨G, rfl⟩, by rw [← map_mul, e, map_one]⟩

theorem of_mul (e : g * f ∈ IntegralSeries₂ K) (h : f ∈ IntegralSeries₂ K) (h0 : ‖constantCoeff f‖ = 1) : g ∈ IntegralSeries₂ K := by
  obtain ⟨k, hk, e'⟩ := exists_mul h h0
  simpa [mul_assoc, e'] using mul_mem e hk

theorem exists_inv_mem (h : f ∈ IntegralSeries₂ K) (h0 : constantCoeff f = 0) (h1 : ‖coeff 1 f‖ = 1) :
    ∃ g ∈ IntegralSeries₂ K, constantCoeff g = 0 ∧ sb g f = X ∧ sb f g = X := by
  obtain ⟨F, rfl⟩ := mem_iff.1 h
  let _ := ((isUnit_O (coeff 1 F)).2 h1).invertible
  have F0 : constantCoeff F = 0 := Subtype.ext h0
  have G0 : constantCoeff (map (O K).subtype (substInv F)) = 0 := congrArg Subtype.val (constantCoeff_substInv F)
  refine ⟨_, mem_iff.2 ⟨substInv F, rfl⟩, G0, ?_, ?_⟩
  · rw [sb_eq_subst₂ G0, ← map_X (O K).subtype, ← subst_substInv_right F F0]
    exact (map_subst (.substInv F) _).symm
  · rw [sb_eq_subst₂ h0, ← map_X (O K).subtype, ← subst_substInv_left F F0]
    exact (map_subst (.of_constantCoeff_zero' F0) _).symm

theorem of_sq (h2 : ‖(2 : K)‖ = 1) (e : f ^ 2 ∈ IntegralSeries₂ K) (h0 : ‖constantCoeff f‖ = 1) : f ∈ IntegralSeries₂ K := fun n => by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain _ | n := n
  · simp [h0]
  have : 2 * constantCoeff f * coeff (n + 1) f = coeff (n + 1) (f ^ 2) - ∑ i ∈ range n, coeff (i + 1) f * coeff (n - i) f := by
    rw [sq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_succ']; simp; ring
  have : ‖2 * constantCoeff f * coeff (n + 1) f‖ ≤ 1 := this ▸ sub_le (e _)
    (sum_mem (S := O K) fun i hi => mul_mem (ih _ (by simpa using hi)) (ih _ (by omega)))
  simpa [h2, h0] using this

theorem noRoot [IsAlgClosed K] {Q : Polynomial K} (hQ : ∀ x, ‖x‖ < 1 → Q.eval x ≠ 0) (h : f ∈ IntegralSeries₂ K) :
    C (Q.eval 0)⁻¹ * Q.aeval f ∈ IntegralSeries₂ K := by
  let S : Submonoid (Polynomial K) := ⟨⟨{Q | CoeffsBoundedBy₂ ‖Q.eval 0‖ (Q.aeval f)}, fun h k => by simpa using h.mul k⟩, by
    simpa using CoeffsBoundedBy₂.C (a := (1 : K)) le_rfl⟩
  have : Q ∈ S := by
    rw [(IsAlgClosed.splits Q).eq_prod_roots]
    refine mul_mem (by simpa [S] using CoeffsBoundedBy₂.C le_rfl) (multiset_prod_mem _ fun P hP => ?_)
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hP
    have : 1 ≤ ‖x‖ := not_lt.1 fun l => hQ x l (Polynomial.isRoot_of_mem_roots hx)
    simpa [S, this, sub_eq_add_neg] using CoeffsBoundedBy₂.add h (CoeffsBoundedBy₂.C (a := -x) le_rfl)
  show CoeffsBoundedBy₂ 1 _
  simpa [hQ 0] using (CoeffsBoundedBy₂.C (a := (Q.eval 0)⁻¹) le_rfl).mul this

theorem const_aeval {K : Type} [CommRing K] (Q : Polynomial K) (f : K⟦X⟧) : constantCoeff (Q.aeval f) = Q.eval (constantCoeff f) := by
  induction Q using Polynomial.induction_on' <;> simp [*]

open WithPiTopology in
theorem continuous_coeff_sb (g : K⟦X⟧) (n : ℕ) : Continuous fun f : ℕ → K => coeff n (sb (mk f) g) := by
  have a : Continuous (mk : (ℕ → K) → K⟦X⟧) := continuous_pi fun _ => continuous_apply _
  simp only [coeff_substitution]
  exact continuous_finset_sum _ fun d _ => continuous_const.mul ((continuous_coeff K n).comp
    ((a.sub (continuous_C.comp ((continuous_constantCoeff K).comp a))).pow d))

variable [CompleteSpace K]

structure Val (x : K) (f : K⟦X⟧) (y : K) : Prop where
  lt : ‖x‖ < 1
  mem : f ∈ Bdd K
  sum : HasSum (fun n => coeff n f * x ^ n) y

theorem summable (hx : ‖x‖ < 1) (h : f ∈ Bdd K) : Summable fun n => ‖coeff n f * x ^ n‖ := by
  obtain ⟨r, h⟩ := h
  exact ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left r).of_nonneg_of_le (fun _ => norm_nonneg _)
    fun n => norm_mul_le_of_le (h n) (norm_pow_le _ _)

theorem exists_val (hx : ‖x‖ < 1) (h : f ∈ Bdd K) : ∃ y, Val x f y := ⟨_, hx, h, (summable hx h).of_norm.hasSum⟩

theorem val_C (hx : ‖x‖ < 1) (a : K) : Val x (C a) a := ⟨hx, (Bdd K).algebraMap_mem a, by
  convert hasSum_ite_eq 0 a using 2 with n; rw [coeff_C]; split_ifs <;> simp [*]⟩

theorem val_X (hx : ‖x‖ < 1) : Val x X x := ⟨hx, bdd X_mem, by
  convert hasSum_ite_eq 1 x using 2 with n; rw [coeff_X]; split_ifs <;> simp [*]⟩

namespace Val
variable (h : Val x f y)
include h

theorem unique (k : Val x g z) (e : f = g := by rfl) : y = z := h.sum.unique (e ▸ k.sum)

theorem add (k : Val x g z) : Val x (f + g) (y + z) := ⟨h.lt, add_mem h.mem k.mem, by simpa [add_mul] using h.sum.add k.sum⟩

theorem sub (k : Val x g z) : Val x (f - g) (y - z) := ⟨h.lt, sub_mem h.mem k.mem, by simpa [sub_mul] using h.sum.sub k.sum⟩

theorem mul (k : Val x g z) : Val x (f * g) (y * z) := by
  obtain ⟨w, l⟩ := exists_val h.lt (mul_mem h.mem k.mem)
  suffices y * z = w from this ▸ l
  have := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := fun n => coeff n f * x ^ n)
    (g := fun n => coeff n g * x ^ n) (summable h.lt h.mem) (summable h.lt k.mem)
  rw [h.sum.tsum_eq, k.sum.tsum_eq] at this
  rw [this, ← l.sum.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [coeff_mul, sum_mul]
  exact sum_congr rfl fun i hi => by rw [← mem_antidiagonal.1 hi]; ring

theorem pow (n : ℕ) : Val x (f ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using val_C h.lt 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem aeval (Q : Polynomial K) : Val x (Q.aeval f) (Q.eval y) := by
  induction Q using Polynomial.induction_on' with
  | add _ _ a b => simpa using a.add b
  | monomial n a => simpa using (val_C h.lt a).mul (h.pow n)

theorem le (l : CoeffsBoundedBy₂ r f) {n : ℕ} (d : X ^ n ∣ f) : ‖y‖ ≤ r * ‖x‖ ^ n := by
  have := l.nonneg
  rw [← h.sum.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun m => ?_
  obtain hm | hm := lt_or_ge m n
  · rw [X_pow_dvd_iff.1 d m hm, zero_mul, norm_zero]; positivity
  · exact norm_mul_le_of_le (l m) ((norm_pow_le _ _).trans (pow_le_pow_of_le_one (norm_nonneg _) h.lt.le hm))

theorem le_self (l : f ∈ IntegralSeries₂ K) (f0 : constantCoeff f = 0) : ‖y‖ ≤ ‖x‖ := by
  simpa using h.le l (n := 1) (by simpa [X_dvd_iff])

theorem norm_eq (l : f ∈ IntegralSeries₂ K) (f0 : ‖constantCoeff f‖ = 1) : ‖y‖ = 1 :=
  (Ser.norm_eq (((h.sub (val_C h.lt _)).le_self (sub_mem l (C_mem f0.le)) (by simp)).trans_lt (f0 ▸ h.lt))).trans f0

theorem sb (l : f ∈ IntegralSeries₂ K) (f0 : constantCoeff f = 0) (k : Val y g z) : Val x (sb f g) z := by
  obtain ⟨r, hr⟩ := k.mem
  obtain ⟨w, hw⟩ := exists_val h.lt ⟨r, hr.sb l⟩
  convert hw
  refine tendsto_nhds_unique k.sum.tendsto_sum_nat (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (a := fun n => r * ‖x‖ ^ n)
    (fun n => ?_) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h.lt).const_mul r)))
  have a : Val x (Ser.sb f (g - ∑ d ∈ range n, C (coeff d g) * X ^ d)) (w - ∑ d ∈ range n, coeff d g * y ^ d) := by
    simpa [substitution_X, f0, Polynomial.eval_finset_sum] using hw.sub (h.aeval (∑ d ∈ range n, .C (coeff d g) * .X ^ d))
  rw [norm_sub_rev]
  refine a.le (CoeffsBoundedBy₂.sb (fun m => ?_) l) (.trans ?_ (map_dvd _ (dvd_sub_sum g n)))
  · by_cases hm : m < n <;> simp [coeff_X_pow, hm, hr m, hr.nonneg]
  · rw [map_pow]; exact pow_dvd_pow_of_dvd (X_dvd_iff.2 (by simp)) _

end Val
end ArtinSoluble.L.Op.EllipticFunctions.Ser
