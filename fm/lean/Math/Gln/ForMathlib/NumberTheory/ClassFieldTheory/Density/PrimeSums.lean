import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Density.Defs
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.IdealGroup
import Gln.ForMathlib.NumberTheory.NumberField.IdealCount
import Gln.ForMathlib.NumberTheory.NumberField.PrimesAbove

noncomputable section
namespace ClassFieldTheory
open NumberField Filter AlgebraicNumberTheory
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem summable_idealAbsNorm_rpow (s : ℝ) (hs : 1 < s) :
    Summable fun d : {d : IdealGroup K // IsIntegralIdeal d} => idealAbsNorm d.1 ^ (-s) := by
  obtain ⟨e, -, -, hn, -⟩ := exists_equiv_isIntegralIdeal (K := K)
  rw [← e.summable_iff]
  exact (summable_and_tsum_absNorm_rpow_eq_dedekindZeta s hs).1.congr fun I => by simp [Function.comp_apply, hn]

theorem tsum_idealAbsNorm_rpow_eq_dedekindZeta (s : ℝ) (hs : 1 < s) :
    ((∑' d : {d : IdealGroup K // IsIntegralIdeal d}, idealAbsNorm d.1 ^ (-s) : ℝ) : ℂ) = dedekindZeta K s := by
  obtain ⟨e, -, -, hn, -⟩ := exists_equiv_isIntegralIdeal (K := K)
  rw [← (summable_and_tsum_absNorm_rpow_eq_dedekindZeta s hs).2, ← e.tsum_eq]
  simp [hn]

theorem summable_primeNorm_rpow (s : ℝ) (hs : 1 < s) : Summable fun v : NonzeroPrime K => primeNorm v ^ (-s) := by
  have hi : Function.Injective fun v : NonzeroPrime K =>
      (⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ : nonZeroDivisors (Ideal (𝓞 K))) :=
    fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)
  exact ((summable_and_tsum_absNorm_rpow_eq_dedekindZeta s hs).1.comp_injective hi).congr fun _ => rfl

theorem summable_mul_primeNorm_rpow (f : NonzeroPrime K → ℂ) (C : ℝ) (hC : ∀ v, ‖f v‖ ≤ C) (s : ℝ) (hs : 1 < s) :
    Summable fun v => f v * ((primeNorm v ^ (-s) : ℝ) : ℂ) := by
  refine .of_norm_bounded ((summable_primeNorm_rpow s hs).mul_left C) fun v => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (primeNorm_pos v).le _)]
  exact mul_le_mul_of_nonneg_right (hC v) (Real.rpow_nonneg (primeNorm_pos v).le _)

theorem primeSum_add (f g : NonzeroPrime K → ℂ) (C D : ℝ) (hf : ∀ v, ‖f v‖ ≤ C) (hg : ∀ v, ‖g v‖ ≤ D) (s : ℝ) (hs : 1 < s) :
    primeSum (f + g) s = primeSum f s + primeSum g s := by
  unfold primeSum
  rw [← (summable_mul_primeNorm_rpow f C hf s hs).tsum_add (summable_mul_primeNorm_rpow g D hg s hs)]
  exact tsum_congr fun v => add_mul _ _ _

theorem primeSum_sum {ι : Type} (S : Finset ι) (a : ι → ℂ) (f : ι → NonzeroPrime K → ℂ) (hf : ∀ i v, ‖f i v‖ ≤ 1)
    (s : ℝ) (hs : 1 < s) :
    primeSum (fun v => ∑ i ∈ S, a i * f i v) s = ∑ i ∈ S, a i * primeSum (f i) s := by
  unfold primeSum
  rw [Finset.sum_congr rfl fun i _ => tsum_mul_left.symm,
    ← Summable.tsum_finsetSum fun i _ => (summable_mul_primeNorm_rpow (f i) 1 (hf i) s hs).mul_left (a i)]
  exact tsum_congr fun v => by rw [Finset.sum_mul]; simp [mul_assoc]

theorem primeSum_const_mul (a : ℂ) (f : NonzeroPrime K → ℂ) (s : ℝ) : primeSum (fun v => a * f v) s = a * primeSum f s := by
  simp [primeSum, mul_assoc, tsum_mul_left]

theorem re_primeSum_primeIndicator_mono (p q : NonzeroPrime K → Prop) (h : ∀ v, p v → q v) (s : ℝ) (hs : 1 < s) :
    (primeSum (primeIndicator p) s).re ≤ (primeSum (primeIndicator q) s).re := by
  unfold primeSum
  rw [Complex.re_tsum (summable_mul_primeNorm_rpow _ 1 (norm_primeIndicator_le p) s hs), Complex.re_tsum (summable_mul_primeNorm_rpow _ 1 (norm_primeIndicator_le q) s hs)]
  refine Summable.tsum_le_tsum (fun v => ?_) (Complex.hasSum_re (summable_mul_primeNorm_rpow _ 1 (norm_primeIndicator_le p) s hs).hasSum).summable
    (Complex.hasSum_re (summable_mul_primeNorm_rpow _ 1 (norm_primeIndicator_le q) s hs).hasSum).summable
  have h0 : 0 ≤ primeNorm v ^ (-s) := Real.rpow_nonneg (by linarith [two_le_primeNorm v]) _
  by_cases hp : p v
  · simp [primeIndicator_apply, hp, h v hp]
  · by_cases hq : q v <;> simp [primeIndicator_apply, hp, hq, h0]

theorem primeSum_primeIndicator (p : NonzeroPrime K → Prop) (s : ℝ) :
    primeSum (primeIndicator p) s = ((NumberField.Set.primeIdealZetaSum {v | p v} s : ℝ) : ℂ) := by
  rw [NumberField.Set.primeIdealZetaSum_def,
    tsum_subtype {v | p v} (fun v : NonzeroPrime K => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)), Complex.ofReal_tsum]
  refine tsum_congr fun v => ?_
  simp only [primeIndicator_apply, Set.indicator_apply, Set.mem_ofPred_eq, primeNorm]
  split_ifs <;> simp

theorem boundedNearOne_primeSum_of_finite (f : NonzeroPrime K → ℂ) (hf : {v | f v ≠ 0}.Finite) : BoundedNearOne (primeSum f) := by
  refine ⟨∑ v ∈ hf.toFinset, ‖f v‖, eventually_mem_nhdsWithin.mono fun s (hs : 1 < s) => ?_⟩
  rw [primeSum, tsum_eq_sum (s := hf.toFinset) fun v hv => by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv
    simp [hv]]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (primeNorm_pos v).le _)]
  exact mul_le_of_le_one_right (norm_nonneg _) ((primeNorm_rpow_neg_le_half v s hs).trans (by norm_num))

theorem boundedNearOne_primeSum_sub_of_eventually_eq (f g : NonzeroPrime K → ℂ) (C : ℝ) (hg : ∀ v, ‖g v‖ ≤ C)
    (h : ∀ᶠ v in cofinite, f v = g v) : BoundedNearOne fun s => primeSum f s - primeSum g s := by
  rw [eventually_cofinite] at h
  have hfin : {v | (f - g) v ≠ 0}.Finite :=
    h.subset fun v hv e => hv (by simp [e])
  obtain ⟨B, hB⟩ := (hfin.image fun v => ‖(f - g) v‖).bddAbove
  have hd : ∀ v, ‖(f - g) v‖ ≤ max B 0 := fun v => by
    by_cases hv : (f - g) v = 0
    · rw [hv]; simp
    · exact le_max_of_le_left (hB ⟨v, hv, rfl⟩)
  refine (boundedNearOne_primeSum_of_finite (f - g) hfin).congr fun s hs => ?_
  have := primeSum_add g (f - g) _ _ hg hd s hs
  rw [add_sub_cancel] at this
  rw [this]
  ring

theorem summable_primeNorm_under_rpow (s : ℝ) (hs : 1 < s) :
    Summable fun w : NonzeroPrime L => primeNorm (w.under (𝓞 K)) ^ (-s) := by
  rw [← (Equiv.sigmaFiberEquiv (fun w : NonzeroPrime L => w.under (𝓞 K))).summable_iff]
  have : ∀ v, Finite {w : NonzeroPrime L // w.under (𝓞 K) = v} := fun v => (finite_setOf_under_eq v).to_subtype
  refine (summable_sigma_of_nonneg fun x => Real.rpow_nonneg (primeNorm_pos _).le _).2
    ⟨fun v => Summable.of_finite, ?_⟩
  refine ((summable_primeNorm_rpow s hs).mul_left (Module.finrank (𝓞 K) (𝓞 L) : ℝ)).of_nonneg_of_le
    (fun v => tsum_nonneg fun x => Real.rpow_nonneg (primeNorm_pos _).le _) fun v => ?_
  have := Fintype.ofFinite {w : NonzeroPrime L // w.under (𝓞 K) = v}
  rw [tsum_fintype, Finset.sum_congr rfl (g := fun _ => primeNorm v ^ (-s))
    fun x _ => by simp only [Equiv.sigmaFiberEquiv_apply, x.2],
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_under_eq_le_finrank v) (Real.rpow_nonneg (primeNorm_pos _).le _)

theorem boundedNearOne_primeSum_of_inertiaDeg (f : NonzeroPrime L → ℂ) (C : ℝ) (hC : ∀ w, ‖f w‖ ≤ C)
    (hf : ∀ᶠ w : NonzeroPrime L in cofinite, w.asIdeal.inertiaDeg (𝓞 K) = 1 → f w = 0) : BoundedNearOne (primeSum f) := by
  rw [eventually_cofinite] at hf
  let E := hf.toFinset
  have hB : Summable fun w : NonzeroPrime L => (if w ∈ E then ‖f w‖ else 0) + |C| * primeNorm (w.under (𝓞 K)) ^ (-(2 : ℝ)) :=
    (summable_of_ne_finset_zero (s := E) fun w hw => if_neg hw).add ((summable_primeNorm_under_rpow 2 one_lt_two).mul_left |C|)
  refine ⟨_, eventually_mem_nhdsWithin.mono fun s (hs : 1 < s) => tsum_of_norm_bounded hB.hasSum fun w => ?_⟩
  have h0 : 0 ≤ primeNorm w ^ (-s) := Real.rpow_nonneg (primeNorm_pos w).le _
  have hb : 0 ≤ |C| * primeNorm (w.under (𝓞 K)) ^ (-(2 : ℝ)) :=
    mul_nonneg (abs_nonneg C) (Real.rpow_nonneg (primeNorm_pos _).le _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  by_cases hw : w ∈ E
  · rw [if_pos hw]
    exact le_add_of_le_of_nonneg
      (mul_le_of_le_one_right (norm_nonneg _) ((primeNorm_rpow_neg_le_half w s hs).trans (by norm_num))) hb
  · rw [if_neg hw, zero_add]
    simp only [E, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hw
    rcases eq_or_ne (f w) 0 with h | h
    · rw [h, norm_zero, zero_mul]; exact hb
    · refine mul_le_mul ((hC w).trans (le_abs_self C)) ?_ h0 (abs_nonneg C)
      have hne : w.asIdeal.inertiaDeg (𝓞 K) ≠ 1 := fun hd => h (hw hd)
      have h0' : w.asIdeal.inertiaDeg (𝓞 K) ≠ 0 := (w.asIdeal.inertiaDeg_pos _).ne'
      rw [primeNorm_eq_under_pow_inertiaDeg (K := K) w, ← Real.rpow_natCast, ← Real.rpow_mul (primeNorm_pos _).le]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith [two_le_primeNorm (w.under (𝓞 K))]) ?_
      have : (2 : ℝ) ≤ (w.asIdeal.inertiaDeg (𝓞 K) : ℕ) := by exact_mod_cast (by omega : 2 ≤ w.asIdeal.inertiaDeg (𝓞 K))
      nlinarith

theorem primeSum_inertiaDeg_one_eq_finsum (f : NonzeroPrime L → ℂ) (C : ℝ) (hC : ∀ w, ‖f w‖ ≤ C) (s : ℝ) (hs : 1 < s) :
    primeSum (fun w : NonzeroPrime L => if w.asIdeal.inertiaDeg (𝓞 K) = 1 then f w else 0) s =
      primeSum (fun v : NonzeroPrime K =>
        ∑ᶠ w : NonzeroPrime L, if w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1 then f w else 0) s := by
  let F := fun w : NonzeroPrime L => (if w.asIdeal.inertiaDeg (𝓞 K) = 1 then f w else 0) * ((primeNorm w ^ (-s) : ℝ) : ℂ)
  have hF : Summable F := summable_mul_primeNorm_rpow _ |C| (fun w => by
    split_ifs
    · exact (hC w).trans (le_abs_self C)
    · simp) s hs
  let e := Equiv.sigmaFiberEquiv (fun w : NonzeroPrime L => w.under (𝓞 K))
  have : ∀ v, Finite {w : NonzeroPrime L // w.under (𝓞 K) = v} := fun v => (finite_setOf_under_eq v).to_subtype
  show ∑' w, F w = _
  rw [← e.tsum_eq, show (∑' c, F (e c)) = ∑' c, (F ∘ e) c from rfl,
    Summable.tsum_sigma' (fun v => Summable.of_finite) (e.summable_iff.2 hF)]
  refine tsum_congr fun v => ?_
  have := Fintype.ofFinite {w : NonzeroPrime L // w.under (𝓞 K) = v}
  beta_reduce
  rw [tsum_fintype, finsum_eq_sum_of_support_subset _ (s := (finite_setOf_under_eq (L := L) v).toFinset) (fun w hw => by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hw
      obtain ⟨h, -⟩ := hw
      simpa using h.1),
    Finset.sum_mul, Finset.sum_subtype _ (p := fun w : NonzeroPrime L => w.under (𝓞 K) = v) (fun w => by simp)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Function.comp_apply, e, Equiv.sigmaFiberEquiv_apply, F, x.2, true_and]
  split_ifs with h
  · rw [primeNorm_eq_under_pow_inertiaDeg (K := K) x.1, h, pow_one, x.2]
  · simp

theorem boundedNearOne_primeSum_sub_finsum (f : NonzeroPrime L → ℂ) (C : ℝ) (hC : ∀ w, ‖f w‖ ≤ C) :
    BoundedNearOne fun s => primeSum f s - primeSum (fun v : NonzeroPrime K =>
      ∑ᶠ w : NonzeroPrime L, if w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1 then f w else 0) s := by
  let f1 := fun w : NonzeroPrime L => if w.asIdeal.inertiaDeg (𝓞 K) = 1 then f w else 0
  let f2 := fun w : NonzeroPrime L => if w.asIdeal.inertiaDeg (𝓞 K) = 1 then 0 else f w
  have h1 : ∀ w, ‖f1 w‖ ≤ |C| := fun w => by
    simp only [f1]; split_ifs
    · exact (hC w).trans (le_abs_self C)
    · simp
  have h2 : ∀ w, ‖f2 w‖ ≤ |C| := fun w => by
    simp only [f2]; split_ifs
    · simp
    · exact (hC w).trans (le_abs_self C)
  have hb : BoundedNearOne (primeSum f2) :=
    boundedNearOne_primeSum_of_inertiaDeg (K := K) f2 |C| h2 (Eventually.of_forall fun w hw => if_pos hw)
  refine BoundedNearOne.congr hb fun s hs => ?_
  have hadd : f = f1 + f2 := by
    funext w
    simp only [Pi.add_apply, f1, f2]; split_ifs <;> simp
  rw [← primeSum_inertiaDeg_one_eq_finsum f C hC s hs]
  conv_rhs => arg 1; rw [hadd]
  rw [primeSum_add f1 f2 |C| |C| h1 h2 s hs]
  ring

end ClassFieldTheory
