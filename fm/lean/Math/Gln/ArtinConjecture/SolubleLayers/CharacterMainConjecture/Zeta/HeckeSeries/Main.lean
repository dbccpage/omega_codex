import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.Gauss
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.Euler

noncomputable section
namespace ArtinSoluble.C.Zeta.HeckeSeries₂
open NumberField Classical
variable {K : Type} [Field K] [NumberField K] {T : Set (Pl K)} {A : Type} [CommGroup A]

def geo {𝕜 : Type} [RCLike 𝕜] (c : 𝕜) (n : ℤ) : 𝕜 := if 0 ≤ n then c ^ n else 0

theorem hasSum_geo {𝕜 : Type} [RCLike 𝕜] {c : 𝕜} (h : ‖c‖ < 1) : HasSum (geo c) (1 - c)⁻¹ :=
  ((Nat.cast_injective (R := ℤ)).hasSum_iff (f := geo c) fun n k => if_neg fun p => k ⟨n.toNat, by omega⟩).1
    ((hasSum_geometric_of_norm_lt_one h).congr_fun (by simp [geo]))

theorem norm_geo (c : ℂ) (n : ℤ) : ‖geo c n‖ = geo ‖c‖ n := by unfold geo; split_ifs <;> simp

variable (η : Pl K → ℂˣ) (χ : Ray T A) (f : A →* ℂ)

def comp (v : Pl K) : Kˣ →* ℂ where
  toFun x := f (χ.loc v x) * (η v : ℂ) ^ ord v x
  map_one' := by simp [ord]
  map_mul' x y := by simp [ord_mul, zpow_add₀]; ring

theorem comp_apply (v x) : comp η χ f v x = f (χ.loc v x) * (η v : ℂ) ^ ord v x := rfl

theorem smooth_localComponent (v : Pl K) : IsTrivialNearOne₂ v (comp η χ f v) := by
  obtain ⟨M, M0, h⟩ := χ.smooth v
  refine ⟨v.valuation K M, by simpa using M0.ne', fun x a b => ?_⟩
  simp [comp_apply, h x (by simpa [Near] using a), (ord_eq_zero v x.ne_zero).2 b]

def coef (v : Pl K) : ℂ := if v ∈ T then 0 else f (χ.frob v) * η v

def term (Cn : Set (Pl K)) (v : Pl K) : ℤ → ℂ := if v ∈ Cn then gauss v (comp η χ f v) else geo (coef η χ f v)

theorem finprod_eq {ι M : Type} [CommMonoid M] (s : Finset ι) {g : ι → M} (h : ∀ i ∉ s, g i = 1) : ∏ᶠ i, g i = ∏ i ∈ s, g i :=
  finprod_eq_prod_of_mulSupport_subset _ fun i k => by_contra fun n => k (h i n)

theorem prod_term {Cn : Set (Pl K)} (hT : T.Finite) (hC : Cn ⊆ T) (a : Pl K →₀ ℤ) (ha : ∀ v ∈ Cn, a v = 0) (x : Kˣ) {P : ℂ}
    (hη : (∏ᶠ v, η v ^ ord v x : ℂˣ) * P = 1) : ∏ᶠ v, term η χ f Cn v ((a + dv x) v) = (a.prod fun v n => (η v : ℂ) ^ n) *
      (vol Cn * mean (fun y : UnitsAt Cn => χ.test Cn f a (x, y) * psi Cn (x / y.1)) / P) := by
  obtain ⟨C, rfl⟩ := (hT.subset hC).exists_finset_coe
  obtain ⟨s, hs⟩ : ∃ s : Finset (Pl K), ∀ v ∉ s, v ∉ C ∧ v ∉ T ∧ a v = 0 ∧ ord v x = 0 :=
    ⟨C ∪ hT.toFinset ∪ a.support ∪ (dv x).support, by simp⟩
  have le : C ⊆ s := fun v m => by_contra fun n => (hs v n).1 m
  have f0 (b : A) : f b ≠ 0 := ((Group.isUnit b).map f).ne_zero
  have hP : P⁻¹ = ∏ v ∈ s, comp η χ f v x := by
    have := χ.prod x
    rw [finprod_eq s fun v n => by simp [χ.unr, hs v n]] at this hη
    simp [inv_eq_of_mul_eq_one_left hη, comp_apply, Finset.prod_mul_distrib, ← map_prod, this]
  have split (u w : Pl K → ℂ) : ∏ v ∈ s, (if v ∈ C then u v else w v) = (∏ v ∈ s \ C, w v) * ∏ v ∈ C, u v := by
    rw [← Finset.prod_sdiff le, Finset.prod_ite_of_false (by simp), Finset.prod_ite_of_true (by simp)]
  have key (y : UnitsAt (C : Set (Pl K))) : (a.prod fun v n => (η v : ℂ) ^ n) * P⁻¹ * χ.test C f a (x, y) =
      (∏ v ∈ s \ C, geo (coef η χ f v) (ord v x + a v)) * ∏ v ∈ C, comp η χ f v (x / y) := by
    unfold Ray.test
    split_ifs with h
    · simp only [Units.mk0_val, finprod_eq_if]
      rw [finprod_eq s fun v n => by simp [hs v n], finprod_eq s fun v n => by simp [hs v n],
        finprod_eq s fun v n => by simp [hs v n], ← split, hP, a.prod_of_support_subset (s := s)
        (fun v m => by_contra fun n => by simp [hs v n] at m) _ (by simp), ← Finset.prod_div_distrib,
        ← Finset.prod_div_distrib, map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases c : v ∈ C
      · simp [c, hC c, ha v c, comp_apply, (ord_eq_zero v y.1.ne_zero).2 (y.2 v c), ord_div]; ring
      by_cases t : v ∈ T
      · have : a v = -ord v x := eq_neg_of_add_eq_zero_right ((h.2 v c).2 t)
        have z := f0 (χ.loc v x)
        have z' := zpow_ne_zero (ord v x) (η v).ne_zero
        simp [c, t, this, geo, comp_apply]
        field_simp
      · have : 0 ≤ ord v x + a v := (h.2 v c).1
        simp [c, t, this, geo, comp_apply, coef, χ.unr, mul_zpow, zpow_add₀, f0]
        ring
    · obtain ⟨v, c, k⟩ := not_forall₂.1 (not_and.1 h x.ne_zero)
      dsimp only at k
      rw [Finset.prod_eq_zero (s := s \ C) (i := v) (Finset.mem_sdiff.2 ⟨by_contra fun n => k (by simp [hs v n]), c⟩)]
      · simp
      push Not at k
      exact ite_eq_right_iff.2 fun p => by rw [coef, if_pos (k p).1, zero_zpow _ (k p).2]
  have := congrArg mean (funext fun y : UnitsAt (C : Set (Pl K)) =>
    congrArg (fun z : ℂ => z * psi (C : Set (Pl K)) (x / y.1)) (key y))
  simp only [mul_assoc, mean_const_mul] at this
  rw [finprod_eq s fun v n => by simp [term, geo, hs v n], Finset.prod_congr rfl (g := fun v =>
    if v ∈ C then gauss v (comp η χ f v) (ord v x) else geo (coef η χ f v) (ord v x + a v)) fun v _ => by
      by_cases c : v ∈ C <;> simp [term, c, ha v, add_comm], split, prod_gauss C _ (smooth_localComponent η χ f)]
  linear_combination -(vol (C : Set (Pl K)) : ℂ) * this

variable {η}

theorem norm_eta {k : ℕ} {P : K → ℂ} (hP : ∀ x, ‖P x‖ ^ 2 = |Algebra.norm ℚ x|)
    (hη : ∀ x : Kˣ, (∏ᶠ v, η v ^ ord v x : ℂˣ) * P x ^ k = 1) (v : Pl K) :
    ‖(η v : ℂ)‖ = ((v.asIdeal.absNorm : ℝ) ^ (k / 2 : ℝ))⁻¹ := by
  obtain ⟨h, x, h0, d, n⟩ := exists_pow v
  have := hη x
  simp_rw [← divisor_apply_eq_ord, d] at this
  rw [finprod_eq_single _ v fun w n => by simp [n]] at this
  have : ‖(η v : ℂ)‖ ^ h * ‖P x‖ ^ k = 1 := by simpa using congrArg norm this
  have e : ((v.asIdeal.absNorm : ℝ) ^ (k / 2 : ℝ)) ^ (2 * h) = (‖P x‖ ^ 2) ^ k := by
    rw [hP, n, pow_mul, ← Real.rpow_mul_natCast (by positivity)]; simp; ring
  refine eq_inv_of_mul_eq_one_left ((pow_eq_one_iff_of_nonneg (n := 2 * h) (by positivity) (by omega)).1 ?_)
  rw [mul_pow, e, ← one_pow 2, ← this]; ring

theorem sum_eq [Finite A] {Cn : Set (Pl K)} (hT : T.Finite) (hC : Cn ⊆ T) {k : ℕ} (hk : 3 ≤ k) {P : K → ℂ}
    (hP : ∀ x, ‖P x‖ ^ 2 = |Algebra.norm ℚ x|) (hη : ∀ x : Kˣ, (∏ᶠ v, η v ^ ord v x : ℂˣ) * P x ^ k = 1) {R}
    (hR : IsClasses Cn R) : ∃ L, HasProd (fun v : {v // v ∉ T} => (1 - f (χ.frob v) * η v)⁻¹) L ∧
      ∑ a ∈ R, (a.prod fun v n => (η v : ℂ) ^ n) * ∑' x : Kˣ ⧸ UnitsAt (Set.univ : Set (Pl K)),
        vol Cn * mean (fun y : UnitsAt Cn => χ.test Cn f a (x.out, y) * psi Cn (x.out / y.1)) / P x.out ^ k =
      L * ∏ᶠ v ∈ Cn, ∑' n, gauss v (comp η χ f v) n := by
  have k1 : (1 : ℝ) < k / 2 := by linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk]
  have f1 (b : A) : ‖f b‖ = 1 := (f.isOfFinOrder (isOfFinOrder_of_finite b)).norm_eq_one
  have lt (v) : ‖(η v : ℂ)‖ < 1 := by
    rw [norm_eta hP hη]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v) (by linarith))
  have le (v) : ‖coef η χ f v‖ ≤ ‖(η v : ℂ)‖ := by unfold coef; split_ifs <;> simp [f1]
  have lt' (v) := (le v).trans_lt (lt v)
  have sum : Summable (coef η χ f) := .of_norm_bounded ((summable_ideal K k1).comp_injective
    (i := fun v : Pl K => v.asIdeal) fun _ _ => IsDedekindDomain.HeightOneSpectrum.ext) fun v => (le v).trans_eq (norm_eta hP hη v)
  have mult {𝕜 : Type} [RCLike 𝕜] (c u : Pl K → 𝕜) (s : Summable c) (l : ∀ v, ‖c v‖ < 1) :
      ∃ L, HasProd (fun v => (1 - c v)⁻¹) L ∧ ((∀ v ∈ Cn, c v = 0) →
        HasProd (fun v => if v ∈ Cn then u v else ∑' n, geo (c v) n) (L * ∏ᶠ v ∈ Cn, u v)) := by
    obtain ⟨L, hL⟩ : Multipliable fun v => (1 - c v)⁻¹ := by
      refine (multipliable_one_add_of_summable (f := fun v => c v * (1 - c v)⁻¹)
        (s.norm.mul_tendsto_const ((s.tendsto_cofinite_zero.const_sub 1).inv₀ (by simp))).norm).congr fun v => ?_
      have : 1 - c v ≠ 0 := fun e => (l v).ne (by simp [← sub_eq_zero.1 e])
      field_simp; ring
    obtain ⟨C, rfl⟩ := (hT.subset hC).exists_finset_coe
    rw [finprod_mem_coe_finset]
    refine ⟨L, hL, fun z => (hL.mul (hasProd_subtype_iff_mulIndicator.1 (C.hasProd u))).congr_fun fun v => ?_⟩
    by_cases m : v ∈ C <;> simp [m, z v, (hasSum_geo (l v)).tsum_eq]
  have z (v) (m : v ∈ Cn) : coef η χ f v = 0 := if_pos (hC m)
  obtain ⟨L, hL, p⟩ := mult _ (fun v => ∑' n, gauss v (comp η χ f v) n) sum lt'
  obtain ⟨_, -, q⟩ := mult _ (fun v => ∑' n, ‖gauss v (comp η χ f v) n‖) sum.norm (by simpa using lt')
  obtain ⟨S, hS, hp⟩ := euler (term η χ f Cn) (fun v => by
      unfold term; split_ifs
      · exact (smooth_localComponent η χ f v).summable (norm_nonneg _) (lt v) (by simp [comp_apply, f1])
      · exact (hasSum_geo (lt' v)).summable) (hT.subset hC).toFinset (by simp +contextual [term, geo])
    ((q (by simpa using z)).multipliable.congr fun v => by unfold term; split_ifs <;> simp [norm_geo])
  refine ⟨L, ((Subtype.val_injective (p := (· ∉ T)).hasProd_iff (by simp +contextual [coef])).2 hL).congr_fun
    fun v => by simp [coef, v.2], ?_⟩
  have H := (Equiv.ofBijective _ (bij_classes hR)).hasSum_iff.2 hS
  rw [← hp.unique ((p z).congr_fun fun v => by unfold term; split_ifs <;> rfl), ← H.tsum_eq, H.summable.tsum_prod,
    ← R.tsum_subtype]
  refine tsum_congr fun a => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun x => (prod_term η χ f hT hC a (hR.prime a a.2) x.out (hη _)).symm

end ArtinSoluble.C.Zeta.HeckeSeries₂
