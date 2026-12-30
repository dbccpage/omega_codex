import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Value
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.HeckeSeries

noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactors
open NumberField Classical WithZero Flip
open HeckeSeries₂ hiding term coef val_eq

open WeilDeligneTheory.F ClassFieldsTheory.H in
theorem hasSum_gauss {x : WeilDeligneTheory.Pt} {χ : x.Kˣ →* ℂˣ} (hχ : Continuous χ) {s : ℂ} (lt : ‖sat x χ * (x.q : ℂ) ^ (-s)‖ < 1) (q0 : (x.q : ℂ) ≠ 0) :
    HasSum (fun n : ℤ => HeckeSeries₂.gauss x.v (res x χ) n * ((x.q : ℂ) ^ (-s)) ^ n) (gam x χ s)⁻¹ := by
  rw [gam, tateEpsilonFactor, ← mul_neg, Complex.cpow_int_mul, show -(1 - s) = -1 - -s by ring, Complex.cpow_sub _ _ q0, Complex.cpow_neg_one]
  have w0 : (x.q : ℂ) ^ (-s) ≠ 0 := Complex.cpow_ne_zero_iff.2 (.inl q0)
  generalize (x.q : ℂ) ^ (-s) = w at *
  by_cases h : WeilDeligneTheory.cond x χ = 0
  swap
  · refine (congrArg (HasSum _ ·) ?_).mp (hasSum_single (-(WeilDeligneTheory.cond x χ + dif x)) fun n k => by rw [gauss_ram hχ h, if_neg k, zero_mul])
    rw [gauss_ram hχ h, zpow_neg]; simp [sat, cond_inv, h, mul_comm]
  have g (m : ℤ) : HasSum (fun n => geo (sat x χ) (n + m) * w ^ n) ((1 - sat x χ * w)⁻¹ / w ^ m) :=
    ((((Equiv.addRight m).hasSum_iff (f := geo (sat x χ * w))).2 (hasSum_geo lt)).div_const _).congr_fun fun n => by
      by_cases k : 0 ≤ n + m <;> simp [geo, k, mul_zpow, zpow_add₀ w0]; field_simp
  have c0 : sat x χ ≠ 0 := by simp [sat, h]
  have t : (WeilDeligneTheory.tate x χ (WeilDeligneTheory.psi x) (dx x))⁻¹ = (dx x).real x.O / sat x χ ^ dif x := inv_eq_of_mul_eq_one_left <| by
    rw [tate_unr hχ h (γ := SymplecticTransfer.unif x.v ^ dif x) (by rw [completion_ord_zpow, LocalCoefficients.Loc.od_uniformizer, mul_one]), ← vol_sq x,
      show (χ (SymplecticTransfer.unif x.v ^ dif x) : ℂ) = sat x χ ^ dif x by simp [sat, h]]
    field_simp
  simp only [gauss_unr hχ h, mul_assoc, sub_mul]
  refine (congrArg (HasSum _ ·) ?_).mp (((g _).sub ((g _).mul_left _)).mul_left _)
  rw [← t, show sat x χ⁻¹ = (sat x χ)⁻¹ by simp [sat, cond_inv, h]]
  simp [div_eq_mul_inv, h, zpow_add₀ w0]; ring

section
variable {K : Type} [Field K] [NumberField K] (P : Set (Pl K)) (S S' : Finset (Pl K)) (a : Pl K →₀ ℤ)

def sel (z : K × K) (v : Pl K) : K := if v ∈ P then z.2 else z.1

def un (x : K) : Kˣ := if h : x = 0 then 1 else .mk0 x h

@[simp] theorem toUnit_val₃ (x : Kˣ) : un x.1 = x := by simp [un]

theorem coe_toUnit_of_ne_zero {x : K} (h : x ≠ 0) : un x = x := by simp [un, h]

def Supp (z : K × K) : Prop := (∀ v ∉ S, v.valuation K z.1 ≤ exp (a v)) ∧ ∀ v ∈ S', v.valuation K (sel P z v) = 1

variable {P S} in
theorem exists_mod (le : P ⊆ S) {A : Type} [CommMonoid A] (r : Pl K → Kˣ →* A)
    (sm : ∀ v, ∃ γ ≠ 0, ∀ x : Kˣ, v.valuation K (x - 1) ≤ γ → v.valuation K x = 1 → r v x = 1) :
    ∃ M : ℕ, 0 < M ∧ ∀ z, Supp P S S' a z → (∀ v ∉ P, (v ∈ S → v ∈ S') → v.valuation K (M * z.1) ≤ 1) ∧
      ∀ z', (∀ v, (v ∈ S → v ∈ S') → v.valuation K (sel P z' v - sel P z v) ≤ v.valuation K M) →
        Supp P S S' a z' ∧ ∏ v ∈ S', r v (un (sel P z' v)) = ∏ v ∈ S', r v (un (sel P z v)) := by
  choose γ γ0 sm using sm
  choose m m0 hm using fun v => exists_nat_small v (γ := (γ v ⊓ 1) ⊓ (exp (a v) ⊓ exp (-a v)))
    (by simp only [← zero_lt_iff, lt_inf_iff]; simp [zero_lt_iff, γ0])
  refine ⟨∏ v ∈ S' ∪ a.support, m v, Finset.prod_pos fun v _ => m0 v, fun z h => ?_⟩
  have lt (v) (k : v ∈ S' ∪ a.support) := (val_dvd v (Finset.dvd_prod_of_mem m k)).trans_lt (hm v)
  generalize ∏ v ∈ S' ∪ a.support, m v = M at *
  simp only [lt_inf_iff] at lt
  have bd (v : Pl K) : v.valuation K M ≤ exp (a v) ∧ v.valuation K M ≤ exp (-a v) := by
    by_cases k : a v = 0
    · simp [k, val_nat]
    · exact (lt v (by simp [k])).2.imp le_of_lt le_of_lt
  refine ⟨fun v n k => ?_, fun z' k => ?_⟩
  · rw [map_mul]
    by_cases s : v ∈ S
    · exact mul_le_one' (val_nat v _) (by simpa [sel, n] using (h.2 v (k s)).le)
    · simpa [-WithZero.inv_exp, WithZero.exp_neg] using mul_le_mul' (bd v).2 (h.1 v s)
  have u (v) (s : v ∈ S') : v.valuation K (sel P z' v) = 1 :=
    (Valuation.map_eq_of_sub_lt _ (((k v fun _ => s).trans_lt (lt v (by simp [s])).1.2).trans_eq (h.2 v s).symm)).trans (h.2 v s)
  refine ⟨⟨fun v n => ?_, u⟩, Finset.prod_congr rfl fun v s => ?_⟩
  · simpa [sel, mt (@le v) n] using Valuation.map_add_le _ ((k v (absurd · n)).trans (bd v).1) (h.1 v n)
  have n := (Valuation.ne_zero_iff _).1 (ne_zero_of_eq_one (h.2 v s))
  have n' := (Valuation.ne_zero_iff _).1 (ne_zero_of_eq_one (u v s))
  rw [← div_mul_cancel (un (sel P z' v)) (un (sel P z v)), map_mul, sm v, one_mul]
  · simpa [coe_toUnit_of_ne_zero, n, n', div_sub_one, h.2 v s] using (k v fun _ => s).trans (lt v (by simp [s])).1.1.le
  · simp [coe_toUnit_of_ne_zero, n, n', h.2 v s, u v s]
end

variable {K : CharactersWithLocalConditions.Fld} [NumberField K] (η : AutomorphicRepresentationsGL.Hecke K) (P : Set (Pl K)) (S : Finset (Pl K)) (a : Pl K →₀ ℤ)

theorem smooth_localRestriction (v) : IsTrivialNearOne₂ v (rs η v) := smooth_res₂ (x := WeilDeligneTheory.ptV K v) (η.loc_cont v)

theorem abs_norm (x : Kˣ) (h : ∀ v ∉ S, ord v x.1 = 0) (s : ℂ) :
    ((|Algebra.norm ℚ x.1| : ℚ) : ℂ) ^ s = ∏ v ∈ S, ((v.asIdeal.absNorm : ℂ) ^ s) ^ ord v x.1 := by
  have e (v : Pl K) : FinitePlace.equivHeightOneSpectrum.symm v x.1 = ((v.asIdeal.absNorm : ℝ) ^ ord v x.1)⁻¹ := by
    rw [← zpow_neg, ← od_toLoc_eq_ord, ← norm_eq]; rfl
  have := FinitePlace.prod_eq_inv_abs_norm x.ne_zero
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm, finprod_congr e, finprod_eq S fun v n => by simp [h v n],
    Finset.prod_inv_distrib, Rat.cast_inv, inv_inj] at this
  rw [← Complex.ofReal_ratCast, ← this]; clear this h
  induction S using Finset.cons_induction with
  | empty => simp
  | cons v S _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), ih,
      ← Complex.cpow_int_mul, Complex.cpow_int_mul'] <;> simp [Real.pi_pos, Real.pi_nonneg]

def testElement (z : K × UnitsAt P) : ℂ :=
  if Supp P S S a (z.1, z.2.1) then (a.prod fun v n => (fr η v : ℂ) ^ n) / ∏ v ∈ S, rs η v (un (sel P (z.1, z.2.1) v)) else 0

variable {P S}

theorem isTest_heckeTestFunction (le : P ⊆ S) : IsTest P ∅ 0 (testElement η P S a) := by
  obtain ⟨M, M0, h⟩ := exists_mod S a le (rs η) (smooth_localRestriction η)
  refine ⟨M, M0, fun x y k v n => by simpa using (h _ (ite_ne_right_iff.1 k).1).1 v n id, fun x x' y y' k l => ?_, by simp⟩
  have near (v : Pl K) : v.valuation K (sel P (x, y.1) v - sel P (x', y'.1) v) ≤ v.valuation K M := by
    unfold sel; split_ifs with m; exacts [l v m, k v m]
  exact if_ctx_congr ⟨fun s => ((h _ s).2 _ fun v _ => (Valuation.map_sub_swap ..).trans_le (near v)).1,
    fun s => ((h _ s).2 _ fun v _ => near v).1⟩ (fun s => congrArg _ ((h _ s).2 _ fun v _ => near v).2) fun _ => rfl

variable {η} [IsTotallyComplex K] {κ : (K →+* ℂ) → ℤ} (al : LocalCoefficients.Alg η κ) (unr : ∀ v ∉ S, η.Unr v)
include al unr

theorem prod_embeddings_eq_prod_localRestriction (x : Kˣ) : ∏ τ : K →+* ℂ, τ x ^ κ τ = (((dv x).filter (· ∉ S)).prod fun v n => (fr η v : ℂ) ^ n) * ∏ v ∈ S, rs η v x := by
  rw [(hasProd_localRestriction al x).unique (hasProd_prod_of_ne_finset_one (s := ((dv x).filter (· ∉ S)).support ∪ S) fun v n => by
    by_cases s : v ∈ S <;> simp [s] at n; simp [rs_eq_zpow_ord_of_unramified (unr v s), n]), Finset.prod_union (Finset.disjoint_left.2 (by simp))]
  exact congrArg (· * _) (Finset.prod_congr rfl fun v n => by simp at n; simp [n.2, rs_eq_zpow_ord_of_unramified (unr v n.2)])

theorem smul_pull_testFunction_eq (g : UnitsAt P) (h : g.1 ∈ UnitsAt .univ) : (∏ τ : K →+* ℂ, τ g.1 ^ κ τ) • pull g (testElement η P S a) = testElement η P S a := by
  rw [prod_embeddings_eq_prod_localRestriction al unr, show dv g.1 = 0 from Finsupp.ext fun v => (ord_eq_zero v g.1.ne_zero).2 (h v trivial), Finsupp.filter_zero]
  funext z
  have e (v) : sel P (g.1 * z.1, (g * z.2).1.1) v = g.1 * sel P (z.1, z.2.1.1) v := by unfold sel; split_ifs <;> rfl
  have s : Supp P S S a (g.1 * z.1, (g * z.2).1.1) ↔ Supp P S S a (z.1, z.2.1.1) := by simp only [Supp, e, map_mul, h _ trivial, one_mul]
  simp only [Pi.smul_apply, pull, testElement, s, e, Finsupp.prod_zero_index, one_mul, smul_eq_mul]
  split_ifs with k
  · rw [Finset.prod_congr rfl fun v m => show rs η v (un (g.1 * sel P (z.1, z.2.1.1) v)) = rs η v g * rs η v (un (sel P (z.1, z.2.1.1) v)) by
      obtain ⟨u, e⟩ := ((Valuation.ne_zero_iff _).1 (ne_zero_of_eq_one (k.2 v m))).isUnit
      rw [← e, ← Units.val_mul, toUnit_val₃, toUnit_val₃, map_mul], Finset.prod_mul_distrib, ← mul_div_assoc, mul_div_mul_left]
    simp [Finset.prod_eq_zero_iff, localRestriction_apply]
  · simp

theorem transform_testFunction_eq_prod {P : Finset (Pl K)} (le : P ⊆ S) (ha : ∀ v ∈ S, a v = 0) (x : Kˣ) {s : Finset (Pl K)}
    (hs : ∀ v ∉ s, v ∉ S ∧ a v = 0 ∧ ord v x.1 = 0) : transform (P : Set (Pl K)) (testElement η P S a) x * ∏ τ : K →+* ℂ, τ x ^ κ τ =
      ∏ v ∈ s, if v ∈ P then gauss v (rs η v) (ord v x.1) else geo (if v ∈ S then 0 else (fr η v : ℂ)) (a v + ord v x.1) := by
  have sub : S ⊆ s := fun v m => by_contra fun n => (hs v n).1 m
  have split (u w : Pl K → ℂ) : ∏ v ∈ s, (if v ∈ P then u v else w v) = (∏ v ∈ s \ P, w v) * ∏ v ∈ P, u v := by
    rw [← Finset.prod_sdiff (le.trans sub), Finset.prod_ite_of_false (by simp), Finset.prod_ite_of_true (by simp)]
  rw [split, prod_gauss P _ (smooth_localRestriction η), transform, mul_left_comm, mul_right_comm, mul_assoc,
    (hasProd_localRestriction al x).unique (hasProd_prod_of_ne_finset_one (s := s) fun v n => by simp [rs_eq_zpow_ord_of_unramified (unr v (hs v n).1), hs v n])]
  refine congrArg _ ?_
  rw [← mean_const_mul, ← mean_const_mul]
  refine congrArg mean (funext fun y => ?_)
  have iff : Supp P S S a (x.1, y.1.1) ↔ ∀ v ∉ P, if v ∈ S then ord v x.1 = 0 else 0 ≤ a v + ord v x.1 := by
    rw [Supp, ← forall_and]
    refine forall_congr' fun v => ?_
    by_cases c : v ∈ P
    · simp [c, le c, sel, y.2 v c]
    rw [sel, if_neg (Finset.mem_coe.not.2 c), HeckeSeries₂.val_eq v x.ne_zero, exp_le_exp]
    by_cases t : v ∈ S <;> simp [c, t]; omega
  rw [← mul_assoc, ← mul_assoc, ← split, testElement]
  refine congrArg (· * _) ?_
  split_ifs with h <;> rw [iff] at h
  · rw [a.prod_of_support_subset (s := s) (fun v m => by_contra fun n => by simp [hs v n] at m) _ (by simp),
      ← Finset.prod_mulIndicator_subset _ sub, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases c : v ∈ P
    · simp [c, le c, ha v (le c), sel, div_eq_mul_inv]
    have := h v c
    split_ifs at this with t
    · simp [c, t, this, geo, sel, ha v t, localRestriction_apply]
    · simp [c, t, this, geo, rs_eq_zpow_ord_of_unramified (unr v t), zpow_add₀, mul_comm]
  · obtain ⟨v, c, k⟩ := not_forall₂.1 h
    rw [mul_zero, Finset.prod_eq_zero (i := v) (by_contra fun n => k (by simp [hs v n]))]
    split_ifs at k with t <;> simp [c, t, geo, ha, k, zero_zpow]

theorem bracket_zero_eq_sum_hecke {P : Finset (Pl K)} (le : P ⊆ S) {r : ℝ} (gen : Gen η r) {R} (hR : IsClasses (S : Set (Pl K)) R) {b : Pl K →₀ ℤ} (hb : ∀ v ∈ S, b v = 0)
    {d : ℕ} {Φ : Fin d → K →+* ℂ} {e e'} (mon : ∀ x, invMon Φ e e' x = ∏ τ : K →+* ℂ, τ x ^ κ τ) {y : R → ℂ}
    (hy : ∀ a : R, IsHecke (P : Set (Pl K)) Φ e e' (testElement η P S (b + a)) (y a)) : br η S P 0 = ∑ a, y a := by
  choose Λ diff at0 c hΛ using hy
  obtain ⟨C, hC⟩ := Finite.exists_le c
  have w0 (v : Pl K) (s : ℂ) : (v.asIdeal.absNorm : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.2 (.inl (abs_ne v))
  suffices IsEntireLGammaQuotient η S P fun s => ∑ a : R, ((b + a).prod fun v n => ((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ n) * Λ a s by simp [this.eq, at0]
  refine ⟨.fun_sum fun a _ => .fun_mul (.fun_finset_prod fun v _ =>
    (differentiable_neg.const_cpow (.inl (abs_ne v))).zpow (.inl fun _ => w0 v _)) (diff a), max C (1 - r), fun s hs => ?_⟩
  rw [max_lt_iff] at hs
  let w (v : Pl K) : ℂ := (v.asIdeal.absNorm : ℂ) ^ (-s)
  let coef (v : Pl K) : ℂ := (if v ∈ S then 0 else (fr η v : ℂ)) * w v
  let term (v : Pl K) (n : ℤ) : ℂ := if v ∈ P then gauss v (rs η v) n * w v ^ n else geo (coef v) n
  have lt (v) : ‖sa η v * w v‖ < 1 := gen.lt (by linarith)
  have out (v) (n : v ∉ S) : coef v = sa η v * w v := by simp [coef, n, sa_eq, unr, fr]
  have lt' (v) : ‖coef v‖ < 1 := by by_cases n : v ∈ S; simp [coef, n]; exact out v n ▸ lt v
  have G (v : Pl K) : HasSum (fun n : ℤ => gauss v (rs η v) n * w v ^ n) (ga η v s)⁻¹ := by
    have := hasSum_gauss (x := WeilDeligneTheory.ptV K v) (η.loc_cont v) (s := s)
    rw [ClassFieldsTheory.H.q_eq] at this
    exact this (lt v) (abs_ne v)
  have sum : Summable coef := .of_norm_bounded ((summable_ideal K (s := r + s.re) (by linarith)).comp_injective
    (i := fun v : Pl K => v.asIdeal) fun _ _ => IsDedekindDomain.HeightOneSpectrum.ext) fun v => by
      have q := one_pos.trans (one_lt_abs v)
      by_cases n : v ∈ S
      · simp [coef, n]; positivity
      · simp [coef, n, w, fr, gen.norm_loc, ord_uniformizer₂, Complex.norm_natCast_cpow_of_pos (Nat.cast_pos.1 q), Real.rpow_add q, Real.rpow_neg, mul_comm]
  have mult {𝕜 : Type} [RCLike 𝕜] (c u : Pl K → 𝕜) (s : Summable c) (l : ∀ v, ‖c v‖ < 1) (z : ∀ v ∈ P, c v = 0) :
      ∃ L, HasProd (fun v => (1 - c v)⁻¹) L ∧ HasProd (fun v => if v ∈ P then u v else ∑' n, geo (c v) n) (L * ∏ v ∈ P, u v) := by
    obtain ⟨L, hL⟩ : Multipliable fun v => (1 - c v)⁻¹ := by
      refine (multipliable_one_add_of_summable (f := fun v => c v * (1 - c v)⁻¹)
        (s.norm.mul_tendsto_const ((s.tendsto_cofinite_zero.const_sub 1).inv₀ (by simp))).norm).congr fun v => ?_
      have : 1 - c v ≠ 0 := fun e => (l v).ne (by simp [← sub_eq_zero.1 e])
      field_simp; ring
    refine ⟨L, hL, (hL.mul (hasProd_subtype_iff_mulIndicator.1 (P.hasProd u))).congr_fun fun v => ?_⟩
    by_cases m : v ∈ P <;> simp [m, z v, (hasSum_geo (l v)).tsum_eq]
  have z (v) (m : v ∈ P) : coef v = 0 := by simp [coef, le m]
  obtain ⟨L, hL, p⟩ := mult _ (fun v => (ga η v s)⁻¹) sum lt' z
  obtain ⟨_, -, q⟩ := mult _ (fun v => ∑' n, ‖term v n‖) sum.norm (by simpa using lt') (by simpa using z)
  obtain ⟨T, hT, hp⟩ := euler term (fun v => by
      unfold term; split_ifs; exacts [(G v).summable, (hasSum_geo (lt' v)).summable]) P (by simp +contextual [term, geo])
    (q.multipliable.congr fun v => by unfold term; split_ifs <;> simp [norm_geo])
  refine ⟨L, ((Subtype.val_injective (p := (· ∉ (S : Set (Pl K)))).hasProd_iff (by simp +contextual [coef])).2 hL).congr_fun
    fun v => by simp [out _ v.2, eu, w], ?_⟩
  have H := ((Equiv.ofBijective _ (bij_classes hR)).trans (Equiv.addLeft b)).hasSum_iff.2 hT
  rw [finprod_mem_coe_finset, ← hp.unique (p.congr_fun fun v => by unfold term; split_ifs; exacts [(G v).tsum_eq, rfl])]
  refine (hasSum_fintype _).unique (H.prod_fiberwise fun a => ((hΛ a s ((hC a).trans_lt hs.1)).mul_left _).congr_fun fun x => ?_)
  change ∏ᶠ v, term v ((b + (a + dv x.out)) v) = _
  have ha (v) (m : v ∈ S) : (b + a) v = 0 := by simp [hb v m, hR.prime a a.2 v m]
  rw [← add_assoc]
  generalize b + a = a, x.out = x at ha ⊢
  obtain ⟨t, ht⟩ : ∃ t : Finset (Pl K), ∀ v ∉ t, v ∉ S ∧ a v = 0 ∧ ord v x.1 = 0 := ⟨S ∪ a.support ∪ (dv x).support, by simp⟩
  rw [finprod_eq t fun v n => by simp [term, ht v n, mt (@le v), geo], mon, transform_testFunction_eq_prod a al unr le ha x ht, abs_norm t x fun v n => (ht v n).2.2,
    a.prod_of_support_subset (s := t) (fun v m => by_contra fun n => by simp [ht v n] at m) _ (by simp), ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [mul_left_comm, ← zpow_add₀ (w0 v _)]
  by_cases m : v ∈ P
  · simp [term, m, ha v (le m), w]
  · simp only [term, m, if_false, geo, coef, mul_zpow, Finsupp.add_apply, divisor_apply_eq_ord]; exact (ite_zero_mul ..).symm

end ArtinSoluble.C.Zeta.TateFactors
