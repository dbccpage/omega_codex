import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TestFunctions

noncomputable section
namespace ArtinSoluble.C.Zeta.HeckeSeries₂
open NumberField IsDedekindDomain WithZero
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] (v : Pl K)

theorem val_eq {x : K} (h : x ≠ 0) : v.valuation K x = exp (-ord v x) := by
  rw [ord, neg_neg, exp_log (by simpa using h)]

theorem ord_eq_zero {x : K} (h : x ≠ 0) : ord v x = 0 ↔ v.valuation K x = 1 := by
  simp [val_eq v h]

theorem ord_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : ord v (x * y) = ord v x + ord v y := by
  rw [ord, map_mul, val_eq v hx, val_eq v hy, ← exp_add, log_exp]; ring

theorem ord_inv (x : K) : ord v x⁻¹ = -ord v x := by simp [ord]

theorem ord_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : ord v (x / y) = ord v x - ord v y := by
  rw [div_eq_mul_inv, ord_mul v hx (inv_ne_zero hy), ord_inv]; ring

theorem ord_surj : Function.Surjective fun x : Kˣ => ord v x := fun n => by
  obtain ⟨x, hx⟩ := v.valuation_surjective K (exp (-n))
  exact ⟨Units.mk0 x (by rintro rfl; exact exp_ne_zero (hx.symm.trans (map_zero _))), by simp [ord, hx]⟩

theorem mk_eq {V : Set (Pl K)} {x y : Kˣ} : (x : Kˣ ⧸ UnitsAt V) = y ↔ ∀ v ∈ V, ord v x = ord v y := by
  rw [QuotientGroup.eq]
  refine forall₂_congr fun v _ => ?_
  rw [← ord_eq_zero v (Units.ne_zero _), Units.val_mul, ord_mul v (Units.ne_zero _) (Units.ne_zero _),
    Units.val_inv_eq_inv_val, ord_inv]
  omega

theorem val_int (x : 𝓞 K) : v.valuation K (x : K) ≤ 1 := v.valuation_le_one x

theorem val_nat (n : ℕ) : v.valuation K (n : K) ≤ 1 := by simpa using val_int v n

theorem finite_ord {x : K} (h : x ≠ 0) : {v : Pl K | ord v x ≠ 0}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 K) x).union (HeightOneSpectrum.Support.finite (𝓞 K) x⁻¹)).subset
    fun v hv => ?_
  rcases lt_or_gt_of_ne (mt (ord_eq_zero v h).2 hv) with a | a
  · right
    show 1 < v.valuation K x⁻¹
    rwa [map_inv₀, one_lt_inv₀ (by simpa [zero_lt_iff] using h)]
  · exact .inl a

theorem chinese_remainder_valuation {c : K} (hc : c ≠ 0) (x : Pl K → 𝓞 K) :
    ∃ y : 𝓞 K, ∀ v : Pl K, v.valuation K ((y : K) - x v) ≤ v.valuation K c := by
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := (finite_ord hc).toFinset) (fun v => v.asIdeal)
    (fun v => (ord v c).toNat) (fun v _ => v.prime) (fun v _ w _ h e => h (HeightOneSpectrum.ext e)) fun v => x v
  refine ⟨y, fun v => ?_⟩
  by_cases h : ord v c = 0
  · rw [(ord_eq_zero v hc).1 h]; simpa using val_int v (y - x v)
  · have := (v.intValuation_le_pow_iff_mem _ _).2 (hy v (by simpa using h))
    rw [← v.valuation_of_algebraMap (K := K)] at this
    refine le_trans this ?_
    rw [val_eq v hc, exp_le_exp]; omega

theorem approx {V : Set (Pl K)} (hV : V.Finite) {c : K} (hc : c ≠ 0) (x : V → K) :
    ∃ t : K, (∀ v : V, v.1.valuation K (t - x v) ≤ v.1.valuation K c) ∧ ∀ v ∉ V, v.valuation K t ≤ v.valuation K c := by
  classical
  have := hV.to_subtype
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰ x
  choose z hz using hd
  have d0 : (d.1 : K) ≠ 0 := by simp
  obtain ⟨y, hy⟩ := chinese_remainder_valuation (mul_ne_zero hc d0) fun v => if h : v ∈ V then z ⟨v, h⟩ else 0
  have key (v : Pl K) (u : K) (h : v.valuation K (y - d.1 * u) ≤ v.valuation K (c * d.1)) :
      v.valuation K (y / d.1 - u) ≤ v.valuation K c := by
    rwa [div_sub' d0, map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 d0)), ← map_mul]
  refine ⟨y / d.1, fun v => key _ _ ?_, fun v h => ?_⟩
  · have := hy v
    rwa [dif_pos v.2, show (z v : K) = d.1 * x v from hz v] at this
  · simpa using key v 0 (by simpa [h] using hy v)

theorem exists_nat_lt : ∃ n : ℕ, 0 < n ∧ v.valuation K (n : K) < 1 :=
  ⟨v.asIdeal.absNorm, Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot), by
    simpa using (v.valuation_lt_one_iff_mem (K := K) _).2 v.asIdeal.absNorm_mem⟩

theorem val_dvd {m n : ℕ} (h : m ∣ n) : v.valuation K (n : K) ≤ v.valuation K (m : K) := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, map_mul]; exact mul_le_of_le_one_right' (val_nat v k)

def dv (x : Kˣ) : Pl K →₀ ℤ := Finsupp.ofSupportFinite (fun v => ord v x) (finite_ord x.ne_zero)

@[simp] theorem divisor_apply_eq_ord (x : Kˣ) : dv x v = ord v x := rfl

open FractionalIdeal in
theorem count_span {x : K} (h : x ≠ 0) : count K v (spanSingleton (𝓞 K)⁰ x) = ord v x := by
  have int (a : 𝓞 K) (h : algebraMap (𝓞 K) K a ≠ 0) :
      count K v (spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)) = ord v (algebraMap (𝓞 K) K a) := by
    have h : a ≠ 0 := by simpa using h
    rw [← coeIdeal_span_singleton, count_coe _ _ (by simpa using h), ord, v.valuation_of_algebraMap,
      v.intValuation_if_neg h, log_exp, neg_neg]
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  obtain ⟨ha, hb⟩ := div_ne_zero_iff.1 h
  rw [ord_div v ha hb, ← int a ha, ← int b hb, eq_sub_iff_add_eq, ← count_mul _ _ (spanSingleton_ne_zero_iff.2 h)
    (spanSingleton_ne_zero_iff.2 hb), spanSingleton_mul_spanSingleton, div_mul_cancel₀ _ hb]

open FractionalIdeal in
theorem divisor_eq_iff_spanSingleton_eq_prod {x : Kˣ} {D : Pl K →₀ ℤ} :
    dv x = D ↔ spanSingleton (𝓞 K)⁰ (x : K) = D.prod fun v n => (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ n := by
  constructor
  · rintro rfl
    rw [← finprod_heightOneSpectrum_factorization' K (spanSingleton_ne_zero_iff.2 x.ne_zero)]
    simp_rw [count_span _ x.ne_zero]
    exact finprod_eq_prod_of_mulSupport_subset _ fun v h => by contrapose! h; simp_all
  · intro h
    ext v
    rw [divisor_apply_eq_ord, ← count_span v x.ne_zero, h, count_finsuppProd]

def cl (D : Pl K →₀ ℤ) : ClassGroup (𝓞 K) := D.prod fun v n => cls v ^ n

theorem cl_add (D E : Pl K →₀ ℤ) : cl (D + E) = cl D * cl E :=
  Finsupp.prod_add_index' (by simp) (by simp [zpow_add])

theorem cl_eq_one {D : Pl K →₀ ℤ} : cl D = 1 ↔ ∃ x, dv x = D := by
  obtain ⟨I, a, b⟩ : ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, cl D = ClassGroup.mk K I ∧
      (D.prod fun v n => (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ n) = I.1 :=
    ⟨D.prod fun v n => FractionalIdeal.mk0 K ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^ n,
      by simp [cl, cls, Finsupp.prod], by simp [Finsupp.prod]⟩
  simp_rw [divisor_eq_iff_spanSingleton_eq_prod, a, b, ClassGroup.mk_eq_one_iff, FractionalIdeal.isPrincipal_iff]
  exact ⟨fun ⟨x, h⟩ => ⟨Units.mk0 x (by rintro rfl; simp at h), h.symm⟩, fun ⟨x, h⟩ => ⟨x, h.symm⟩⟩

theorem bij_classes {Cn : Set (Pl K)} {R} (hR : IsClasses Cn R) :
    Function.Bijective fun z : R × (Kˣ ⧸ UnitsAt (Set.univ : Set (Pl K))) => z.1.1 + dv z.2.out := by
  constructor
  · rintro ⟨a, x⟩ ⟨b, y⟩ h
    obtain rfl : a = b := Subtype.ext <| hR.bij.injOn a.2 b.2 <| show cl a.1 = cl b.1 by
      simpa [cl_add, fun x : Kˣ => cl_eq_one.2 ⟨x, rfl⟩] using congrArg cl h
    have : (x.out : Kˣ ⧸ UnitsAt (Set.univ : Set (Pl K))) = y.out :=
      mk_eq.2 fun v _ => DFunLike.congr_fun (add_left_cancel h) v
    simpa using this
  · intro D
    obtain ⟨a, ha, e⟩ := hR.bij.surjOn (Set.mem_univ (cl D))
    obtain ⟨x, hx⟩ := (cl_eq_one (D := D - a)).1 <| mul_left_cancel (a := cl a) <| by
      rw [← cl_add, add_sub_cancel, mul_one]; exact e.symm
    have : dv (x : Kˣ ⧸ UnitsAt (Set.univ : Set (Pl K))).out = dv x :=
      Finsupp.ext fun v => mk_eq.1 (QuotientGroup.out_eq' _) v trivial
    exact ⟨(⟨a, ha⟩, x), by simp [this, hx]⟩

theorem exists_pow : ∃ (h : ℕ) (x : Kˣ), h ≠ 0 ∧ dv x = Finsupp.single v (h : ℤ) ∧
    |Algebra.norm ℚ (x : K)| = (v.asIdeal.absNorm : ℚ) ^ h := by
  obtain ⟨x, hx⟩ := (cl_eq_one (D := Finsupp.single v (orderOf (cls v) : ℤ))).1 (by simp [cl])
  refine ⟨_, x, (orderOf_pos _).ne', hx, ?_⟩
  rw [← FractionalIdeal.absNorm_span_singleton (𝓞 K), divisor_eq_iff_spanSingleton_eq_prod.1 hx]
  simp [FractionalIdeal.coeIdeal_absNorm]

end ArtinSoluble.C.Zeta.HeckeSeries₂
