import Gln.ForMathlib.NumberTheory.NumberField.Valuations

noncomputable section
namespace ClassFieldTheory
open NumberField IsDedekindDomain AlgebraicNumberTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

abbrev IdealGroup (K : Type) [Field K] [NumberField K] := Multiplicative (NonzeroPrime K →₀ ℤ)

def ofPrime (v : NonzeroPrime K) : IdealGroup K := Multiplicative.ofAdd (Finsupp.single v 1)

def ord (v : NonzeroPrime K) (d : IdealGroup K) : ℤ := Multiplicative.toAdd d v

def idealLift {A : Type} [CommGroup A] (χ : NonzeroPrime K → A) : IdealGroup K →* A where
  toFun d := (Multiplicative.toAdd d).prod fun v n => χ v ^ n
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, Finsupp.prod_add_index'] <;> intros <;> simp [zpow_add]

theorem idealLift_ofPrime {A : Type} [CommGroup A] (χ : NonzeroPrime K → A) (v : NonzeroPrime K) : idealLift χ (ofPrime v) = χ v := by
  change (Multiplicative.toAdd (ofPrime v)).prod (fun w n => χ w ^ n) = χ v
  simp [ofPrime, Finsupp.prod_single_index]

theorem idealGroup_ext {d e : IdealGroup K} (h : ∀ v, ord v d = ord v e) : d = e :=
  Multiplicative.toAdd.injective (Finsupp.ext h)

theorem ord_mul (v : NonzeroPrime K) (d e : IdealGroup K) : ord v (d * e) = ord v d + ord v e := by
  simp [ord]

theorem ord_one (v : NonzeroPrime K) : ord v (1 : IdealGroup K) = 0 := by simp [ord]

theorem ord_ofPrime (v w : NonzeroPrime K) : ord v (ofPrime w) = if v = w then 1 else 0 := by
  simp [ord, ofPrime, Finsupp.single_apply, eq_comm]

theorem ord_inv (v : NonzeroPrime K) (d : IdealGroup K) : ord v d⁻¹ = -ord v d := by simp [ord]

theorem ord_pow (v : NonzeroPrime K) (d : IdealGroup K) (n : ℕ) : ord v (d ^ n) = n * ord v d := by simp [ord]

def ordHom (v : NonzeroPrime K) : IdealGroup K →* Multiplicative ℤ :=
  (Finsupp.applyAddHom v).toMultiplicative

theorem ordHom_apply (v : NonzeroPrime K) (d : IdealGroup K) : ordHom v d = Multiplicative.ofAdd (ord v d) := rfl

example {v w : NonzeroPrime K} (h : v ≠ w) : ord v (ofPrime v ^ 2 * (ofPrime w)⁻¹) = 2 := by
  simp [ord_mul, ord_pow, ord_inv, ord_ofPrime, h]

theorem ofAdd_single_eq_ofPrime_zpow (v : NonzeroPrime K) (n : ℤ) :
    (Multiplicative.ofAdd (Finsupp.single v n) : IdealGroup K) = ofPrime v ^ n := by
  apply Multiplicative.toAdd.injective
  simp [ofPrime]

theorem IdealGroup.hom_ext {A : Type} [CommGroup A] {f g : IdealGroup K →* A} (h : ∀ v, f (ofPrime v) = g (ofPrime v)) :
    f = g := by
  refine MonoidHom.ext fun d => ?_
  change f (Multiplicative.ofAdd (Multiplicative.toAdd d)) =
    g (Multiplicative.ofAdd (Multiplicative.toAdd d))
  induction Multiplicative.toAdd d using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [ofAdd_add, map_mul, map_mul, ha, hb]
  | single v n => rw [ofAdd_single_eq_ofPrime_zpow, map_zpow, map_zpow, h v]

theorem comp_idealLift {A B : Type} [CommGroup A] [CommGroup B] (f : A →* B) (χ : NonzeroPrime K → A) :
    f.comp (idealLift χ) = idealLift (f ∘ χ) :=
  IdealGroup.hom_ext fun v => by simp [idealLift_ofPrime]

theorem idealLift_ofPrime_self (d : IdealGroup K) : idealLift ofPrime d = d :=
  DFunLike.congr_fun (IdealGroup.hom_ext (f := idealLift ofPrime) (g := MonoidHom.id _) fun v => idealLift_ofPrime ofPrime v) d

theorem idealLift_congr {A : Type} [CommGroup A] (χ χ' : NonzeroPrime K → A) (d : IdealGroup K)
    (h : ∀ v, ord v d ≠ 0 → χ v = χ' v) : idealLift χ d = idealLift χ' d := by
  refine Finsupp.prod_congr fun v hv => ?_
  rw [h v (Finsupp.mem_support_iff.1 hv)]

theorem idealLift_one (d : IdealGroup K) : idealLift (fun _ => (1 : ℂˣ)) d = 1 := by
  rw [IdealGroup.hom_ext (f := idealLift (fun _ => (1 : ℂˣ))) (g := 1) (fun v => by rw [idealLift_ofPrime]; rfl)]; rfl

theorem mem_closure_ofPrime_of_ord (P : NonzeroPrime K → Prop) (d : IdealGroup K) (h : ∀ v, ord v d ≠ 0 → P v) :
    d ∈ Subgroup.closure {e : IdealGroup K | ∃ v, P v ∧ e = ofPrime v} := by
  rw [← idealLift_ofPrime_self d]
  refine Subgroup.prod_mem _ fun v hv => Subgroup.zpow_mem _ (Subgroup.subset_closure ?_) _
  exact ⟨v, h v (Finsupp.mem_support_iff.1 hv), rfl⟩

def principalIdeal (x : K) : IdealGroup K :=
  if h : {v : NonzeroPrime K | -WithZero.log (v.valuation K x) ≠ 0}.Finite then
    Multiplicative.ofAdd (Finsupp.ofSupportFinite (fun v : NonzeroPrime K => -WithZero.log (v.valuation K x)) h)
  else 1

theorem ord_principalIdeal (v : NonzeroPrime K) (x : K) : ord v (principalIdeal x) = -WithZero.log (v.valuation K x) := by
  rw [principalIdeal, dif_pos (finite_setOf_log_valuation_ne_zero x)]
  rfl

example : principalIdeal (0 : K) = (1 : IdealGroup K) := idealGroup_ext fun v => by simp [ord_principalIdeal, ord_one]

theorem valuation_eq_exp_neg_ord_principalIdeal (v : NonzeroPrime K) (x : K) (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-ord v (principalIdeal x)) := by
  rw [ord_principalIdeal, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

theorem principalIdeal_mul (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) : principalIdeal (x * y) = principalIdeal x * principalIdeal y :=
  idealGroup_ext fun v => by
    rw [ord_mul, ord_principalIdeal, ord_principalIdeal, ord_principalIdeal, map_mul,
      WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy), neg_add]

theorem principalIdeal_coe_div_coe {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0) :
    principalIdeal ((a : K) / b) = principalIdeal (a : K) / principalIdeal (b : K) := by
  rw [eq_div_iff_mul_eq', ← principalIdeal_mul _ _ (div_ne_zero (RingOfIntegers.coe_ne_zero_iff.2 ha) (RingOfIntegers.coe_ne_zero_iff.2 hb)) (RingOfIntegers.coe_ne_zero_iff.2 hb),
    div_mul_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.2 hb)]

theorem valuation_eq_one_iff_ord_principalIdeal_eq_zero (v : NonzeroPrime K) {x : K} (hx : x ≠ 0) :
    v.valuation K x = 1 ↔ ord v (principalIdeal x) = 0 := by
  rw [valuation_eq_exp_neg_ord_principalIdeal v x hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

theorem finite_setOf_valuation_ne_one (x : K) (hx : x ≠ 0) : {v : NonzeroPrime K | v.valuation K x ≠ 1}.Finite := by
  refine (Multiplicative.toAdd (principalIdeal x)).support.finite_toSet.subset fun v hv => ?_
  exact Finsupp.mem_support_iff.2 fun h => hv ((valuation_eq_one_iff_ord_principalIdeal_eq_zero v hx).2 h)

def principalIdealHom (K : Type) [Field K] [NumberField K] : Kˣ →* IdealGroup K :=
  MonoidHom.mk' (fun x => principalIdeal (x : K)) fun x y =>
    principalIdeal_mul (x : K) (y : K) x.ne_zero y.ne_zero

theorem principalIdealHom_apply (x : Kˣ) : principalIdealHom K x = principalIdeal (x : K) := rfl

def IsIntegralIdeal (d : IdealGroup K) : Prop := ∀ v, 0 ≤ ord v d

def idealAbsNorm (d : IdealGroup K) : ℝ := (Multiplicative.toAdd d).prod fun v n => primeNorm v ^ n

theorem isIntegralIdeal_ofPrime (v : NonzeroPrime K) : IsIntegralIdeal (ofPrime v) := fun w => by
  rw [ord_ofPrime]; split <;> norm_num

theorem idealAbsNorm_ofPrime (v : NonzeroPrime K) : idealAbsNorm (ofPrime v) = primeNorm v := by
  simp [idealAbsNorm, ofPrime, Finsupp.prod_single_index]

theorem idealAbsNorm_mul (d e : IdealGroup K) : idealAbsNorm (d * e) = idealAbsNorm d * idealAbsNorm e := by
  unfold idealAbsNorm
  rw [toAdd_mul, Finsupp.prod_add_index']
  · intro v; exact zpow_zero _
  · intro v a b
    exact zpow_add₀ (by linarith [two_le_primeNorm v]) a b

theorem idealAbsNorm_pos (d : IdealGroup K) : 0 < idealAbsNorm d :=
  Finset.prod_pos fun v _ => zpow_pos (by linarith [two_le_primeNorm v]) _

def ofExponents (n : NonzeroPrime K →₀ ℕ) : IdealGroup K := Multiplicative.ofAdd (n.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero)

theorem ord_ofExponents (v : NonzeroPrime K) (n : NonzeroPrime K →₀ ℕ) : ord v (ofExponents n) = n v := by simp [ord, ofExponents]

theorem ofExponents_add (a b : NonzeroPrime K →₀ ℕ) : ofExponents (a + b) = ofExponents a * ofExponents b :=
  idealGroup_ext fun v => by simp [ord_ofExponents, ord_mul]

theorem ofExponents_single (v : NonzeroPrime K) (k : ℕ) : ofExponents (Finsupp.single v k) = ofPrime v ^ k := by
  rw [ofExponents, Finsupp.mapRange_single, ofAdd_single_eq_ofPrime_zpow, zpow_natCast]

theorem ofExponents_zero : ofExponents (0 : NonzeroPrime K →₀ ℕ) = 1 := idealGroup_ext fun v => by simp [ord_ofExponents, ord_one]

def toExponents (d : IdealGroup K) : NonzeroPrime K →₀ ℕ := (Multiplicative.toAdd d).mapRange Int.toNat Int.toNat_zero

theorem isIntegralIdeal_ofExponents (f : NonzeroPrime K →₀ ℕ) : IsIntegralIdeal (ofExponents f) := fun v => by simp [ord_ofExponents]

theorem ofExponents_toExponents (d : IdealGroup K) (h : IsIntegralIdeal d) : ofExponents (toExponents d) = d :=
  idealGroup_ext fun v => by
    rw [ord_ofExponents]
    simpa [toExponents, ord] using h v

theorem toExponents_ofExponents (f : NonzeroPrime K →₀ ℕ) : toExponents (ofExponents f) = f := by
  ext v; simp [toExponents, ofExponents]

theorem idealAbsNorm_ofExponents (f : NonzeroPrime K →₀ ℕ) : idealAbsNorm (ofExponents f) = f.prod fun v n => primeNorm v ^ n := by
  rw [idealAbsNorm, ofExponents, toAdd_ofAdd, Finsupp.prod_mapRange_index fun a => zpow_zero _]
  simp

theorem coe_idealLift_ofExponents (χ : NonzeroPrime K → ℂˣ) (f : NonzeroPrime K →₀ ℕ) :
    ((idealLift χ (ofExponents f) : ℂˣ) : ℂ) = f.prod fun v n => (χ v : ℂ) ^ n := by
  change (((Multiplicative.toAdd (ofExponents f)).prod fun v n => χ v ^ n : ℂˣ) : ℂ) = _
  rw [ofExponents, toAdd_ofAdd, Finsupp.prod_mapRange_index fun a => zpow_zero _]
  simp [Finsupp.prod]

def ofIdeal (I : Ideal (𝓞 K)) : IdealGroup K := ofExponents (idealExponents I)

theorem ord_ofIdeal {I : Ideal (𝓞 K)} (hI : I ≠ 0) (v : NonzeroPrime K) :
    ord v (ofIdeal I) = (multiplicity v.asIdeal I : ℤ) := by
  rw [ofIdeal, ord_ofExponents, multiplicity_eq_idealExponents hI]

theorem ofIdeal_mul {I J : Ideal (𝓞 K)} (hI : I ≠ 0) (hJ : J ≠ 0) : ofIdeal (I * J) = ofIdeal I * ofIdeal J :=
  idealGroup_ext fun v => by
    rw [ord_mul, ord_ofIdeal hI, ord_ofIdeal hJ, ord_ofIdeal (mul_ne_zero hI hJ), multiplicity_asIdeal_mul v hI hJ, Nat.cast_add]

theorem ofIdeal_one : ofIdeal (1 : Ideal (𝓞 K)) = 1 := by
  rw [ofIdeal, show (1 : Ideal (𝓞 K)) = idealOfExponents 0 from rfl, idealExponents_idealOfExponents, ofExponents_zero]

theorem ofIdeal_asIdeal (v : NonzeroPrime K) : ofIdeal v.asIdeal = ofPrime v := by
  rw [ofIdeal, ← pow_one v.asIdeal, ← idealOfExponents_single, idealExponents_idealOfExponents, ofExponents_single, pow_one]

theorem ofIdeal_span_singleton {a : 𝓞 K} (ha : a ≠ 0) : ofIdeal (Ideal.span {a}) = principalIdeal (a : K) :=
  idealGroup_ext fun v => by rw [ofIdeal, ord_ofExponents, ord_principalIdeal, neg_log_valuation_coe_eq_idealExponents v ha]

theorem idealAbsNorm_ofIdeal {I : Ideal (𝓞 K)} (hI : I ≠ 0) : idealAbsNorm (ofIdeal I) = Ideal.absNorm I := by
  conv_rhs => rw [← idealOfExponents_idealExponents hI]
  rw [idealOfExponents, map_finsuppProd, Nat.cast_finsuppProd, ofIdeal, ofExponents, idealAbsNorm, toAdd_ofAdd,
    Finsupp.prod_mapRange_index (fun _ => zpow_zero _)]
  exact Finsupp.prod_congr fun v _ => by simp [primeNorm]

theorem principalIdeal_eq_one_iff (x : K) (hx : x ≠ 0) :
    principalIdeal x = 1 ↔ ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = x := by
  constructor
  · intro h
    have hv (v : NonzeroPrime K) : v.valuation K x = 1 := by rw [valuation_eq_one_iff_ord_principalIdeal_eq_zero v hx, h, ord_one]
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x fun v => (hv v).le
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x⁻¹
      fun v => by rw [map_inv₀, hv v, inv_one]
    have hab : a * b = 1 :=
      RingOfIntegers.coe_injective (by rw [map_mul, map_one, ha, hb, mul_inv_cancel₀ hx])
    exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, ha⟩
  · rintro ⟨u, rfl⟩
    rw [← ofIdeal_span_singleton u.ne_zero, Ideal.span_singleton_eq_top.2 u.isUnit, ← Ideal.one_eq_top, ofIdeal_one]

theorem exists_equiv_isIntegralIdeal : ∃ e : (nonZeroDivisors (Ideal (𝓞 K))) ≃ {d : IdealGroup K // IsIntegralIdeal d},
    (∀ I v, ord v (e I).1 = (multiplicity v.asIdeal I.1 : ℤ)) ∧ (∀ I J, (e (I * J)).1 = (e I).1 * (e J).1) ∧
    (∀ I, idealAbsNorm (e I).1 = Ideal.absNorm I.1) ∧
    (∀ I (a : 𝓞 K), I.1 = Ideal.span {a} → (e I).1 = principalIdeal (a : K)) := by
  refine ⟨{ toFun := fun I => ⟨ofIdeal I.1, isIntegralIdeal_ofExponents _⟩
            invFun := fun d => ⟨idealOfExponents (toExponents d.1),
              mem_nonZeroDivisors_iff_ne_zero.2 (idealOfExponents_ne_zero _)⟩
            left_inv := ?_
            right_inv := ?_ }, fun I v => ord_ofIdeal (nonZeroDivisors.coe_ne_zero I) v,
    fun I J => ofIdeal_mul (nonZeroDivisors.coe_ne_zero I) (nonZeroDivisors.coe_ne_zero J),
    fun I => idealAbsNorm_ofIdeal (nonZeroDivisors.coe_ne_zero I), ?_⟩
  · exact fun I => Subtype.ext ((congrArg idealOfExponents (toExponents_ofExponents _)).trans
      (idealOfExponents_idealExponents (nonZeroDivisors.coe_ne_zero I)))
  · exact fun d => Subtype.ext ((congrArg ofExponents (idealExponents_idealOfExponents _)).trans
      (ofExponents_toExponents d.1 d.2))
  · intro I a h
    have ha : a ≠ 0 := fun h0 => nonZeroDivisors.coe_ne_zero I (by simp [h, h0])
    change ofIdeal I.1 = _
    rw [h, ofIdeal_span_singleton ha]

theorem IsIntegralIdeal.exists_ideal (d : IdealGroup K) (hd : IsIntegralIdeal d) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ (∀ v : NonzeroPrime K, ord v d = (multiplicity v.asIdeal I : ℤ)) ∧
      idealAbsNorm d = Ideal.absNorm I ∧
      ∀ a : 𝓞 K, a ≠ 0 → (IsIntegralIdeal (principalIdeal (a : K) * d⁻¹) ↔ a ∈ I) := by
  obtain ⟨e, hord, hmul, hnm, hspan⟩ := exists_equiv_isIntegralIdeal (K := K)
  obtain ⟨I, hI⟩ := e.surjective ⟨d, hd⟩
  have hId : (e I).1 = d := by rw [hI]
  refine ⟨I.1, nonZeroDivisors.coe_ne_zero I, fun v => hId ▸ hord I v, hId ▸ hnm I, fun a ha => ?_⟩
  have hsp : Ideal.span {a} ∈ nonZeroDivisors (Ideal (𝓞 K)) :=
    mem_nonZeroDivisors_of_ne_zero (by simpa using ha)
  constructor
  · intro h
    obtain ⟨J, hJ⟩ := e.surjective ⟨_, h⟩
    have h2 : e (J * I) = e ⟨_, hsp⟩ := by
      apply Subtype.ext
      rw [hmul, hspan ⟨_, hsp⟩ a rfl, hJ, hId]
      exact inv_mul_cancel_right _ _
    have h3 : J.1 * I.1 = Ideal.span {a} := congrArg Subtype.val (e.injective h2)
    have h4 : a ∈ J.1 * I.1 := by rw [h3]; exact Ideal.mem_span_singleton_self a
    exact Ideal.mul_le_right h4
  · intro h
    obtain ⟨J, hJ⟩ : I.1 ∣ Ideal.span {a} := Ideal.dvd_iff_le.2 (by simpa using h)
    have hJ0 : J ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hJ
      exact ha (Ideal.span_singleton_eq_bot.1 hJ)
    have h2 : principalIdeal (a : K) * d⁻¹ = (e ⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩).1 := by
      rw [← hspan (I * ⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩) a (by simpa using hJ.symm), hmul, hId]
      rw [mul_comm d, mul_inv_cancel_right]
    rw [h2]
    exact (e _).2

theorem idealAbsNorm_principalIdeal_coe (a : 𝓞 K) (ha : a ≠ 0) : idealAbsNorm (principalIdeal (a : K)) = |(Algebra.norm ℚ (a : K) : ℝ)| := by
  rw [← ofIdeal_span_singleton ha, idealAbsNorm_ofIdeal (Ideal.span_singleton_eq_bot.not.2 ha),
    Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, Nat.cast_natAbs]
  simp

theorem exists_coe_eq_of_isIntegralIdeal_principalIdeal (x : K) (hx : x ≠ 0) (h : IsIntegralIdeal (principalIdeal x)) : ∃ a : 𝓞 K, (a : K) = x :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one K x fun v => by
    rw [valuation_eq_exp_neg_ord_principalIdeal v x hx, ← WithZero.exp_zero, WithZero.exp_le_exp]
    linarith [h v]

end ClassFieldTheory
