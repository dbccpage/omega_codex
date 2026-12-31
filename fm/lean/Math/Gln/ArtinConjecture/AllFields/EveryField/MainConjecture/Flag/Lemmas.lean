import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.Nagata
import Gln.ForMathlib.Compatibility.MemLp
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.MC.Flag
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
variable {p : ℕ} [hp : Fact p.Prime] {A B : Type} [CommRing A] [CommRing B]

def Der (z : A →+* B) (d : A →+ B) : Prop := ∀ a b, d (a * b) = z a * d b + z b * d a

theorem Der.one {z : A →+* B} {d} (h : Der z d) : d 1 = 0 := by simpa using h 1 1

theorem Der.pow {z : A →+* B} {d} (h : Der z d) (a) : ∀ n : ℕ, z a * d (a ^ n) = n * z (a ^ n) * d a
  | 0 => by simp [h.one]
  | n + 1 => by rw [pow_succ, h, h.pow a n, map_mul]; push_cast; ring

variable (p) in
def om (x : A) (j : ℕ) : A := (1 + x) ^ p ^ j - 1

theorem map_cyclotomicOmega (f : A →+* B) (x j) : f (om p x j) = om p (f x) j := by simp [om]
theorem om_dvd_om_of_le (x : A) {i j} (h : i ≤ j) : om p x i ∣ om p x j := dvd_pow_sub_one_of_dvd (pow_dvd_pow p h)

theorem exists_om_succ_eq_mul (x : A) (j) : ∃ c, om p x (j + 1) = om p x j * (p + om p x j * c) := by
  obtain ⟨c, e⟩ := sq_dvd_add_pow_sub_sub (om p x j) 1 p
  exact ⟨c, by simp only [om, add_sub_cancel] at e ⊢; rw [pow_succ, pow_mul]; linear_combination e⟩

theorem mk_om_eq_pow_prime_pow {Q : Ideal A} [Q.IsPrime] (h : (p : A) ∈ Q) (x j) : Ideal.Quotient.mk Q (om p x j) = Ideal.Quotient.mk Q x ^ p ^ j := by
  have : CharP (A ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp.1).2 (Ideal.Quotient.eq_zero_iff_mem.2 h)
  simp [om, add_pow_char_pow]

section
variable [IsDomain A] [IsNoetherianRing A]

theorem stable [IsIntegrallyClosed A] (p0 : (p : A) ≠ 0) {x : A} {c Φ : ℕ → A} (e : ∀ j, om p x (j + 1) = om p x j * Φ j)
    (hΦ : ∀ j, Φ j = p + om p x j * c j) (Q : Ideal A) [Q.IsPrime] (one : Q.height = 1) : ∀ᶠ j in atTop, ∃ s ∉ Q, Φ (j + 1) ∣ s * Φ j := by
  by_cases h : ∃ᶠ j in atTop, Φ j ∈ Q; swap
  · exact ((tendsto_add_atTop_nat 1).eventually (not_frequently.1 h)).mono fun j h => ⟨_, h, dvd_mul_right ..⟩
  obtain ⟨i, hi⟩ := h.exists
  obtain ⟨j, le, hj⟩ := frequently_atTop.1 h (i + 1)
  have m : om p x j ∈ Q := Q.mem_of_dvd (om_dvd_om_of_le x le) (e i ▸ Q.mul_mem_left _ hi)
  have mp : (p : A) ∈ Q := (Q.add_mem_iff_left (Q.mul_mem_right (c j) m)).1 (hΦ j ▸ hj)
  have mx : x ∈ Q := by rw [← Ideal.Quotient.eq_zero_iff_mem] at m ⊢; exact eq_zero_of_pow_eq_zero ((mk_om_eq_pow_prime_pow mp x j).symm.trans m)
  have := isDiscreteValuationRing_of_height_one Q one
  obtain ⟨ϖ, irr⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime Q)
  have inj := IsLocalization.injective (Localization.AtPrime Q) Q.primeCompl_le_nonZeroDivisors
  obtain ⟨n, a⟩ := IsDiscreteValuationRing.associated_pow_irreducible ((map_ne_zero_iff _ inj).2 p0) irr
  have d {y} (h : y ∈ Q) : ϖ ∣ algebraMap A _ y := by
    rwa [← Ideal.mem_span_singleton, ← irr.maximalIdeal_eq, IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q]
  have D (j : ℕ) : ϖ ^ j * ϖ ∣ algebraMap A _ (om p x j) := by
    induction j with
    | zero => simpa [om] using d mx
    | succ j ih => rw [e, map_mul, hΦ, map_add, map_mul, pow_succ]; exact mul_dvd_mul ih (dvd_add (d mp) ((dvd_of_mul_left_dvd ih).mul_right _))
  have as (j) (l : n ≤ j) : Associated (algebraMap A (Localization.AtPrime Q) (Φ j)) (algebraMap A _ p) := by
    obtain ⟨y, e⟩ := (mul_dvd_mul_right (a.dvd.trans (pow_dvd_pow _ l)) ϖ).trans (D j)
    convert associated_mul_unit_left (algebraMap A (Localization.AtPrime Q) p) _
      (isUnit_one_sub_self_of_mem_nonunits (ϖ * -(y * algebraMap A _ (c j))) (mul_mem_nonunits_left irr.not_isUnit)) using 1
    rw [hΦ, map_add, map_mul, e]; ring
  refine eventually_atTop.2 ⟨n, fun j l => ?_⟩
  obtain ⟨y, e⟩ := ((as (j + 1) (by omega)).trans (as j l).symm).dvd
  obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj Q.primeCompl y
  exact ⟨s, s.2, r, inj (by rw [map_mul, map_mul, e, ← h]; ring)⟩

theorem exists_cyclo_local [IsIntegrallyClosed A] [IsLocalRing A] (p0 : (p : A) ≠ 0) (Q : Ideal A) [Q.IsPrime] (mp : (p : A) ∈ Q) {x b : A}
    (nx : x ∉ Q) (mx : ¬ IsUnit x) (b0 : b ≠ 0) : ∃ P : Ideal A, P.IsPrime ∧ ∃ j, om p x j ∈ P ∧ b ∉ P := by
  by_contra! no
  obtain ⟨c, Φ, e, hΦ⟩ : ∃ c Φ : ℕ → A, (∀ j, om p x (j + 1) = om p x j * Φ j) ∧ ∀ j, Φ j = p + om p x j * c j := by
    choose c e using exists_om_succ_eq_mul (p := p) x
    exact ⟨c, _, e, fun _ => rfl⟩
  obtain ⟨j, h⟩ := ((Ideal.span {b}).finite_minimalPrimes_of_isNoetherianRing.eventually_all.2 fun P m =>
    eventually_imp_distrib_left.2 (have := m.isPrime; stable p0 e hΦ P)).exists
  have x0 := Ideal.Quotient.eq_zero_iff_mem.not.2 nx
  have E (j) : Ideal.Quotient.mk Q (Φ j) = Ideal.Quotient.mk Q x ^ (p ^ j * (p - 1)) := mul_left_cancel₀ (pow_ne_zero (p ^ j) x0) <| by
    rw [← pow_add, ← mul_one_add, Nat.add_sub_cancel' hp.1.one_le, ← pow_succ, ← mk_om_eq_pow_prime_pow mp, ← mk_om_eq_pow_prime_pow mp, e, map_mul]
  have := map_dvd (Ideal.Quotient.mk Q) <| dvd_of_height_one (a := Φ (j + 1)) (b := Φ j) (ne_zero_of_map ((E _).trans_ne (pow_ne_zero _ x0)))
    fun P pr one m => h P (Ideal.mem_minimalPrimes_of_height_le (P.span_singleton_le_iff_mem.2 (no P pr _ (e (j + 1) ▸ P.mul_mem_left _ m)))
      (by rwa [one, Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot, Ideal.span_singleton_eq_bot])) one
  rw [E, E, pow_dvd_pow_iff x0 (mt ((IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective).1 x) mx)] at this
  exact this.not_gt (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_succ hp.1.one_lt) (Nat.sub_pos_of_lt hp.1.one_lt))

theorem isDiscreteValuationRing_of_mem_nonzero_primes [IsIntegrallyClosed A] [IsLocalRing A] {b : A} (b0 : b ≠ 0) (nu : ¬ IsUnit b) (h : ∀ P : Ideal A, P.IsPrime → P ≠ ⊥ → b ∈ P) :
    IsDiscreteValuationRing A := by
  have ne : maximalIdeal A ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨b, nu, b0⟩
  obtain ⟨M, m, le⟩ := (Ideal.subset_union_prime_finite (I := maximalIdeal A) (f := id) (Ideal.span {b}).finite_minimalPrimes_of_isNoetherianRing ⊥ ⊥
    fun _ m _ _ => m.isPrime).1 fun x m => by
      have (x : A) (m : x ∈ maximalIdeal A) (x0 : x ≠ 0) : ∃ P ∈ (Ideal.span {b}).minimalPrimes, x ∈ P := by
        obtain ⟨P, k, -⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).2 m)
        have mx := P.span_singleton_le_iff_mem.1 k.1.2
        have := k.isPrime
        exact ⟨P, Ideal.mem_minimalPrimes_of_height_le (P.span_singleton_le_iff_mem.2 (h P this ((Submodule.ne_bot_iff _).2 ⟨x, mx, x0⟩)))
          ((Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ k).trans
            (by rwa [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot, Ideal.span_singleton_eq_bot])), mx⟩
      obtain rfl | x0 := eq_or_ne x 0
      · obtain ⟨P, k, -⟩ := this b nu b0; exact Set.mem_biUnion k P.zero_mem
      · obtain ⟨P, k, l⟩ := this x m x0; exact Set.mem_biUnion k l
  have : IsIntegrallyClosed A ∧ ∃! P : Ideal A, P ≠ ⊥ ∧ P.IsPrime := ⟨‹_›, maximalIdeal A, ⟨ne, inferInstance⟩, fun P k =>
    (le_maximalIdeal k.2.1).antisymm (le.trans (m.2 ⟨k.2, P.span_singleton_le_iff_mem.2 (h P k.2 k.1)⟩ ((le_maximalIdeal k.2.1).trans le)))⟩
  exact ((IsDiscreteValuationRing.TFAE A (isField_iff_maximalIdeal_eq.not.2 ne)).out 1 4).2 this
end

theorem exists_extend {V : Type} [CommRing V] [Algebra V B] [IsDomain B] [CharZero B] [IsDomain A] [Algebra B A] [Module.Finite B A]
    [FaithfulSMul B A] (d : Derivation V B B) : ∃ D, Der (.id A) D ∧ ∃ c ≠ 0, ∀ b, D (algebraMap B A b) = c * algebraMap B A (d b) := by
  obtain ⟨E, der, e⟩ : ∃ E, Der (algebraMap A (FractionRing A)) E ∧ ∀ b, E (algebraMap B A b) = algebraMap A _ (algebraMap B A (d b)) := by
    let _ := ((algebraMap B A).comp (algebraMap V B)).toAlgebra
    have : IsScalarTower V B A := .of_algebraMap_eq' rfl
    let _ := FractionRing.liftAlgebra B (FractionRing A)
    have := Algebra.FormallyEtale.of_isLocalization (Rₘ := FractionRing B) (nonZeroDivisors B)
    have := Algebra.FormallyEtale.of_isSeparable (FractionRing B) (FractionRing A)
    have := Algebra.FormallyEtale.comp B (FractionRing B) (FractionRing A)
    have h := KaehlerDifferential.isBaseChange_of_formallyEtale V B (FractionRing A)
    obtain ⟨L, e⟩ : ∃ L : Ω[FractionRing A⁄V] →ₗ[FractionRing A] FractionRing A, ∀ b, L (KaehlerDifferential.D V _ (algebraMap B _ b)) = algebraMap B _ (d b) :=
      ⟨h.lift (Algebra.linearMap B _ ∘ₗ d.liftKaehlerDifferential), fun b => by rw [← KaehlerDifferential.map_D V V, h.lift_eq]; simp⟩
    exact ⟨.mk' (fun a => L (KaehlerDifferential.D V _ (algebraMap A _ a))) (by simp), fun a b => by
      simp only [AddMonoidHom.mk'_apply, map_mul, Derivation.leibniz, map_add, map_smul, smul_eq_mul], fun b => by
      simp only [AddMonoidHom.mk'_apply, ← IsScalarTower.algebraMap_apply, e]⟩
  obtain ⟨s, top⟩ := Module.Finite.fg_top (R := B) (M := A)
  obtain ⟨c, h⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) s E
  have (a : A) : ∃ y : A, algebraMap A _ y = algebraMap A _ c * E a := by
    refine Submodule.span_induction (fun a m => (h a m).imp fun _ e => e.trans (Algebra.smul_def ..)) ⟨0, by simp⟩ ?_ ?_ (top.ge (Submodule.mem_top (x := a)))
    · rintro a b - - ⟨x, h⟩ ⟨y, k⟩; exact ⟨x + y, by simp [h, k, mul_add]⟩
    · rintro b a - ⟨x, h⟩
      exact ⟨algebraMap B A b * x + c * a * algebraMap B A (d b), by rw [Algebra.smul_def, der, e]; simp only [map_add, map_mul, h]; ring⟩
  choose D h using this
  have inj := IsFractionRing.injective A (FractionRing A)
  exact ⟨.mk' D fun a b => inj (by simp [h, mul_add]), fun a b => inj (by simp [h, der a b]; ring), c, nonZeroDivisors.coe_ne_zero c,
    fun b => inj (by simp [h, e])⟩

open Polynomial in
theorem der_minpoly {V : Type} [CommRing V] [Algebra V B] [IsDomain B] [IsIntegrallyClosed B] [CharZero B] [IsDomain A] [Algebra B A]
    [Module.Finite B A] [FaithfulSMul B A] (d : Derivation V B B) {x : A} (h : ∀ D, Der (.id A) D → D x = 0) (n) : d ((minpoly B x).coeff n) = 0 := by
  obtain ⟨D, der, c, c0, e⟩ := exists_extend (A := A) d
  have int := IsIntegral.of_finite B x
  have (f : B[X]) : ∃ g : B[X], (∀ n, g.coeff n = d (f.coeff n)) ∧ c * aeval x g = D (aeval x f) := by
    refine f.induction_on' ?_ fun n b => ⟨monomial n (d b), fun k => by simp [coeff_monomial, apply_ite d], ?_⟩
    · rintro _ _ ⟨g, a⟩ ⟨g', b⟩; exact ⟨g + g', by simp [a, b, mul_add]⟩
    · have : D (x ^ n) = 0 := by
        induction n with
        | zero => simp [der.one]
        | succ n ih => simp [pow_succ, der _ _, ih, h D der]
      simp only [aeval_monomial, der _ _, this, e, RingHom.id_apply]; ring
  obtain ⟨g, co, z⟩ := this (minpoly B x)
  rw [← co, eq_zero_of_dvd_of_degree_lt (q := g) (minpoly.isIntegrallyClosed_dvd int (by simpa [c0] using z)), coeff_zero]
  rw [degree_eq_natDegree (minpoly.ne_zero int), degree_lt_iff_coeff_zero]
  intro m l
  obtain rfl | l := l.eq_or_lt
  · rw [co, (minpoly.monic int).coeff_natDegree, d.map_one_eq_zero]
  · rw [co, coeff_eq_zero_of_natDegree_lt l, map_zero]

theorem charZero [IsDomain A] (p0 : (p : A) ≠ 0) (nu : ¬ IsUnit (p : A)) : CharZero A :=
  (CharP.exists' A).resolve_right fun ⟨q, h, _⟩ => nu ((CharP.isUnit_natCast_iff h.1).2 ((CharP.cast_eq_zero_iff A q p).not.1 p0))

theorem not_unit {Q : Ideal A} [h : Q.IsPrime] {x} (m : x ∈ Q) : ¬ IsUnit x := fun u => h.1 (Q.eq_top_of_isUnit_mem m u)

variable [IsCNL A] [Finite (ResidueField A)]

theorem of_finite [IsDomain B] {f : A →+* B} (h : f.Finite) : ∃ _ : IsCNL B, IsLocalHom f ∧ Finite (ResidueField B) := by
  have c := isCNL_of_finite_of_isDomain f h
  algebraize [f]
  have l : IsLocalHom (algebraMap A B) := ((local_hom_TFAE f).out 1 3).2 (Ideal.le_radical.trans (radical_map_maximalIdeal h.to_isIntegral).le)
  exact ⟨c, l, ResidueField.finite_of_finite (R := A) ‹_›⟩

theorem charP (nu : ¬ IsUnit (p : A)) : CharP (ResidueField A) p := (CharP.charP_iff_prime_eq_zero hp.1).2 ((residue_eq_zero_iff _).2 nu)

variable [IsDomain A]

theorem exists_der (p0 : (p : A) ≠ 0) (Q : Ideal A) [Q.IsPrime] (mp : (p : A) ∈ Q) {x : A} (nx : x ∉ Q) (mx : ¬ IsUnit x) :
    ∃ D, Der (.id A) D ∧ D x ≠ 0 := by
  by_contra! no
  have := charP (not_unit mp)
  have := charZero p0 (not_unit mp)
  obtain ⟨V, _, _, n, f, fin, inj, max, -⟩ := cohen p A
  have := f.charZero
  have := (f.comp MvPowerSeries.C).charZero
  have int : (f.comp MvPowerSeries.C).IsIntegralElem x := by
    algebraize [f]
    have := (faithfulSMul_iff_algebraMap_injective _ A).2 inj
    obtain ⟨g, e, -, mon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := MvPowerSeries.C) ((Polynomial.lifts_iff_coeff_lifts _).2 fun k =>
      ⟨_, MvPowerSeries.pderiv.ext (fun i => MvPowerSeries.pderiv_C.trans (der_minpoly _ no k).symm) (MvPowerSeries.constantCoeff_C _)⟩)
      (minpoly.monic (IsIntegral.of_finite (MvPowerSeries (Fin n) V) x))
    exact ⟨g, mon, by rw [← Polynomial.eval₂_map, e]; exact minpoly.aeval ..⟩
  let _ := (f.comp MvPowerSeries.C).toAlgebra
  refine (Ideal.comap_lt_comap_of_integral_mem_sdiff (R := V) (le_maximalIdeal_of_isPrime Q) ⟨mx, nx⟩ int).not_ge ((le_maximalIdeal_of_isPrime _).trans ?_)
  rwa [max, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]

theorem exists_cyclo (p0 : (p : A) ≠ 0) {Q Q' : Ideal A} [Q.IsPrime] [Q'.IsPrime] (le : Q ≤ Q') (mp : (p : A) ∈ Q) {x b : A}
    (nx : x ∉ Q) (mx : x ∈ Q') (b0 : b ≠ 0) : ∃ P ≤ Q', P.IsPrime ∧ ∃ j, om p x j ∈ P ∧ b ∉ P := by
  have := charP (not_unit mp)
  obtain ⟨S, _, _, f, inj, fin, -⟩ := exists_normal_splits p A 1 Polynomial.monic_one
  obtain ⟨I, J, le', _, _, rfl, rfl⟩ : ∃ I J : Ideal S, I ≤ J ∧ I.IsPrime ∧ J.IsPrime ∧ I.comap f = Q ∧ J.comap f = Q' := by
    algebraize [f]
    obtain ⟨I, -, a, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q (⊥ : Ideal S) (Ideal.comap_bot_le_of_injective _ inj)
    obtain ⟨J, l, b, e'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q' I (e.le.trans le)
    exact ⟨I, J, l, a, b, e, e'⟩
  have := isIntegrallyClosed_of_isLocalization (Localization.AtPrime J) _ J.primeCompl_le_nonZeroDivisors
  obtain ⟨⟨I', _⟩, e⟩ := (IsLocalization.AtPrime.orderIsoOfPrime (Localization.AtPrime J) J).surjective ⟨I, ‹_›, le'⟩
  obtain rfl : I'.comap (algebraMap S _) = I := congrArg Subtype.val e
  let g := (algebraMap S (Localization.AtPrime J)).comp f
  have ne {a} := (map_ne_zero_iff g (x := a) ((IsLocalization.injective (Localization.AtPrime J) J.primeCompl_le_nonZeroDivisors).comp inj)).2
  have M (a) := IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime J) J (f a)
  obtain ⟨P, _, j, m, n⟩ := exists_cyclo_local (p := p) (x := g x) (map_natCast g p ▸ ne p0) I' (map_natCast g p ▸ mp) nx ((M x).2 mx) (ne b0)
  exact ⟨P.comap g, fun a h => (M a).1 (le_maximalIdeal_of_isPrime P h), inferInstance, j, by rwa [Ideal.mem_comap, map_cyclotomicOmega], n⟩

theorem exists_point (nu : ¬ IsUnit (p : A)) {a : A} (a0 : p * a ≠ 0) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (z : A →+* O), z.Finite ∧ z (p * a) ≠ 0 := by
  obtain ⟨P, ⟨_, n⟩, max⟩ := exists_maximal_of_wellFoundedGT (fun P : Ideal A => P.IsPrime ∧ p * a ∉ P) ⟨⊥, Ideal.isPrime_bot, a0⟩
  have F := RingHom.Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := P))
  obtain ⟨_, l, _⟩ := of_finite F
  have := charP (p := p) (A := A ⧸ P) (mt (l.1 p) nu)
  obtain ⟨O, _, _, f, inj, fin, l', -⟩ := exists_normal_splits p (A ⧸ P) 1 Polynomial.monic_one
  have ne := (map_ne_zero_iff f inj).2 (Ideal.Quotient.eq_zero_iff_mem.not.2 n)
  refine ⟨O, _, _, isDiscreteValuationRing_of_mem_nonzero_primes ne (fun u => nu (isUnit_of_mul_isUnit_left (l.1 _ (l'.1 _ u)))) fun Q _ => not_imp_comm.1 fun h => ?_, _, fin.comp F, ne⟩
  have := max (y := Q.comap (f.comp (Ideal.Quotient.mk P))) ⟨inferInstance, h⟩ fun x m => by simp [Ideal.Quotient.eq_zero_iff_mem.2 m]
  algebraize [f]
  exact Ideal.eq_bot_of_comap_eq_bot (R := A ⧸ P) ((Submodule.eq_bot_iff _).2 (Ideal.Quotient.mk_surjective.forall.2 fun x m =>
    Ideal.Quotient.eq_zero_iff_mem.2 (this m)))

theorem exists_classical {l : ℕ} (𝔮 : Fin (l + 1) → Ideal A) (hq : ∀ i, (𝔮 i).IsPrime) (mono : Monotone 𝔮) (mp : (p : A) ∈ 𝔮 0)
    (X : Fin l → A) (hX : ∀ i, X i ∈ 𝔮 i.succ ∧ X i ∉ 𝔮 i.castSucc) {a : A} (a0 : p * a ≠ 0) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (z : A →+* O), z.Finite ∧ z (p * a) ≠ 0 ∧
      (∀ i, ∃ j, om p (z (X i)) j = 0) ∧ ∀ v : Fin l → O, ∃ d, Der z d ∧ ∃ c ≠ 0, ∀ k, d (X k) = c * v k := by
  induction l generalizing A with
  | zero =>
    obtain ⟨O, _, _, _, z, h, k⟩ := exists_point (not_unit mp) a0
    exact ⟨O, _, ‹_›, ‹_›, z, h, k, (·.elim0), fun _ => ⟨0, by simp [Der], 1, one_ne_zero, (·.elim0)⟩⟩
  | succ l ih =>
    obtain ⟨D, der, D0⟩ := exists_der (left_ne_zero_of_mul a0) _ mp (hX 0).2 (not_unit (hX 0).1)
    obtain ⟨P, le, _, j, m, n⟩ := exists_cyclo (left_ne_zero_of_mul a0) (mono (Fin.zero_le _)) mp (hX 0).2 (hX 0).1 (mul_ne_zero a0 D0)
    have F := RingHom.Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := P))
    obtain ⟨_, -, _⟩ := of_finite F
    have L (i : Fin (l + 1)) : P ≤ 𝔮 i.succ := le.trans (mono (Fin.succ_le_succ_iff.2 (Fin.zero_le _)))
    rw [← Ideal.Quotient.eq_zero_iff_mem] at m n
    obtain ⟨O, _, _, _, z, fin, ne, root, tan⟩ := ih (fun i => (𝔮 i.succ).map (Ideal.Quotient.mk P))
      (fun i => Ideal.isPrime_map_quotientMk_of_isPrime (L i)) (fun i j l => Ideal.map_mono (mono (Fin.succ_le_succ_iff.2 l)))
      (Ideal.mem_map_of_mem _ (mono (Fin.zero_le _) mp)) (fun i => Ideal.Quotient.mk P (X i.succ))
      (fun i => by simp only [Ideal.mem_quotient_iff_mem (L _)]; exact hX i.succ) (a := Ideal.Quotient.mk P (a * D (X 0))) (by rwa [mul_assoc] at n)
    generalize Ideal.Quotient.mk P = π at *
    simp only [map_mul, map_natCast, mul_ne_zero_iff] at ne
    refine ⟨O, _, ‹_›, ‹_›, _, fin.comp F, by simp [ne], Fin.cases ⟨j, by simp [← map_cyclotomicOmega, m]⟩ root, fun v => ?_⟩
    obtain ⟨d, h, c, c0, e⟩ := tan fun k => z (π (D (X 0))) * v k.succ - v 0 * z (π (D (X k.succ)))
    have : d (π (X 0)) = 0 := by
      rw [map_cyclotomicOmega, om, sub_eq_zero] at m
      have := h.pow (1 + π (X 0)) (p ^ j)
      rw [m] at this; simpa [h.one, ne] using this
    exact ⟨.mk' (fun a => d (π a) + c * v 0 * z (π (D a))) fun a b => by simp only [map_add]; ring, fun a b => by simp [h _ _, der _ _]; ring, _,
      mul_ne_zero c0 ne.2.2, Fin.cases (by simp only [AddMonoidHom.mk'_apply, this]; ring) fun k => by simp only [AddMonoidHom.mk'_apply, e]; ring⟩

def HasPrimeChain (P Q : PrimeSpectrum B) (n : ℕ) : Prop := ∃ s : LTSeries (PrimeSpectrum B), s.head = P ∧ s.last = Q ∧ s.length = n

variable [IsNoetherianRing B] {P Q : PrimeSpectrum B} {n l : ℕ}

theorem HasPrimeChain.le (h : HasPrimeChain P Q n) : P ≤ Q := by obtain ⟨s, rfl, rfl, -⟩ := h; exact s.head_le_last

theorem HasPrimeChain.step (h : HasPrimeChain P Q (n + 1)) {x} (m : x ∈ Q.1) : ∃ P', P < P' ∧ x ∈ P'.1 ∧ HasPrimeChain P' Q n := by
  obtain ⟨s, rfl, rfl, e⟩ := h
  obtain ⟨q, m, l, h, k⟩ := PrimeSpectrum.exist_ltSeries_mem_one_of_mem_last s m
  have : NeZero q.length := ⟨by omega⟩
  exact ⟨q 1, h ▸ q.strictMono Fin.one_pos', m, q.tail this.1, by simp, by simp [k], by simp [← l, e]⟩

theorem HasPrimeChain.many (h : HasPrimeChain P Q (n + l)) (X : Fin l → B) (m : ∀ i, X i ∈ Q.1) : ∃ P', P ≤ P' ∧ (∀ i, X i ∈ P'.1) ∧ HasPrimeChain P' Q n := by
  induction l generalizing P with
  | zero => exact ⟨P, le_rfl, (·.elim0), h⟩
  | succ l ih =>
    obtain ⟨P₁, l, a, h⟩ := h.step (m 0)
    obtain ⟨P₂, l', b, h⟩ := ih h _ (m ·.succ)
    exact ⟨P₂, l.le.trans l', Fin.cases (l' a) b, h⟩

theorem HasPrimeChain.flag (h : HasPrimeChain P Q (n + l)) (X : Fin l → B) (Y : Fin n → B) (mx : ∀ i, X i ∈ Q.1) (my : ∀ i, Y i ∈ Q.1)
    (min : ∀ P', P ≤ P' → (∀ i, X i ∈ P'.1) → (∀ i, Y i ∈ P'.1) → ¬ P' < Q) :
    ∃ q : Fin (l + 1) → PrimeSpectrum B, q 0 = P ∧ (∀ i, q i ≤ Q) ∧ ∀ i, (X i ∈ (q i.succ).1 ∧ X i ∉ (q i.castSucc).1) ∧ q i.castSucc ≤ q i.succ := by
  induction l generalizing P with
  | zero => exact ⟨fun _ => P, rfl, fun _ => h.le, (·.elim0)⟩
  | succ l ih =>
    obtain ⟨P₁, lt, a, k⟩ := h.step (mx 0)
    obtain ⟨q, rfl, le, e⟩ := ih k _ (mx ·.succ) fun P' l b => min P' (lt.le.trans l) (Fin.cases (l a) b)
    refine ⟨Fin.cons P q, rfl, Fin.cases h.le (by simpa using le), Fin.cases ⟨⟨by simpa using a, fun (m : X 0 ∈ P.1) => ?_⟩, by simpa using lt.le⟩
      fun i => by simpa using e i⟩
    rw [show n + (l + 1) = 1 + n + l by ring] at h
    obtain ⟨P₁, l₁, a, h⟩ := h.many _ (mx ·.succ)
    obtain ⟨P₂, l₂, b, h⟩ := h.many _ my
    obtain ⟨P₃, l₃, -, h⟩ := h.step (zero_mem _)
    exact min P₂ (l₁.trans l₂) (Fin.cases (l₂ (l₁ m)) fun i => l₂ (a i)) b (l₃.trans_le h.le)

end ArtinAllFields.EF.MC.Flag
