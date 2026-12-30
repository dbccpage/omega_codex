import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPointImplications
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.EisensteinPolynomial
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.IntegralityCongruence
set_option autoImplicit false
open Filter Topology NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f2_22
open ArtinGalois.Fam
open DworkFamily.St (Ql Qb Zb)

variable {B : Base} {D : Datum B} {c : Coef B}

theorem pi_ind_zero (Z : Cmp D c) {A : Set ℕ} (hA : A.Finite) : Z.π (ind A) = 0 := by
  have h1 : (levelwiseAlgebraMap D c (show bS D c from fun n => if n ∈ A then 1 else 0)) = ind A := by
    funext n
    show algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (if n ∈ A then 1 else 0) = if n ∈ A then 1 else 0
    split_ifs <;> simp
  have h2 : IsLimS D c (show bS D c from fun n => if n ∈ A then 1 else 0) 0 := by
    refine isIwasawaUltralimit_of_cLim (finite_level D) (cLim_of_eventually_proj_eq (fun U => ?_) (cLim_const_seq 0))
    have : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), n ∉ A :=
      Filter.hyperfilter_le_cofinite hA.compl_mem_cofinite
    filter_upwards [this] with n hn
    congr 1
    show (0 : WeightDiamondIwasawaAlgebra D c) = liftLevelToIwasawa D c (if n ∈ A then (1 : LevelWeightDiamondAlgebra D c n) else 0)
    rw [if_neg hn]
    exact (Finset.sum_eq_zero fun e _ => (congrArg (· * _) (map_zero (inW D c))).trans (zero_mul _)).symm
  rw [← h1, Z.compat _ _ h2, map_zero]

theorem pi_congr (Z : Cmp D c) {t t' : bT D c} (h : ∀ᶠ n in cofinite, t.at n = t'.at n) : Z.π t = Z.π t' := by
  have hA : {n | t.at n ≠ t'.at n}.Finite := Filter.eventually_cofinite.1 h
  have e : t - t' = ind {n | t.at n ≠ t'.at n} * (t - t') := by
    funext n
    show t.at n - t'.at n = (ind (D := D) (c := c) {n | t.at n ≠ t'.at n}).at n * (t.at n - t'.at n)
    by_cases hn : t.at n = t'.at n
    · rw [hn, sub_self, mul_zero]
    · rw [show (ind (D := D) (c := c) {n | t.at n ≠ t'.at n}).at n = 1 from if_pos hn, one_mul]
  rw [← sub_eq_zero, ← map_sub, e, map_mul, pi_ind_zero Z hA, zero_mul]

theorem p_notMem {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w) : (B.p : 𝓞 D.K) ∉ w.asIdeal := by
  intro hp
  obtain ⟨P, hP, e⟩ := ArtinGaloisProofs.F8E_pol.exists_lies w
  haveI := hP
  have hPp : (B.p : Zb) ∈ P := by
    have : (B.p : 𝓞 D.K) ∈ P.under (𝓞 D.K) := e ▸ hp
    simpa [Ideal.under] using this
  have hm : (B.p : 𝓞 D.F) ∈ P.under (𝓞 D.F) := by simpa [Ideal.under] using hPp
  refine hw ⟨⟨P.under (𝓞 D.F), inferInstance, fun h => ?_⟩, D.hS0 _ hm, P, hP, e, rfl⟩
  rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hm
  exact B.fp.out.ne_zero hm

theorem not_dvd_absNorm {K : Type} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) (I : Ideal (𝓞 K))
    [I.IsMaximal] (hI : I ≠ ⊥) (h : (p : 𝓞 K) ∉ I) : ¬ p ∣ Ideal.absNorm I := by
  intro hd
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
  have : Finite (𝓞 K ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI
  let _ : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  have := Fintype.ofFinite (𝓞 K ⧸ I)
  obtain ⟨n, hl, hc⟩ := FiniteField.card (𝓞 K ⧸ I) (ringChar (𝓞 K ⧸ I))
  rw [Nat.card_eq_fintype_card, hc] at hd
  have e := (Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow hd)
  apply h
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, e, CharP.cast_eq_zero]

theorem q_norm {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w) : ‖((Ideal.absNorm w.asIdeal : ℕ) : Ql B.p)‖ = 1 := by
  have h := not_dvd_absNorm B.fp.out w.asIdeal w.ne_bot (p_notMem hw)
  rw [show ((Ideal.absNorm w.asIdeal : ℕ) : Ql B.p) = algebraMap ℚ_[B.p] (Ql B.p) (Ideal.absNorm w.asIdeal : ℕ) by
    rw [map_natCast], norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd B.fp.out).2 h

def qT (D : Datum B) (c : Coef B) (w : RamanujanSelberg.Pl D.K) : bT D c := ((Ideal.absNorm w.asIdeal : ℕ) : bT D c)
def inverseResidueCard (D : Datum B) (c : Coef B) (w : RamanujanSelberg.Pl D.K) : bT D c :=
  show ∀ n, AbstractLevelHeckeAlgebra D c n from fun n => Ring.inverse ((Ideal.absNorm w.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n)

theorem qT_mul_qI_eq_one {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w) : qT D c w * inverseResidueCard D c w = 1 := by
  have hq := q_norm (D := D) hw
  have hne : ((Ideal.absNorm w.asIdeal : ℕ) : Ql B.p) ≠ 0 := fun h => by simp [h] at hq
  have hu : IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : c.O) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨((Ideal.absNorm w.asIdeal : ℕ) : Ql B.p)⁻¹, ?_⟩, Subtype.ext ?_⟩
    · refine ⟨(inv_mem (natCast_mem c.Ep _) : ((Ideal.absNorm w.asIdeal : ℕ) : Ql B.p)⁻¹ ∈ c.Ep), ?_⟩
      show ((Ideal.absNorm w.asIdeal : ℕ) : Ql B.p)⁻¹ ∈ (Valued.v : Valuation (Ql B.p) NNReal).valuationSubring
      rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe, PadicAlgCl.valuation_def]
      simp [hq]
    · simpa using mul_inv_cancel₀ hne
  funext n
  show ((Ideal.absNorm w.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) * Ring.inverse _ = 1
  have := (hu.map (algebraMap c.O (WeightIwasawaAlgebra D c))).map
    ((algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)).comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)))
  simp only [map_natCast] at this
  exact Ring.mul_inverse_cancel _ this

theorem qz_eq_inverse_pow {R : Type} [CommRing R] (x : R) {i : ℕ} (hi : i ≤ D.N) :
    ringZPow x (((i * (i - 1) / 2 : ℕ) : ℤ) - ((i * B.b : ℕ) : ℤ)) = Ring.inverse x ^ (i * (D.N - i) / 2) := by
  obtain ⟨k, hk⟩ := (Nat.even_mul_pred_self i)
  have hN : D.N = 2 * B.b + 1 := B.hp
  have h1 : i * (i - 1) / 2 = k := by omega
  have h3 : i * (D.N - i) + i * (i - 1) = 2 * (i * B.b) := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · simp [h0]
    rw [← mul_add, show D.N - i + (i - 1) = 2 * B.b by omega]; ring
  unfold ringZPow
  rw [h1]
  split_ifs with h
  · have : k = i * B.b := by omega
    rw [show i * (D.N - i) / 2 = 0 by omega, show ((k : ℤ) - ((i * B.b : ℕ) : ℤ)).toNat = 0 by omega, pow_zero, pow_zero]
  · congr 1
    omega

def cT (D : Datum B) (c : Coef B) (w : RamanujanSelberg.Pl D.K) (i : ℕ) : bT D c :=
  (-1) ^ i * inverseResidueCard D c w ^ (i * (D.N - i) / 2) * heckeOperatorFamily w i

theorem levelHeckePolynomial_coeff {n : ℕ} (w : PlaceOutsideLevel D n) {i : ℕ} (hi : i ≤ D.N) : (LevelHeckePolynomial D c n w).coeff i = (cT D c w.1 i).at n := by
  rw [LevelHeckePolynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le hi)), qz_eq_inverse_pow (D := D) _ hi]
  show _ = (-1) ^ i * Ring.inverse _ ^ _ * (if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w.1 then T D c n ⟨w.1, h⟩ i else 0)
  rw [dif_pos w.2]

theorem rn_finite {w : RamanujanSelberg.Pl D.K} : {n | D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}.Finite := by
  refine Set.Subsingleton.finite fun n hn m hm => ?_
  obtain ⟨v, hv, P, hP, e1, e2⟩ := hn
  obtain ⟨v', hv', P', hP', e1', e2'⟩ := hm
  haveI : IsScalarTower (𝓞 D.F) (𝓞 D.K) Zb := IsScalarTower.of_algebraMap_eq fun z => RingOfIntegers.ext rfl
  have key : ∀ {Q : Ideal Zb} {u : RamanujanSelberg.Pl D.F}, Q.under (𝓞 D.K) = w.asIdeal → Q.under (𝓞 D.F) = u.asIdeal →
      (w.asIdeal).under (𝓞 D.F) = u.asIdeal := by
    intro Q u h1 h2
    rw [← h1, ← h2]
    exact Ideal.under_under Q
  have hv2 : v = v' := IsDedekindDomain.HeightOneSpectrum.ext ((key e1 e2).symm.trans (key e1' e2'))
  simp only [Datum.AuxiliaryPlaceSet₂] at hv hv'
  split_ifs at hv with h0
  · exact absurd hv (Set.notMem_empty _)
  split_ifs at hv' with h0'
  · exact absurd hv' (Set.notMem_empty _)
  obtain ⟨i, rfl⟩ := hv
  obtain ⟨j, rfl⟩ := hv'
  exact congrArg Prod.snd (@D.hq (i, n) (j, m) hv2)

theorem ev_good {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w) : ∀ᶠ n in cofinite, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := by
  filter_upwards [rn_finite.compl_mem_cofinite] with n hn
  rintro ⟨v, hv | hv, hov⟩
  · exact hw ⟨v, hv, hov⟩
  · exact hn ⟨v, hv, hov⟩

theorem sum_mono {R : Type} [Semiring R] (g : ℕ → R) (N i : ℕ) :
    (∑ j ∈ Finset.range (N + 1), Polynomial.monomial j (g j)).coeff i = if i ≤ N then g i else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

theorem projection_heckePolynomial_coeff (Z : Cmp D c) {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w) {i : ℕ} (hi : i ≤ D.N) :
    Z.π ((LimitHeckePolynomial₂ D c fun _ => w).coeff i) = Z.π (cT D c w i) := by
  refine pi_congr Z ?_
  filter_upwards [ev_good hw] with n hn
  refine (congrArg (fun t : bT D c => t.at n) ((sum_mono _ D.N i).trans (if_pos hi))).trans ?_
  exact (dif_pos hn).trans (levelHeckePolynomial_coeff ⟨w, hn⟩ hi)

theorem coeff_high {w : ℕ → RamanujanSelberg.Pl D.K} {i : ℕ} (hi : D.N < i) : (LimitHeckePolynomial₂ D c w).coeff i = 0 := by
  exact (sum_mono _ D.N i).trans (if_neg (not_le.2 hi))

theorem hn_coeff_eq_zero_of_lt {n : ℕ} (w : PlaceOutsideLevel D n) {i : ℕ} (hi : D.N < i) : (LevelHeckePolynomial D c n w).coeff i = 0 := by
  rw [LevelHeckePolynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq', if_neg (by simpa using hi)]

theorem pi_sysT_zero (Z : Cmp D c) {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w) : Z.π (heckeOperatorFamily w 0) = 1 := by
  rw [← map_one Z.π]
  refine pi_congr Z ?_
  filter_upwards [ev_good hw] with n hn
  exact (dif_pos hn).trans ((dif_neg (by simp)).trans (if_pos rfl))

theorem hn_map_eq_sys (Z : Cmp D c) (x : Z.A →+* Ql B.p) (f : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p) (w : PlaceOutsideLevel D 0)
    (h : ∀ j, 0 < j → j ≤ D.N → f (T D c 0 w j) = x (Z.π (heckeOperatorFamily w.1 j))) : (LevelHeckePolynomial D c 0 w).map f = Z.sys x w.1 := by
  have hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w.1 := fun ⟨v, hv, ho⟩ => w.2 ⟨v, Or.inl hv, ho⟩
  ext i
  show _ = ((((LimitHeckePolynomial₂ D c fun _ => w.1).map Z.π).map x)).coeff i
  simp only [Polynomial.coeff_map]
  rcases lt_or_ge D.N i with hi | hi
  · rw [hn_coeff_eq_zero_of_lt _ hi, coeff_high hi, map_zero, map_zero, map_zero]
  rw [projection_heckePolynomial_coeff Z hw hi, levelHeckePolynomial_coeff w hi]
  have hu := qT_mul_qI_eq_one (c := c) hw
  show f ((-1) ^ i * (Ring.inverse ((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c 0)) ^ (i * (D.N - i) / 2) * (heckeOperatorFamily w.1 i).at 0) = _
  have e0 : (heckeOperatorFamily (c := c) w.1 i).at 0 = T D c 0 w i := dif_pos w.2
  have e1 : f (Ring.inverse ((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c 0)) = x (Z.π (inverseResidueCard D c w.1)) := by
    have a := congrArg f (congrArg (fun t : bT D c => t.at 0) hu)
    have b := congrArg x (congrArg Z.π hu)
    simp only [qT, map_mul, map_natCast, map_one] at b
    change f (((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c 0) * Ring.inverse _) = f 1 at a
    rw [map_mul, map_natCast, map_one] at a
    exact mul_left_cancel₀ (left_ne_zero_of_mul (b.trans_ne one_ne_zero)) (a.trans b.symm)
  simp only [cT, map_mul, map_pow, map_neg, map_one, e0, e1]
  congr 1
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    rw [pi_sysT_zero Z hw, map_one, show T D c 0 w 0 = 1 from (dif_neg (by simp)).trans (if_pos rfl), map_one]
  · exact h i h0 hi

theorem sqrt_pow_inv (iC : Ql B.p ≃+* ℂ) {q m : ℕ} (hq : 0 < q) :
    ((q : Ql B.p)⁻¹) ^ m * iC.symm ((Real.sqrt (q : ℝ) : ℂ) ^ (2 * m)) = 1 := by
  have e : (Real.sqrt (q : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q)]; simp
  rw [pow_mul, e, map_pow, map_natCast, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hq.ne'), one_pow]

theorem prod_coeff {R : Type} [CommRing R] (s : Multiset R) : ∀ i,
    (s.map fun z => 1 - Polynomial.C z * Polynomial.X).prod.coeff i = (-1) ^ i * s.esymm i := by
  induction s using Multiset.induction with
  | empty => intro i; rcases i with _ | i <;> simp [Multiset.esymm, Polynomial.coeff_one, Multiset.powersetCard_zero_right]
  | cons z s ih =>
    intro i
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases i with _ | i
    · rw [ih, Polynomial.coeff_X_mul_zero]; simp [Multiset.esymm]
    · rw [ih, Polynomial.coeff_X_mul, ih]
      have : (z ::ₘ s).esymm (i + 1) = s.esymm (i + 1) + z * s.esymm i := by
        simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Function.comp_def, Multiset.sum_map_mul_left]
      rw [this, pow_succ]; ring

theorem esymm_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : Multiset R) (i : ℕ) :
    (s.map f).esymm i = f (s.esymm i) := by
  simp [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, Function.comp_def, map_multiset_sum, map_multiset_prod]

theorem sys_eq_hp (Z : Cmp D c) (x : Z.A →+* Ql B.p) {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w) (a : Multiset ℂ)
    (ha : a.card = D.N)
    (h : ∀ j, 0 < j → j ≤ D.N → x (Z.π (heckeOperatorFamily w j)) =
      B.iC.symm ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (D.N - j)) * a.esymm j)) : Z.sys x w = hp B a := by
  have e : hp B a = ((a.map B.iC.symm).map fun z => 1 - Polynomial.C z * Polynomial.X).prod := by
    rw [hp, Multiset.map_map]; rfl
  ext i
  rw [e, prod_coeff, show a.map B.iC.symm = a.map B.iC.symm.toRingHom from rfl, esymm_map]
  show (((LimitHeckePolynomial₂ D c fun _ => w).map Z.π).map x).coeff i = _
  simp only [Polynomial.coeff_map]
  rcases lt_or_ge D.N i with hi | hi
  · rw [coeff_high hi, map_zero, map_zero, Multiset.esymm, Multiset.powersetCard_eq_empty _ (ha ▸ hi)]
    simp
  rw [projection_heckePolynomial_coeff Z hw hi]
  simp only [cT, map_mul, map_pow, map_neg, map_one]
  rw [mul_assoc]
  congr 1
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; simp [pi_sysT_zero Z hw, Multiset.esymm]
  have hu := congrArg x (congrArg Z.π (qT_mul_qI_eq_one (c := c) hw))
  simp only [qT, map_mul, map_natCast, map_one] at hu
  have hpos : 0 < Ideal.absNorm w.asIdeal := Nat.pos_of_ne_zero fun h0' => by simp [h0'] at hu
  rw [eq_inv_of_mul_eq_one_right hu, h i h0 hi, map_mul, ← mul_assoc]
  obtain ⟨k, hk⟩ : Even (i * (D.N - i)) := by
    rcases Nat.even_or_odd i with he | he
    · exact he.mul_right _
    · refine Even.mul_left ?_ i
      rw [show D.N = 2 * B.b + 1 from B.hp, Nat.even_sub (by have : D.N = 2 * B.b + 1 := B.hp; omega)]
      simp [Nat.not_even_iff_odd.2 he]
  rw [hk, show (k + k) / 2 = k by omega, ← two_mul, RamanujanSelberg.q, sqrt_pow_inv B.iC hpos, one_mul]
  rfl

end ArtinGaloisProofs.f2_22
