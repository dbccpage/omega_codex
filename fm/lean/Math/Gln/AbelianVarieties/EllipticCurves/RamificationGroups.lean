import Gln.AbelianVarieties.EllipticCurves.ExtensionFieldPoints

namespace Map
open Polynomial IsLocalRing
open scoped Classical
variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ]
  {w : Valuation L Γ} {B : ValuationSubring L} {ϖ : L} {σ : Gal(L/K)} {i : ℕ}

variable (w ϖ) in
def IsUnif : Prop := ϖ ≠ 0 ∧ w ϖ < 1 ∧ ∀ x ≠ 0, ∃ n : ℤ, w x = w ϖ ^ n

lemma IsUnif.pos (hϖ : IsUnif w ϖ) : 0 < w ϖ := w.pos_iff.2 hϖ.1

lemma IsUnif.lt_one_iff (hϖ : IsUnif w ϖ) {x : L} : w x < 1 ↔ w x ≤ w ϖ := by
  refine ⟨fun h => ?_, fun h => h.trans_lt hϖ.2.1⟩
  obtain rfl | h0 := eq_or_ne x 0
  · simp
  obtain ⟨n, hn⟩ := hϖ.2.2 x h0
  rw [hn, zpow_lt_one_iff_right_of_lt_one₀ hϖ.pos hϖ.2.1] at h
  simpa [hn] using zpow_le_zpow_right_of_le_one₀ hϖ.pos hϖ.2.1.le (show 1 ≤ n from h)

variable (hw : ∀ x, x ∈ B ↔ w x ≤ 1)
include hw

lemma mem_maximalIdeal_iff {b : B} : b ∈ maximalIdeal B ↔ w b < 1 := by
  obtain rfl : B = w.valuationSubring := SetLike.ext hw
  exact Valuation.mem_maximalIdeal_iff ..

lemma mem_ramGroup_zero : σ ∈ ramGroup K B 0 ↔ ∀ x, w x ≤ 1 → w (σ x - x) < 1 := by
  simp only [ramGroup, Set.mem_ofPred_eq, zero_add, pow_one, mem_maximalIdeal_iff hw, hw]
  exact forall₂_congr fun x _ => ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨⟨_, (hw _).2 h.le⟩, h, rfl⟩⟩

lemma mem_ramGroup (hϖ : IsUnif w ϖ) :
    σ ∈ ramGroup K B i ↔ ∀ x, w x ≤ 1 → w (σ x - x) ≤ w ϖ ^ (i + 1) := by
  obtain rfl : B = w.valuationSubring := SetLike.ext hw
  have dvd := @(Valuation.valuationSubring.integers w).le_iff_dvd
  have e : maximalIdeal w.valuationSubring = Ideal.span {⟨ϖ, hϖ.2.1.le⟩} := Ideal.ext fun b => by
    rw [mem_maximalIdeal_iff hw, Ideal.mem_span_singleton, ← dvd, hϖ.lt_one_iff]
    rfl
  simp only [ramGroup, Set.mem_ofPred_eq, e, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← dvd, map_pow]
  exact forall₂_congr fun x _ => ⟨fun ⟨_, h, e⟩ => e ▸ h,
    fun h => ⟨⟨_, h.trans (pow_le_one' hϖ.2.1.le _)⟩, h, rfl⟩⟩

omit hw in
variable (K B i) in
noncomputable def ramSub [FiniteDimensional K L] : Subgroup Gal(L/K) :=
  let M : Submonoid Gal(L/K) :=
    { carrier := ramGroup K B i
      one_mem' := fun x _ => ⟨0, zero_mem _, by simp⟩
      mul_mem' := fun {σ τ} hσ hτ x hx => by
        obtain ⟨b, hb, e⟩ := hτ x hx
        obtain ⟨c, hc, e'⟩ := hσ (τ x) (sub_eq_iff_eq_add.1 e.symm ▸ add_mem b.2 hx)
        exact ⟨b + c, add_mem hb hc, by simp [e, e']⟩ }
  { M with
    inv_mem' := fun h => (Submonoid.powers_le (P := M)).2 h
      (mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers _))) }

lemma val_map_lt_one' (hϖ : IsUnif w ϖ) (hσ : σ ∈ ramGroup K B 0) : w (σ ϖ) < 1 := by
  simpa using w.map_add_lt ((mem_ramGroup_zero hw).1 hσ ϖ hϖ.2.1.le) hϖ.2.1

lemma ramGroup_anti (hϖ : IsUnif w ϖ) {j : ℕ} (h : i ≤ j) : ramGroup K B j ⊆ ramGroup K B i :=
  fun _ hσ => (mem_ramGroup hw hϖ).2 fun x hx => ((mem_ramGroup hw hϖ).1 hσ x hx).trans
    (pow_le_pow_right_of_le_one' hϖ.2.1.le (by omega))

variable [FiniteDimensional K L]

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [PerfectField (ResidueField R)] [Algebra R K] [IsFractionRing R K] {π : R} (hπ : Irreducible π)
  (hB : ∀ x : K, algebraMap K L x ∈ B ↔ x ∈ (algebraMap R K).range)
include hB

open IsDedekindDomain HeightOneSpectrum in
omit hw [FiniteDimensional K L] [PerfectField (ResidueField R)] in
lemma exists_prime (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S L]
    [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L] [IsFractionRing S L]
    [Algebra.IsIntegral R S] : ∃ 𝔓 : HeightOneSpectrum S,
      𝔓.asIdeal.LiesOver (maximalIdeal R) ∧ valuationSubringAtPrime L 𝔓 = B := by
  have hR (r : R) : algebraMap R L r ∈ B := by
    rw [IsScalarTower.algebraMap_apply R K L]
    exact (hB _).2 ⟨r, rfl⟩
  let : Algebra R B := ((algebraMap R L).codRestrict B hR).toAlgebra
  have : IsScalarTower R B L := .of_algebraMap_eq fun _ => rfl
  have hS (s : S) : algebraMap S L s ∈ B :=
    (IsIntegrallyClosed.isIntegral_iff.1 ((Algebra.IsIntegral.isIntegral (R := R) s).map
      (IsScalarTower.toAlgHom R S L)).tower_top).elim fun (b : B) e => e ▸ b.2
  let P := (maximalIdeal B).comap ((algebraMap S L).codRestrict B hS)
  have hP {s : S} : s ∈ P ↔ B.valuation (algebraMap S L s) < 1 := B.valuation_lt_one_iff _
  have unit {r : R} (h0 : r ≠ 0) (h : (algebraMap R L r)⁻¹ ∈ B) : IsUnit r := by
    rw [IsScalarTower.algebraMap_apply R K L, ← map_inv₀, hB] at h
    obtain ⟨s, hs⟩ := h
    exact .of_mul_eq_one s (IsFractionRing.injective R K (by simp [hs, h0]))
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have lies : P.LiesOver (maximalIdeal R) := ⟨(maximalIdeal.isMaximal R).eq_of_le
    (Ideal.IsPrime.ne_top inferInstance) fun r hr => hP.2 <| by
      rw [← IsScalarTower.algebraMap_apply]
      by_contra! h
      exact hr (unit (by rintro rfl; simp at h) (by
        rwa [← B.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_one.trans_le h)]))⟩
  have := FaithfulSMul.trans R K L
  have := FaithfulSMul.tower_bot R S L
  refine ⟨⟨P, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot
    (IsDiscreteValuationRing.not_a_field R) P⟩, lies, ValuationSubring.eq_of_le_of_ne_top _ ?_
    fun h => hπ.not_isUnit (unit hπ.ne_zero (h ▸ trivial))⟩
  rintro _ ⟨a, s, hs, rfl⟩
  have := not_lt.1 (mt hP.2 hs)
  refine mul_mem (hS a) ?_
  rwa [← B.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_one.trans_le this)]

omit hw in
theorem isDiscreteValuationRing [Algebra.IsSeparable K L] :
    ∃ _ : IsDiscreteValuationRing B, PerfectField (ResidueField B) := by
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq fun _ => rfl
  have := integralClosure.isDedekindDomain R K L
  have := integralClosure.isFractionRing_of_finite_extension (A := R) K L
  obtain ⟨𝔓, _, rfl⟩ := exists_prime hB (integralClosure R L)
  have := 𝔓.isMaximal
  let := Ideal.Quotient.field 𝔓.asIdeal
  let : Algebra (ResidueField R) (_ ⧸ 𝔓.asIdeal) := Ideal.Quotient.algebraOfLiesOver ..
  have : Algebra.IsAlgebraic (ResidueField R) (_ ⧸ 𝔓.asIdeal) :=
    inferInstanceAs (Algebra.IsAlgebraic (R ⧸ maximalIdeal R) _)
  have := Algebra.IsAlgebraic.perfectField (ResidueField R) (L := _ ⧸ 𝔓.asIdeal)
  exact ⟨IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ 𝔓.ne_bot _,
    .of_ringEquiv (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔓.asIdeal _)⟩

variable [IsGalois K L]

open IsDedekindDomain HeightOneSpectrum in
include hπ in
theorem exists_isUnif : ∃ ϖ, IsUnif w ϖ ∧
    w (algebraMap K L (algebraMap R K π)) = w ϖ ^ Nat.card (ramGroup K B 0) := by
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq fun _ => rfl
  have := integralClosure.isDedekindDomain R K L
  have := integralClosure.isFractionRing_of_finite_extension (A := R) K L
  have := IsIntegralClosure.finite R K L (integralClosure R L)
  have := Module.IsTorsionFree.trans_faithfulSMul R K L
  have := IsIntegralClosure.isTorsionFree R (A := integralClosure R L) L
  have := IsGaloisGroup.of_isFractionRing Gal(L/K) R (integralClosure R L) K L
  have : PerfectField (maximalIdeal R).ResidueField := @PerfectField.of_ringEquiv (ResidueField R) _ _ _
    (.ofBijective _ (Ideal.bijective_algebraMap_quotient_residueField _)) _
  obtain ⟨𝔓, _, e⟩ := exists_prime hB (integralClosure R L)
  have frac {x} (hx : w x ≤ 1) : ∃ a s : integralClosure R L, s ∉ 𝔓.asIdeal ∧ x = a / s := by
    obtain ⟨a, s, hs, rfl⟩ : x ∈ valuationSubringAtPrime L 𝔓 := e ▸ (hw x).2 hx
    exact ⟨a, s, hs, (div_eq_mul_inv _ _).symm⟩
  have equiv : w.IsEquiv (𝔓.valuation L) := Valuation.isEquiv_iff_val_le_one.2 fun {x} => by
    rw [← hw, ← e, valuationSubringAtPrime_eq_valuationSubring]
    rfl
  have lt {s : integralClosure R L} : w s < 1 ↔ s ∈ 𝔓.asIdeal :=
    equiv.lt_one_iff_lt_one.trans (𝔓.valuation_lt_one_iff_mem s)
  have le (s : integralClosure R L) : w s ≤ 1 :=
    equiv.le_one_iff_le_one.2 (𝔓.valuation_le_one s)
  have one {s : integralClosure R L} (h : s ∉ 𝔓.asIdeal) : w s = 1 :=
    (le s).antisymm (not_lt.1 (mt lt.1 h))
  have small {a b : integralClosure R L} (h : a ∈ 𝔓.asIdeal) : w (a * b) < 1 :=
    lt.2 (Ideal.mul_mem_right b _ h)
  have inertia : ramGroup K B 0 = 𝔓.asIdeal.inertia Gal(L/K) := Set.ext fun σ => by
    refine (mem_ramGroup_zero hw).trans ⟨fun h s => lt.1 (h s (le s)), fun h x hx => ?_⟩
    obtain ⟨a, s, hs, rfl⟩ := frac hx
    have hs' := one (s := σ • s) fun h' => hs (by simpa using sub_mem h' (h s))
    have s0 : (s : L) ≠ 0 := fun e => by simpa [e] using one hs
    have := (map_ne_zero σ).2 s0
    rw [show σ (a / s) - a / s = ((σ • a - a :) * s - (σ • s - s :) * a) / (s * (σ • s :)) by
      simp; field, map_div₀, map_mul, one hs, hs', mul_one, div_one]
    exact w.map_sub_lt (small (h a)) (small (h s))
  obtain ⟨ϖ, hϖ⟩ := 𝔓.valuation_exists_uniformizer L
  have h0 : ϖ ≠ 0 := fun e => by simpa [e] using hϖ.symm
  refine ⟨ϖ, ⟨h0, equiv.lt_one_iff_lt_one.2 (by rw [hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; simp),
    fun x hx => ⟨-WithZero.log (𝔓.valuation L x), ?_⟩⟩, ?_⟩
  · rw [← map_zpow₀, equiv.eq_iff, map_zpow₀, hϖ, ← WithZero.exp_zsmul]
    simp [WithZero.exp_log, hx]
  · have : 𝔓.asIdeal.LiesOver (IsDiscreteValuationRing.maximalIdeal R).asIdeal := ‹_›
    rw [← map_pow, equiv.eq_iff, map_pow, hϖ, inertia,
      ← valuation_liesOver L (IsDiscreteValuationRing.maximalIdeal R) 𝔓, valuation_of_algebraMap,
      intValuation_singleton _ hπ.ne_zero hπ.maximalIdeal_eq]
    exact congrArg _ ((Ideal.ramificationIdx'_eq_ramificationIdx _ _
      (IsDiscreteValuationRing.not_a_field R)).trans ((Ideal.card_inertia_eq_ramificationIdxIn
        (maximalIdeal R) _).trans (Ideal.ramificationIdxIn_eq_ramificationIdx _ _ Gal(L/K))).symm)

variable (hϖ : IsUnif w ϖ)
include hϖ

lemma val_of_fixed {t : L} (ht : t ∈ IntermediateField.fixedField (ramSub K B 0)) (h0 : t ≠ 0) :
    ∃ n : ℤ, w t = w ϖ ^ (Nat.card (ramGroup K B 0) * n) := by
  let T := IntermediateField.fixedField (ramSub K B 0)
  obtain ⟨_, _⟩ := isDiscreteValuationRing (B := B.comap (algebraMap T L)) (R := R) (K := K) hB
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (B.comap (algebraMap T L))
  obtain ⟨ϖ', hϖ', e⟩ := exists_isUnif (K := T) hw hπ
    fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨b, e⟩ => e ▸ b.2⟩
  have top : ramGroup T B 0 = Set.univ := Set.eq_univ_of_forall fun σ =>
    (IntermediateField.fixingSubgroup_fixedField (ramSub K B 0)).le
      ((T.mem_fixingSubgroup_iff (σ.restrictScalars K)).2 fun x hx => σ.commutes ⟨x, hx⟩)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ
    (x := (⟨t, ht⟩ : T)) fun e => h0 (congrArg Subtype.val e)
  have one : w (algebraMap T L u.1) = 1 := ((hw _).1 u.1.2).antisymm <| by
    have := congrArg (fun x : B.comap (algebraMap T L) => w (algebraMap T L x)) u.mul_inv
    simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
    exact this.ge.trans (mul_le_of_le_one_right' ((hw _).1 u⁻¹.1.2))
  rw [top, Nat.card_univ, IsGalois.card_aut_eq_finrank,
    IntermediateField.finrank_fixedField_eq_card,
    (hϖ.lt_one_iff.1 hϖ'.2.1).antisymm (hϖ'.lt_one_iff.1 hϖ.2.1)] at e
  replace hu := (congrArg (fun x => w (algebraMap T L x)) hu :)
  rw [Units.smul_def, Algebra.smul_def, map_mul, map_mul, map_zpow₀, map_zpow₀, e] at hu
  exact ⟨n, by rw [zpow_mul, zpow_natCast]; exact hu.trans ((congrArg (· * _) one).trans (one_mul _))⟩

variable (K B) in
noncomputable def inertiaRing : Subring L :=
  B.toSubring ⊓ (IntermediateField.fixedField (ramSub K B 0)).toSubring

omit hw hB hϖ [IsGalois K L] in
lemma map_eval₂ (hσ : σ ∈ ramGroup K B 0) (g : (inertiaRing K B)[X]) (x : L) :
    σ (g.eval₂ (Subring.subtype _) x) = g.eval₂ (Subring.subtype _) (σ x) :=
  (hom_eval₂ g _ (σ : L →+* L) x).trans (congrArg (g.eval₂ · _) (RingHom.ext fun a => a.2.2 ⟨σ, hσ⟩))

lemma val_coeff_le {p : L[X]} (hp : ∀ k, p.coeff k ∈ IntermediateField.fixedField (ramSub K B 0))
    (hd : p.degree < Nat.card (ramGroup K B 0)) (k : ℕ) :
    w (p.coeff k * ϖ ^ k) ≤ w (p.eval ϖ) ∧ (w (p.eval ϖ) ≤ 1 → w (p.coeff k) ≤ 1) := by
  have p0 := hϖ.pos
  set e := Nat.card (ramGroup K B 0)
  have val {k} (h : p.coeff k ≠ 0) : k < e ∧ ∃ n : ℤ, w (p.coeff k) = w ϖ ^ (e * n) ∧
      w (p.coeff k * ϖ ^ k) = w ϖ ^ (e * n + k) := by
    obtain ⟨n, hn⟩ := val_of_fixed hw hB hϖ (hp k) h
    exact ⟨by exact_mod_cast (le_degree_of_ne_zero h).trans_lt hd, n, hn, by
      rw [map_mul, hn, zpow_add₀ p0.ne', map_pow, zpow_natCast]⟩
  rcases eq_or_ne (p.coeff k) 0 with h | h
  · simp [h]
  have le : w (p.coeff k * ϖ ^ k) ≤ w (p.eval ϖ) := by
    obtain ⟨j, hj, max⟩ := p.support.exists_max_image (fun k => w (p.coeff k * ϖ ^ k))
      ⟨k, mem_support_iff.2 h⟩
    rw [eval_eq_sum, sum_def, w.map_sum_eq_of_lt hj fun i hi => ?_]
    · exact max k (mem_support_iff.2 h)
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hi
    refine (max i hi.1).lt_of_ne fun e => hi.2 ?_
    obtain ⟨i₁, a, -, ha⟩ := val (mem_support_iff.1 hi.1)
    obtain ⟨j₁, b, -, hb⟩ := val (mem_support_iff.1 hj)
    rw [ha, hb, zpow_right_inj₀ p0 hϖ.2.1.ne] at e
    obtain rfl : a = b := by nlinarith
    omega
  refine ⟨le, fun hm => ?_⟩
  obtain ⟨k₁, a, ha, ha'⟩ := val h
  have := le.trans hm
  rw [ha', zpow_le_one_iff_right_of_lt_one₀ p0 hϖ.2.1] at this
  rw [ha, zpow_le_one_iff_right_of_lt_one₀ p0 hϖ.2.1]
  exact mul_nonneg (by positivity) (by nlinarith)

lemma exists_eval_eq {u : L} (hu : w u ≤ 1) :
    ∃ g : (inertiaRing K B)[X], g.eval₂ (Subring.subtype _) ϖ = u := by
  let T := IntermediateField.fixedField (ramSub K B 0)
  have int : IsIntegral T ϖ := Algebra.IsIntegral.isIntegral ϖ
  have key {p : T[X]} (hp : p.degree < Module.finrank T L) := val_coeff_le hw hB hϖ
    (p := p.map (algebraMap T L)) (by simp) (by
      rwa [degree_map, ← show Module.finrank T L = Nat.card (ramGroup K B 0) from
        IntermediateField.finrank_fixedField_eq_card _])
  have deg : (minpoly T ϖ).degree = Module.finrank T L := (minpoly.degree_le ϖ).antisymm <|
    not_lt.1 fun h => by simpa [minpoly.monic int, hϖ.1] using (key h (minpoly T ϖ).natDegree).1
  obtain ⟨q, rfl⟩ := Algebra.adjoin_mem_exists_aeval T ϖ (a := u) <| by
    simp [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic int.isAlgebraic,
      (Field.primitive_element_iff_minpoly_degree_eq T ϖ).2 deg]
  obtain ⟨g, hg⟩ := (mem_lifts _).1 <| (lifts_iff_coeff_lifts (f := (inertiaRing K B).subtype) _).2
    fun k => ⟨⟨_, (hw _).2 ((key (deg ▸ degree_modByMonic_lt q (minpoly.monic int)) k).2
      (by simpa using hu)), by simp⟩, rfl⟩
  exact ⟨g, by rw [eval₂_eq_eval_map, hg, ← minpoly.aeval_modByMonic_minpoly]; exact eval_map_algebraMap ..⟩

omit hB [IsGalois K L] in
lemma exists_map_eq_prod [Fintype (ramSub K B 0)] : ∃ F : (inertiaRing K B)[X],
    F.map (Subring.subtype _) = ∏ σ : ramSub K B 0, (X - C (σ.1 ϖ)) := by
  refine (mem_lifts _).1 <| (lifts_iff_coeff_lifts _).2 fun k => ⟨⟨_, ?_, fun τ =>
    (coeff_map (τ.1 : L →+* L) k).symm.trans (congrArg (coeff · k) ?_)⟩, rfl⟩
  · have := (coeff (∏ σ : ramSub K B 0,
      (X - C (⟨σ.1 ϖ, (hw _).2 (val_map_lt_one' hw hϖ σ.2).le⟩ : B))) k).2
    rw [← B.coe_subtype, ← coeff_map, Polynomial.map_prod] at this
    simp only [Polynomial.map_sub, map_X, map_C] at this
    exact this
  · refine Eq.trans ?_ ((Equiv.mulLeft τ).bijective.prod_comp fun σ => X - C (σ.1 ϖ))
    exact (Polynomial.map_prod ..).trans (by simp)

theorem mem_ramGroup_iff (hσ : σ ∈ ramGroup K B 0) :
    σ ∈ ramGroup K B i ↔ w (σ ϖ - ϖ) ≤ w ϖ ^ (i + 1) := by
  refine (mem_ramGroup hw hϖ).trans ⟨fun h => h _ hϖ.2.1.le, fun h x hx => le_trans ?_ h⟩
  obtain ⟨g, rfl⟩ := exists_eval_eq hw hB hϖ hx
  obtain ⟨c, hc⟩ := sub_dvd_eval_sub (⟨σ ϖ, (hw _).2 (val_map_lt_one' hw hϖ hσ).le⟩ : B)
    ⟨ϖ, (hw _).2 hϖ.2.1.le⟩ (g.map ((inertiaRing K B).subtype.codRestrict B fun a => a.2.1))
  have := congr(w (B.subtype $hc))
  rw [map_mul, map_mul, map_sub, eval_map, eval_map, hom_eval₂, hom_eval₂] at this
  exact map_eval₂ hσ g ϖ ▸ this.trans_le (mul_le_of_le_one_right' ((hw _).1 c.2))

end Map
