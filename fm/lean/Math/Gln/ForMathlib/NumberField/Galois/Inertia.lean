import Gln.ForMathlib.Compatibility02.Zeta
import Gln.ForMathlib.NumberField.Discriminant.Different
import Gln.ForMathlib.Valuation.Inertia.Field
later_mathlib

open Module Function IsDedekindDomain NumberField

theorem Ideal.pow_smul_sub_pow_mem {M R : Type*} [Monoid M] [CommRing R]
    [MulAction M R] {I : Ideal R}
    {σ : M} {n : ℕ} (acts : ∀ x, σ • x - x ^ n ∈ I) (i : ℕ)
    (x : R) : σ ^ i • x - x ^ n ^ i ∈ I := by
  simp only [← Ideal.Quotient.eq] at acts ⊢
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_smul, acts, map_pow, ih, ← map_pow, ← pow_mul, pow_succ]

open RingOfIntegers in
theorem NumberField.ringHom_eq_of_not_dvd_discr {K C k : Type*} [Field K] [NumberField K] [Field C]
    [CharZero C] [CommRing k] {p : ℕ} [CharP k p] (ρ : 𝓞 C →+* k)
    (not_dvd : ¬ (p : ℤ) ∣ discr K) {ι ι' : K →+* C}
    (congruent : ∀ a, ρ (mapRingHom ι a) = ρ (mapRingHom ι' a)) : ι = ι' := by
  classical
  contrapose! not_dvd with distinct
  obtain ⟨γ, closed⟩ := exists_sum_mul_eq_ite (basis K) (AlgebraicClosure C)
  have diagonal (σ : K →+* C) : ∑ i, σ (basis K i) * ι (γ i) = if σ = ι then (discr K : C) else 0 :=
    let e := algebraMap C (AlgebraicClosure C)
    e.injective (by simpa [RingHom.cancel_left e.injective, apply_ite e] using closed (e.comp σ) (e.comp ι))
  have discr_eq : (discr K : 𝓞 C) =
      ∑ i, (mapRingHom ι (basis K i) - mapRingHom ι' (basis K i)) * mapRingHom ι (γ i) := by
    ext
    simp [sub_mul, diagonal, distinct.symm]
  exact (CharP.intCast_eq_zero_iff k p _).1 (by simpa [congruent] using congr(ρ $discr_eq))

theorem ValuationSubring.apply_eq_of_not_dvd_discr {K C : Type*} [Field K] [NumberField K]
    [Field C] [CharZero C] {O : ValuationSubring C} {p : ℕ} (hp : p.Prime) (lt : O.valuation p < 1)
    {σ : C →+* C} (inertial : ∀ x : 𝓞 C, O.valuation (σ x - x) < 1)
    (not_dvd : ¬ (p : ℤ) ∣ discr K) (ι : K →+* C) (a : K) : σ (ι a) = ι a := by
  have := O.charP_residueField hp lt
  let ρ := (IsLocalRing.residue O).comp <| (algebraMap (𝓞 C) C).codRestrict O fun x ↦
    O.mem_of_valuation_le_one _ (O.valuation.le_one_of_isIntegral x.2)
  have same : σ.comp ι = ι := ringHom_eq_of_not_dvd_discr ρ not_dvd fun x ↦
    O.residue_eq_iff_valuation_sub_lt_one.2 (inertial (.mapRingHom ι x))
  exact congr($same a)

namespace IsDedekindDomain.HeightOneSpectrum

variable {F K L : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Field L]
  [NumberField L] (w : HeightOneSpectrum (𝓞 L)) {G : Type*} [Group G] [MulSemiringAction G L]

theorem valuation_smul_sub_pow_lt_one {σ : G} {q : ℕ} (hσ : ∀ a : 𝓞 L, σ • a - a ^ q ∈ w.asIdeal)
    {x : L} (hx : w.valuation L x ≤ 1) : w.valuation L (σ • x - x ^ q) < 1 := by
  have integral (a : 𝓞 L) : w.valuation L (σ • (a : L) - (a : L) ^ q) < 1 :=
    (w.valuation_lt_one_iff_mem (σ • a - a ^ q)).mpr (hσ a)
  obtain ⟨a, b, hab⟩ := w.exists_primeCompl_mul_eq_of_integer x hx
  have unit : w.valuation L (b.1 : L) = 1 := w.valuation_eq_one_iff_notMem.mpr b.2
  refine (w.valuation L).map_sub_lt_one_of_map_mul_sub_mul_lt_one
    (by simpa using pow_le_one' hx q) (by simp [unit])
    (integral b) ?_
  rw [← smul_mul', ← mul_pow, hab]
  exact integral a

theorem mem_inertia_iff {σ : G} :
    σ ∈ w.asIdeal.inertia G ↔ ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ • x - x) < 1 :=
  ⟨fun hσ x hx ↦ by simpa using w.valuation_smul_sub_pow_lt_one (q := 1) (by simpa using hσ) hx,
    fun hσ a ↦ (w.valuation_lt_one_iff_mem (K := L) (σ • a - a)).mp (hσ a (w.valuation_le_one a))⟩

section InertiaField

variable [Algebra F L]

variable (F) in
def inertiaField : IntermediateField F L := .fixedField (w.asIdeal.inertia Gal(L/F))

theorem valuation_sum_inertia [Fintype (w.asIdeal.inertia G)]
    (tame : Fintype.card (w.asIdeal.inertia G) < w.residueChar)
    {u : L} (unit : w.valuation L u = 1) :
      w.valuation L (∑ σ : w.asIdeal.inertia G, σ • u) = 1 := by
  have multiple : w.valuation L (∑ _ : w.asIdeal.inertia G, u) = 1 := by
    simp [unit, w.valuation_natCast_eq_one_of_lt Fintype.card_pos tame]
  rw [← multiple]
  refine (w.valuation L).map_eq_of_sub_lt ?_
  rw [multiple, ← Finset.sum_sub_distrib]
  exact (w.valuation L).map_sum_lt one_ne_zero fun σ _ ↦ w.mem_inertia_iff.1 σ.2 u unit.le

end InertiaField

open IsCyclotomicExtension in
theorem exists_mem_inertia_apply_eq_pow {p k N : ℕ} [Fact p.Prime]
    [cyclotomic : IsCyclotomicExtension {N} ℚ L] (char_eq : w.residueChar = p)
    (hN : p ^ (k + 1) = N)
    (y : (ZMod N)ˣ) : ∃ σ ∈ w.asIdeal.inertia Gal(L/ℚ), ∀ ζ, ζ ^ N = 1 → σ ζ = ζ ^ y.val.val := by
  subst hN
  have := cyclotomic.isGalois
  have : w.asIdeal.LiesOver (.span {(p : ℤ)}) := char_eq ▸ w.liesOver_span_residueChar
  have inertia_eq : w.asIdeal.inertia Gal(L/ℚ) = ⊤ := by
    rw [← Subgroup.card_eq_iff_eq_top, Ideal.card_inertia_eq_ramificationIdxIn (.span {(p : ℤ)}),
      Rat.ramificationIdxIn_eq_of_prime_pow p k L,
      Nat.card_congr (Rat.galEquivZMod (p ^ (k + 1)) L).toEquiv]
    simp [Nat.totient_prime_pow_succ Fact.out]
  obtain ⟨σ, rfl⟩ := (Rat.galEquivZMod _ L).surjective y
  exact ⟨σ, inertia_eq.ge trivial, fun _ ↦ Rat.galEquivZMod_apply_of_pow_eq _ L σ⟩

variable [Algebra K L]

section Above

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  {O : ValuationSubring Ω} (hO : O.comap (algebraMap L Ω) = (w.valuation L).valuationSubring)
include hO

theorem ramificationIdx_eq_one_of_valuation_eq
    (values : ∀ y, ∃ a, O.valuation (algebraMap L Ω y) = O.valuation (algebraMap K Ω a)) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  obtain ⟨π, -, uniformiser⟩ := w.exists_ord_eq L 1
  obtain ⟨a, value⟩ := values π
  rw [IsScalarTower.algebraMap_apply K L Ω] at value
  have same : w.valuation L π = w.valuation L (algebraMap K L a) :=
    (isEquiv_of_comap_eq hO).eq_iff.1 value
  have multiple : w.asIdeal.ramificationIdx (𝓞 K) * (w.under (𝓞 K)).ord a = 1 := by
    rw [← w.ord_algebraMap, ← uniformiser]
    exact congr(-WithZero.log $same).symm
  exact mod_cast Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg _) multiple

end Above

theorem ramificationIdx_under_eq_one_of_inertia_fixes [Algebra F K] [Algebra F L]
    [IsScalarTower F K L] [IsGalois F L]
    (fixes : ∀ σ ∈ w.asIdeal.inertia Gal(L/F), ∀ x : K, σ (algebraMap K L x) = algebraMap K L x) :
    (w.under (𝓞 K)).asIdeal.ramificationIdx (𝓞 F) = 1 := by
  have := IsGalois.tower_top_of_isGalois F K L
  let ι (σ : w.asIdeal.inertia Gal(L/F)) : w.asIdeal.inertia Gal(L/K) :=
    ⟨{ σ.1 with commutes' := fixes σ σ.2 }, σ.2⟩
  have le : Nat.card (w.asIdeal.inertia Gal(L/F)) ≤ Nat.card (w.asIdeal.inertia Gal(L/K)) :=
    Nat.card_le_card_of_injective ι fun σ τ eq ↦ Subtype.ext (AlgEquiv.ext fun x ↦ congr($eq.1 x))
  rw [card_inertia, card_inertia, Ideal.ramificationIdx_tower (w.asIdeal.under (𝓞 K))] at le
  exact le_antisymm (le_of_mul_le_mul_right (by simpa using le) (Ideal.ramificationIdx_pos ..))
    (Ideal.ramificationIdx_pos ..)

theorem ramificationIdx_eq_one_of_inertia_fixes {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra L Ω]
    [IsScalarTower K L Ω] {O : ValuationSubring Ω}
    (hO : O.comap (algebraMap L Ω) = (w.valuation L).valuationSubring) [IsGalois K Ω] {T : Set L}
    (hT : IntermediateField.adjoin K T = ⊤)
    (fixes : ∀ τ ∈ O.inertia Gal(Ω/K), ∀ t ∈ T, τ (algebraMap L Ω t) = algebraMap L Ω t) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  let N := IntermediateField.normalClosure K L Ω
  have : NumberField N := .of_module_finite K N
  have below :
      (O.comap (algebraMap N Ω)).comap (algebraMap L N) = (w.valuation L).valuationSubring := hO
  obtain ⟨W, hW⟩ := (O.comap (algebraMap N Ω)).exists_heightOneSpectrum_eq_of_ne_top fun top ↦
    (Valuation.valuationSubring_eq_top_iff _).1 (by rw [← below, top]; rfl) inferInstance
  obtain rfl : W.under (𝓞 L) = w :=
    GeneralLemmas.valuationSubring_valuation_injective L (W.comap_valuationSubring.symm.trans (hW ▸ below))
  refine W.ramificationIdx_under_eq_one_of_inertia_fixes fun σ hσ x ↦ ?_
  obtain ⟨τ, hτ, extension⟩ := O.exists_mem_inertia_extension (N.val.comp σ.toAlgHom) fun y hy ↦
    (isEquiv_of_comap_eq hW).lt_one_iff_lt_one.2
      (W.mem_inertia_iff.1 hσ y ((mem_iff_valuation_le_one_of_comap_eq hW).1 hy))
  let ι := IsScalarTower.toAlgHom K L Ω
  have fixed : τ.toAlgHom.comp ι = ι :=
    AlgHom.ext_of_adjoin_eq_top (IntermediateField.adjoin_eq_top_iff.1 hT) (fixes τ hτ)
  exact Subtype.ext ((extension _).symm.trans congr($fixed x))

theorem exists_valuation_eq_of_mem_inertiaField [Algebra F L] [IsGalois F L] {a : L}
    (mem : a ∈ w.inertiaField F) : ∃ c : F, w.valuation L (algebraMap F L c) = w.valuation L a := by
  let T := w.inertiaField F
  obtain rfl | ne := eq_or_ne a 0
  · exact ⟨0, by simp⟩
  have unramified : (w.under (𝓞 T)).asIdeal.ramificationIdx (𝓞 F) = 1 :=
    w.ramificationIdx_under_eq_one_of_inertia_fixes fun σ hσ x ↦ x.2 ⟨σ, hσ⟩
  obtain ⟨c, c_ne, order⟩ :=
    ((w.under (𝓞 T)).under (𝓞 F)).exists_ord_eq F ((w.under (𝓞 T)).ord (⟨a, mem⟩ : T))
  have same : w.ord (algebraMap F L c) = w.ord (algebraMap T L ⟨a, mem⟩) := by
    rw [IsScalarTower.algebraMap_apply F T L, ord_algebraMap, ord_algebraMap, unramified, order,
      ord_algebraMap, Nat.cast_one, one_mul]
  exact ⟨c, (WithZero.exp_log (by simpa)).symm.trans
    ((congrArg WithZero.exp (neg_injective same)).trans (WithZero.exp_log (by simpa)))⟩

theorem ramificationIdx_eq_one_of_dvd_ord {T : Set L}
    (hT : IntermediateField.adjoin K T = ⊤) {n : ℕ} (hn : ¬w.residueChar ∣ n)
    (pow_eq : ∀ t ∈ T, ∃ a : K, (n : ℤ) ∣ (w.under (𝓞 K)).ord a ∧ t ^ n = algebraMap K L a) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  let ι := IsScalarTower.toAlgHom K L (AlgebraicClosure L)
  obtain ⟨O, hO⟩ := w.exists_valuationSubring_comap_eq (algebraMap L (AlgebraicClosure L))
  have tame : O.valuation (n : AlgebraicClosure L) = 1 := by
    simpa using (valuation_eq_one_iff_of_comap_eq hO).2 (w.valuation_natCast_eq_one_iff.2 hn)
  refine w.ramificationIdx_eq_one_of_inertia_fixes hO hT fun τ hτ t ht ↦ ?_
  obtain ⟨a, ⟨k, ord_a⟩, root⟩ := pow_eq t ht
  obtain rfl | ne := eq_or_ne t 0
  · simp
  obtain ⟨y, hy, ord_y⟩ := (w.under (𝓞 K)).exists_ord_eq K k
  let u := t / algebraMap K L y
  have n_ne : (n : ℤ) ≠ 0 := mod_cast fun zero ↦ hn (by simp [zero])
  have ord_eq : w.ord t = w.ord (algebraMap K L y) := mul_left_cancel₀ n_ne <| by
    rw [← w.ord_pow, root, w.ord_algebraMap, w.ord_algebraMap, ord_a, ord_y, mul_left_comm]
  have unit : O.valuation (ι u) = 1 := (valuation_eq_one_iff_of_comap_eq hO).2 <| by
    simp [u, w.valuation_eq_exp_neg_ord, w.ord_div, ne, hy, ord_eq]
  have same_pow : τ (ι u) ^ n = ι u ^ n := by simp [u, div_pow, ← map_pow, root]
  have fixed : τ (ι u) = ι u := O.valuation.eq_of_pow_eq_pow_of_map_sub_lt_one tame unit.ge same_pow
    (hτ _ (O.mem_of_valuation_le_one _ unit.le))
  simpa [u, hy] using! fixed

end IsDedekindDomain.HeightOneSpectrum
