import Gln.ForMathlib.Compatibility02.Zeta
import Gln.ForMathlib.NumberField.Place.AbsoluteValue
import Gln.ForMathlib.Group.AbelianIndex
import Gln.ForMathlib.NumberField.Order
import Gln.ForMathlib.NumberField.Ideal.Count
import Gln.ForMathlib.Valuation.Congruence
later_mathlib

open IsDedekindDomain Ideal Module
open scoped nonZeroDivisors

namespace NumberField

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

abbrev primesDividing (m : ℕ) : Set (HeightOneSpectrum (𝓞 K)) := {v | v.residueChar ∣ m}

theorem valuation_lt_one_of_mem_primesDividing {m : ℕ} {v} (hv : v ∈ primesDividing K m) :
    v.valuation K m < 1 :=
  (v.valuation_lt_one_iff_mem (K := K) m).2 (v.natCast_mem_iff.2 hv)

variable {K} in
theorem notMem_primesDividing {m : ℕ} (hm : m ≠ 0) {v : HeightOneSpectrum (𝓞 K)}
    (prime : (absNorm v.asIdeal).Prime) (large : m < absNorm v.asIdeal) : v ∉ primesDividing K m :=
  Nat.not_dvd_of_pos_of_lt hm.pos <|
    large.trans_eq (prime.pow_eq_iff.1 (pow_inertiaDeg v.residueChar v.asIdeal)).1.symm

section Congruent

variable {K} (S : Set (HeightOneSpectrum (𝓞 K)))

def congruentOne (c : ℕ) : AddSubgroup (Additive Kˣ) where
  carrier := {x | ∀ v : S,
    v.1.valuation K x.toMul = 1 ∧ v.1.valuation K (x.toMul - 1) ≤ v.1.valuation K c}
  zero_mem' := by simp
  add_mem' hx hy v := ((v.1.valuation K).higherUnits _).mul_mem (hx v) (hy v)
  neg_mem' hx v := ((v.1.valuation K).higherUnits _).inv_mem (hx v)

variable {c r : ℕ}

theorem congruentOne_mono {S T : Set (HeightOneSpectrum (𝓞 K))} (subset : S ⊆ T) (dvd : c ∣ r) :
    congruentOne T r ≤ congruentOne S c := fun _ hx v =>
  ⟨(hx ⟨v, subset v.2⟩).1, (hx ⟨v, subset v.2⟩).2.trans (Valuation.map_natCast_le_of_dvd _ dvd)⟩

theorem mem_congruentOne {S} (subset : S ⊆ primesDividing K c) {x : Additive Kˣ} :
    x ∈ congruentOne S c ↔ ∀ v ∈ S, v.valuation K (x.toMul - 1) ≤ v.valuation K c :=
  Subtype.forall.trans <| forall₂_congr fun v hv =>
    (v.valuation K).mem_higherUnits (valuation_lt_one_of_mem_primesDividing K (subset hv))

theorem sub_mem_congruentOne {x y : Additive Kˣ} (hx : x ∈ congruentOne S r)
    (hy : y ∈ congruentOne S r)
    (le : ∀ v : S, v.1.valuation K (x.toMul - y.toMul) ≤ v.1.valuation K c) :
    x - y ∈ congruentOne S c := fun v => by
  simp [hx v, hy v, div_sub_one, le]

theorem relIndex_congruentOne_mul_mem_Ioc_pow_finrank (c : ℕ) (hr : r ≠ 0) :
    (congruentOne S (c * r)).relIndex (congruentOne S c) ∈ Set.Ioc 0 (r ^ finrank ℚ K) := by
  let 𝔞 : AddSubgroup K := ⨅ v : S, (v.1.valuation K).leAddSubgroup (v.1.valuation K c)
  have rank_le : Module.rank ℤ 𝔞 ≤ finrank ℚ K := by
    rw [finrank_eq_rank, IsFractionRing.rank_right_eq ℤ ℚ K]
    exact 𝔞.toIntSubmodule.rank_le
  obtain ⟨cls, congruent⟩ := AddSubgroup.exists_classes_mod rank_le hr
  let invariant (x : congruentOne S c) :=
    cls ⟨x.1.toMul - 1, AddSubgroup.mem_iInf.2 fun v => (x.2 v).2⟩
  refine Nat.card_fin (r ^ _) ▸ AddSubgroup.relIndex_le_card_of_invariant invariant
    fun x y eq => sub_mem_congruentOne S x.2 y.2 fun v => ?_
  obtain ⟨z, hz⟩ := congruent _ _ eq
  have sub_eq : (x.1.toMul - y.1.toMul : K) = z * r := by
    simpa [mul_comm, sub_eq_zero] using (𝔞.subtype.isOfFinAddOrder hz).eq_zero'
  have z_le : v.1.valuation K z ≤ v.1.valuation K c := AddSubgroup.mem_iInf.1 z.2 v
  grw [sub_eq, Nat.cast_mul, map_mul, map_mul, z_le]

theorem norm_mem_congruentOne {x : Lˣ} (hx : .ofMul x ∈ congruentOne (primesDividing L c) c) :
    .ofMul (Units.map (Algebra.norm K) x) ∈ congruentOne (primesDividing K c) c := by
  refine (mem_congruentOne subset_rfl).2 fun v hv => ?_
  let Ω := AlgebraicClosure L
  let N := IntermediateField.normalClosure K L Ω
  have : NumberField N := .of_module_finite K N
  obtain ⟨w, rfl⟩ := under_surjective N v
  let u := w.valuation N
  have conjugate (σ : L →ₐ[K] N) : x.map σ ∈ u.higherUnits (u c) := by
    let := σ.toAlgebra
    have : IsScalarTower K L N := .of_algHom σ
    obtain ⟨unit, near⟩ := hx ⟨w.under (𝓞 L), by simpa using hv⟩
    rw [← w.valuation_algebraMap_le_iff, map_sub, map_one, map_natCast] at near
    exact ⟨w.valuation_algebraMap_eq_one_iff.2 unit, near⟩
  have norm_eq : algebraMap K N (Algebra.norm K x.1) = ∏ σ : L →ₐ[K] N, σ x := Subtype.ext <| by
    simpa [← (normalClosure.algHomEquiv K L Ω).prod_comp]
      using! Algebra.norm_eq_prod_embeddings K Ω x.1
  simpa [← w.valuation_algebraMap_le_iff, norm_eq]
    using (prod_mem (t := .univ) fun σ _ => conjugate σ).2

end Congruent

abbrev Divisor := HeightOneSpectrum (𝓞 K) →₀ ℤ

namespace Divisor

noncomputable def principal : Additive Kˣ →+ Divisor K where
  toFun x := .ofSupportFinite (fun v => v.ord (x.toMul : K))
    (HeightOneSpectrum.hasFiniteSupport_ord _)
  map_zero' := Finsupp.ext fun v => v.ord_one
  map_add' x y := Finsupp.ext fun v => v.ord_mul x.toMul.ne_zero y.toMul.ne_zero

variable {K} {I J : Ideal (𝓞 K)}

@[simp] theorem principal_apply (x : Kˣ) (v : HeightOneSpectrum (𝓞 K)) :
    principal K (.ofMul x) v = v.ord (x : K) := rfl

theorem principal_eq_zero_iff {x : Kˣ} : principal K (.ofMul x) = 0 ↔
    ∃ u : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u = x := by
  simp only [Finsupp.ext_iff, principal_apply, Finsupp.zero_apply,
    HeightOneSpectrum.ord_eq_zero_iff _ x.ne_zero]
  constructor
  · intro hx
    obtain ⟨a, ha⟩ :=
      HeightOneSpectrum.mem_integers_of_valuation_le_one K (x : K) fun v => (hx v).le
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K (x : K)⁻¹
      fun v => by simp [hx]
    have mul_eq : a * b = 1 := RingOfIntegers.coe_injective (by simp [ha, hb])
    exact ⟨.mkOfMulEqOne a b mul_eq, Units.ext ha⟩
  · rintro ⟨u, rfl⟩ v
    exact (v.valuation_eq_one_iff_notMem (K := K)).2 (v.asIdeal.notMem_of_isUnit u.isUnit)

noncomputable def ofIdeal (I : Ideal (𝓞 K)) : Divisor K :=
  .ofSupportFinite (fun v => FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.finite_factors _)

theorem ofIdeal_apply (I : Ideal (𝓞 K)) (v : HeightOneSpectrum (𝓞 K)) :
    ofIdeal I v = FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) := rfl

theorem ofIdeal_mul (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : ofIdeal (I * J) = ofIdeal I + ofIdeal J := by
  ext v
  simp [ofIdeal_apply, FractionalIdeal.count_mul, hI, hJ]

theorem ofIdeal_pow (I : Ideal (𝓞 K)) (n : ℕ) : ofIdeal (I ^ n) = n • ofIdeal I := by
  ext v
  simp [ofIdeal_apply, FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow]

@[simp] theorem ofIdeal_top : ofIdeal (⊤ : Ideal (𝓞 K)) = 0 := by
  ext v
  simp [ofIdeal_apply, FractionalIdeal.count_one]

@[simp] theorem ofIdeal_asIdeal (v : HeightOneSpectrum (𝓞 K)) :
    ofIdeal v.asIdeal = .single v 1 := by
  classical
  ext w
  rw [ofIdeal_apply, FractionalIdeal.count_maximal, Finsupp.single_apply]

theorem principal_eq_ofIdeal {x : Kˣ} {a : 𝓞 K} (eq : (x : K) = a) :
    principal K (.ofMul x) = ofIdeal (span {a}) := by
  ext v
  rw [ofIdeal_apply, principal_apply, v.ord_eq_count x.ne_zero, eq,
    FractionalIdeal.coeIdeal_span_singleton]

section Sections

variable {a b : Divisor K} {x y : K} {𝔟 : FractionalIdeal (𝓞 K)⁰ K}

instance : Countable (Divisor K) :=
  have : Countable (Ideal (𝓞 K)) :=
    Set.Countable.of_preimage_singleton fun n =>
      (Ring.HasFiniteQuotients.finite_absNorm_eq n).countable
  have := (HeightOneSpectrum.asIdeal_injective (R := 𝓞 K)).countable
  inferInstance

noncomputable def degree : Divisor K →+ ℝ := Finsupp.liftAddHom fun v => zmultiplesHom _ v.logNorm

theorem degree_eq_log (ne : 𝔟 ≠ 0) (eq : ∀ v, 𝔟.count K v = a v) : degree a =
    Real.log 𝔟.absNorm := by
  have average := primeAverage_count ne
  rw [primeAverage_eq_sum (S := a.support) (by simp [eq]), div_left_inj₀ (mod_cast finrank_pos.ne')]
    at average
  simp [← average, degree, eq, Finsupp.sum]

theorem degree_ofIdeal (hI : I ≠ ⊥) : degree (ofIdeal I) = Real.log I.absNorm := by
  rw [degree_eq_log (FractionalIdeal.coeIdeal_ne_zero.2 hI) fun _ => rfl]
  simp [FractionalIdeal.coeIdeal_absNorm]

variable (a) in
noncomputable def sections : AddSubgroup K :=
  ⨅ v : HeightOneSpectrum (𝓞 K), (v.valuation K).leAddSubgroup (.exp (a v))

theorem mem_sections :
    x ∈ sections a ↔ ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x ≤ .exp (a v) :=
  AddSubgroup.mem_iInf

theorem coe_mem_sections {x : Additive Kˣ} : ↑x.toMul ∈ sections a ↔ 0 ≤ principal K x + a :=
  mem_sections.trans <| forall_congr' fun v => by
    simpa [← neg_le_iff_add_nonneg] using! (v.le_ord_iff x.toMul.ne_zero (n := -a v)).symm

theorem mem_iff_mem_sections (ne : 𝔟 ≠ 0) (eq : ∀ v, 𝔟.count K v = -a v) : x ∈ 𝔟 ↔
    x ∈ sections a := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [𝔟.zero_mem]
  · simp [𝔟.mem_iff_forall_count_le_ord ne hx, eq, mem_sections, HeightOneSpectrum.le_ord_iff _ hx]

open FractionalIdeal in
theorem bijOn_ofIdeal : Set.BijOn (ofIdeal (K := K)) {⊥}ᶜ (.Ici 0) := by
  have product := @finprod_heightOneSpectrum_factorization' (𝓞 K) _ K
  refine ⟨fun I _ v => count_coeIdeal_nonneg K v I, fun I hI J hJ eq => ?injective,
    fun a effective => ?surjective⟩
  case injective =>
    rw [← coeIdeal_inj (K := K), ← product (coeIdeal_ne_zero.2 hI),
      ← product (coeIdeal_ne_zero.2 hJ)]
    simp only [← ofIdeal_apply, eq]
  case surjective =>
    obtain ⟨𝔟, ne, eq⟩ := exists_count_eq K a.hasFiniteSupport
    have integral : 𝔟 ≤ 1 := by
      rw [← product ne]
      exact finprod_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') fun v => zpow_le_one₀
        (by simp [pos_iff_ne_zero, v.ne_bot]) coeIdeal_le_one ((effective v).trans_eq (eq v).symm)
    obtain ⟨I, rfl⟩ := le_one_iff_exists_coeIdeal.1 integral
    exact ⟨I, coeIdeal_ne_zero.1 ne, Finsupp.ext eq⟩

end Sections

section Support

variable {T : Set (HeightOneSpectrum (𝓞 K))} {a : Divisor K} {v : HeightOneSpectrum (𝓞 K)}
omit [NumberField K]

noncomputable def supportedOn (T : Set (HeightOneSpectrum (𝓞 K))) : AddSubgroup (Divisor K) :=
  (Finsupp.supported ℤ ℤ T).toAddSubgroup

theorem mem_supportedOn : a ∈ supportedOn T ↔ ∀ v ∉ T, a v = 0 := Finsupp.mem_supported' ℤ a

theorem single_mem_supportedOn (hv : v ∈ T) (k : ℤ) : Finsupp.single v k ∈ supportedOn T :=
  Finsupp.single_mem_supported ℤ k hv

theorem supportedOn_le_iff {H : AddSubgroup (Divisor K)} :
    supportedOn T ≤ H ↔ ∀ v ∈ T, Finsupp.single v 1 ∈ H := by
  simp [supportedOn, Finsupp.supported_eq_span_single, Submodule.span_int_eq_addSubgroupClosure,
    Set.subset_def]

theorem supportedOn_sup_compl : supportedOn T ⊔ supportedOn Tᶜ = ⊤ := by
  rw [supportedOn, supportedOn, ← Submodule.sup_toAddSubgroup, ← Finsupp.supported_union]
  simp

end Support

variable {S T : Set (HeightOneSpectrum (𝓞 K))} {c m : ℕ}

theorem mem_congruentOne_one {x : Additive Kˣ} :
    x ∈ congruentOne S 1 ↔ principal K x ∈ supportedOn Sᶜ := by
  simp only [mem_supportedOn, Set.notMem_compl_iff]
  refine Subtype.forall.trans (forall₂_congr fun v _ => ?_)
  exact (and_iff_left_of_imp fun hx => Valuation.map_sub_le _ (by simp [hx]) (by simp)).trans
    (v.ord_eq_zero_iff x.toMul.ne_zero).symm

variable (S c) in
noncomputable def ray : AddSubgroup (Divisor K) := (congruentOne S c).map (principal K)

theorem ray_mono {T} (subset : S ⊆ T) (dvd : c ∣ m) : ray T m ≤ ray S c :=
  AddSubgroup.map_mono (congruentOne_mono subset dvd)

theorem ray_le_supportedOn : ray S c ≤ supportedOn Sᶜ :=
  AddSubgroup.map_le_iff_le_comap.2 fun _ hx =>
    mem_congruentOne_one.1 (congruentOne_mono subset_rfl (one_dvd c) hx)

theorem mem_ray_of_mem_sup {a : Divisor K} (mem : a ∈ supportedOn S ⊔ ray S c)
    (prime_to : a ∈ supportedOn Sᶜ) : a ∈ ray S c := by
  obtain ⟨b, hb, r, hr, rfl⟩ := AddSubgroup.mem_sup.1 mem
  have off : b ∈ supportedOn Sᶜ := (add_mem_cancel_right (ray_le_supportedOn hr)).1 prime_to
  obtain rfl : b = 0 := Finsupp.ext (by grind [mem_supportedOn])
  rwa [zero_add]

open Finset in
theorem card_Icc_ofIdeal_le_absNorm (hI : I ≠ ⊥) :
    Nat.card (Set.Icc 0 (ofIdeal I)) ≤ absNorm I := by
  classical
  set a := ofIdeal I
  have local_le (v) : #(Icc 0 (a v)) ≤ Real.exp (a v • v.logNorm) := by
    obtain ⟨k, eq⟩ := Int.eq_ofNat_of_zero_le (bijOn_ofIdeal.mapsTo hI v)
    have one_lt := HeightOneSpectrum.one_lt_absNorm v
    have le : (k + 1 : ℝ) ≤ absNorm v.asIdeal ^ k := mod_cast Nat.lt_pow_self one_lt
    simpa [a, eq, HeightOneSpectrum.logNorm, Real.exp_nat_mul, Real.exp_log, one_lt.pos] using le
  rw [← Nat.cast_le (α := ℝ)]
  calc _ = ∏ v ∈ a.support, (#(Icc 0 (a v)) : ℝ) := by simp [Finsupp.card_Icc]
    _ ≤ ∏ v ∈ a.support, Real.exp (a v • v.logNorm) := by grw [local_le]
    _ = Real.exp (degree a) := by simp [degree, Finsupp.sum, Real.exp_sum]
    _ = absNorm I := by simp [a, degree_ofIdeal hI, Real.exp_log, Nat.pos_iff_ne_zero, hI]

theorem exists_principal_add_mem_Icc (a : Divisor K) : ∃ x,
    principal K x + a ∈ Set.Icc 0 (ofIdeal (span {((discr K).natAbs.factorial : 𝓞 K)})) := by
  have ne := (discr K).natAbs.factorial_ne_zero
  obtain ⟨m, ⟨pos, le⟩, x, x_ne, order⟩ := exists_ord_sub_mem_Icc (-a).hasFiniteSupport
  rw [← principal_eq_ofIdeal (x := .mk0 _ (Nat.cast_ne_zero.2 ne)) (by simp)]
  refine ⟨.ofMul (.mk0 x x_ne), fun v => by simpa using (order v).1, fun v => ?_⟩
  simpa using (order v).2.trans (v.ord_natCast_le_of_dvd ne (Nat.dvd_factorial pos le))

theorem index_range_principal_mem_Ioc :
    (principal K).range.index ∈ Set.Ioc 0 ((discr K).natAbs.factorial ^ finrank ℚ K) := by
  classical
  choose x small using exists_principal_add_mem_Icc (K := K)
  set I := span {((discr K).natAbs.factorial : 𝓞 K)}
  have invariant (a b) (same : principal K (x a) + a = principal K (x b) + b) :
      a - b ∈ (principal K).range :=
    ⟨x b - x a, by rw [map_sub, sub_eq_sub_iff_add_eq_add, ← same, add_comm]⟩
  obtain ⟨pos, le⟩ :
      (principal K).range.relIndex ⊤ ∈ Set.Ioc 0 (Nat.card (Set.Icc 0 (ofIdeal I))) :=
    AddSubgroup.relIndex_le_card_of_invariant (fun a => ⟨_, small a⟩) fun a b same =>
      invariant a b (Subtype.mk.inj same)
  have count := calc Nat.card (Set.Icc 0 (ofIdeal I))
    _ ≤ absNorm I := card_Icc_ofIdeal_le_absNorm (by simp [I, Nat.factorial_ne_zero])
    _ = (discr K).natAbs.factorial ^ finrank ℚ K := by
      rw [absNorm_span_natCast, RingOfIntegers.rank]
  exact AddSubgroup.relIndex_top_right (principal K).range ▸ ⟨pos, le.trans count⟩

instance finiteIndex_range_principal : (principal K).range.FiniteIndex :=
  ⟨index_range_principal_mem_Ioc.1.ne'⟩

theorem exists_nsmul_mem_sup_ray (hc : c ≠ 0) :
    ∃ e ∈ Set.Ioc 0 ((c * (discr K).natAbs.factorial) ^ finrank ℚ K),
      ∀ a, e • a ∈ supportedOn S ⊔ ray S c := by
  let r := (congruentOne S c).relIndex (congruentOne S 1)
  let h := (principal K).range.index
  obtain ⟨r_pos, r_le⟩ : r ∈ Set.Ioc 0 (c ^ finrank ℚ K) := by
    simpa using relIndex_congruentOne_mul_mem_Ioc_pow_finrank S 1 hc
  obtain ⟨h_pos, h_le⟩ := index_range_principal_mem_Ioc (K := K)
  refine ⟨r * h, ⟨mul_pos r_pos h_pos, by grw [mul_pow, ← r_le, ← h_le]⟩, fun a => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    AddSubgroup.mem_sup.1 ((supportedOn_sup_compl (T := S)).ge (AddSubgroup.mem_top a))
  obtain ⟨x, eq⟩ : h • b ∈ (principal K).range := AddSubgroup.nsmul_index_mem _ b
  have unit : x ∈ congruentOne S 1 := by simpa only [mem_congruentOne_one, eq] using nsmul_mem hb h
  have mem : (r * h) • b ∈ ray S c :=
    ⟨r • x, AddSubgroup.nsmul_relIndex_mem _ unit, by rw [map_nsmul, eq, mul_smul]⟩
  rw [smul_add]
  exact AddSubgroup.add_mem_sup (nsmul_mem ha _) mem

theorem apply_ofIdeal_eq_absNorm {Φ : Divisor K →+ Additive (ZMod m)ˣ}
    (eq : ∀ v, IsUnit (absNorm v.asIdeal : ZMod m) →
      ((Φ (.single v 1)).toMul : ZMod m) = absNorm v.asIdeal)
    (hI : I ≠ ⊥) (unit : IsUnit (absNorm I : ZMod m)) :
    ((Φ (ofIdeal I)).toMul : ZMod m) = absNorm I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ I top => simp [Ideal.isUnit_iff.1 top]
  | h₃ I P I_ne prime ih =>
    obtain ⟨v, rfl⟩ : ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal = P := ⟨.ofPrime prime, rfl⟩
    rw [map_mul, Nat.cast_mul, IsUnit.mul_iff] at unit
    simp [ofIdeal_mul v.ne_bot I_ne, eq v unit.1, ih I_ne unit.2]

theorem ray_le_ker_of_eq_absNorm (hm : m ≠ 0) {Φ : Divisor ℚ →+ Additive (ZMod m)ˣ}
    (eq : ∀ v, IsUnit (absNorm v.asIdeal : ZMod m) →
      ((Φ (.single v 1)).toMul : ZMod m) = absNorm v.asIdeal) :
    ray (primesDividing ℚ m) m ≤ (2 • Φ).ker := by
  have integer {y : ℚˣ} {a : ℤ} (hy : (y : ℚ) = a) (unit : IsUnit (a : ZMod m)) :
      ((2 • Φ) (principal ℚ (.ofMul y))).toMul = (a : ZMod m) ^ 2 := by
    have square : (absNorm (span {(a : 𝓞 ℚ)}) : ZMod m) ^ 2 = a ^ 2 := by
      have norm_eq : Algebra.norm ℤ (a : 𝓞 ℚ) = a := by
        simpa [RingOfIntegers.rank] using Algebra.norm_algebraMap (S := 𝓞 ℚ) a
      rw [absNorm_span_singleton, norm_eq, ← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq,
        Int.cast_pow]
    have value :=
      apply_ofIdeal_eq_absNorm eq (I := span {(a : 𝓞 ℚ)}) (by simpa [hy] using y.ne_zero)
      (by rwa [← isUnit_pow_iff two_ne_zero, square, isUnit_pow_iff two_ne_zero])
    simp [principal_eq_ofIdeal (a := a) (by simpa), value, ← square, -absNorm_span_singleton]
  rintro _ ⟨x, hx, rfl⟩
  let z : ℚ := (x.toMul - 1) / m
  let b : ℚˣ := .mk0 z.den (by simp)
  have unit : IsUnit (z.den : ZMod m) := by
    refine (ZMod.isUnit_iff_coprime ..).2 (Nat.coprime_of_dvd fun p prime den dvd => ?_)
    have := Fact.mk prime
    obtain ⟨v, rfl⟩ := exists_residueChar_eq ℚ p
    have integral : v.valuation ℚ z ≤ 1 :=
      (map_div₀ ..).trans_le (div_le_one_of_le₀ (hx ⟨v, dvd⟩).2 zero_le)
    exact Rat.valuation_le_one_iff_den.1 integral (v.natCast_mem_iff.2 den)
  have product : (x.toMul * z.den : ℚ) = (z.den + m * z.num : ℤ) := by
    simp [← Rat.mul_den_eq_num, z, field]
  have numerator : ((2 • Φ) (principal ℚ (x + .ofMul b))).toMul = (z.den : ZMod m) ^ 2 :=
    (integer (y := x.toMul * b) product (by simpa)).trans (by simp)
  have denominator : ((2 • Φ) (principal ℚ (.ofMul b))).toMul = (z.den : ZMod m) ^ 2 :=
    (integer (a := z.den) rfl (by simpa)).trans (by simp)
  exact Additive.toMul.injective (by simpa using Units.ext (numerator.trans denominator.symm))

variable (K) {L} in
noncomputable def norm : Divisor L →+ Divisor K :=
  Finsupp.liftAddHom fun w =>
    zmultiplesHom _ (.single (w.under (𝓞 K)) (w.asIdeal.inertiaDeg (𝓞 K)))

omit [NumberField K] [NumberField L] in
@[simp] theorem norm_single (w : HeightOneSpectrum (𝓞 L)) (k : ℤ) :
    norm K (.single w k) = .single (w.under (𝓞 K)) (k * w.asIdeal.inertiaDeg (𝓞 K)) := by
  simp [norm]

theorem norm_ofIdeal {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) :
    norm K (ofIdeal I) = ofIdeal (relNorm (𝓞 K) I) := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ I unit => simp [isUnit_iff.mp unit]
  | h₃ I P ne_bot prime ih =>
    obtain ⟨w, rfl⟩ : ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal = P := ⟨.ofPrime prime, rfl⟩
    rw [map_mul, ofIdeal_mul w.ne_bot ne_bot, map_add, ih ne_bot,
      ofIdeal_mul (by simpa using w.ne_bot) (by simpa),
      relNorm_eq_pow_of_isMaximal w.asIdeal (w.under (𝓞 K)).asIdeal, ofIdeal_pow, ofIdeal_asIdeal,
      ofIdeal_asIdeal]
    simp

theorem norm_principal (x : Lˣ) :
    norm K (principal L (.ofMul x)) = principal K (.ofMul (Units.map (Algebra.norm K) x)) := by
  have integral {a : 𝓞 L} (ha : (a : L) ≠ 0) : norm K (principal L (.ofMul (.mk0 _ ha))) =
      principal K (.ofMul (Units.map (Algebra.norm K) (.mk0 _ ha))) := by
    have ne_bot : span {a} ≠ ⊥ := by simpa using ha
    rw [principal_eq_ofIdeal rfl, norm_ofIdeal L ne_bot, relNorm_singleton,
      principal_eq_ofIdeal (Algebra.algebraMap_intNorm a).symm]
  obtain ⟨a, b, -, eq⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (x : L)
  obtain ⟨ha, hb⟩ := div_ne_zero_iff.1 (eq.trans_ne x.ne_zero)
  obtain rfl : .mk0 _ ha / .mk0 _ hb = x := Units.ext (by simpa using eq)
  simp only [map_div, ofMul_div, map_sub, integral]

variable (K m) in
theorem ray_le_comap_norm :
    ray (primesDividing L m) m ≤ (ray (primesDividing K m) m).comap (norm K) :=
  AddSubgroup.map_le_iff_le_comap.2 fun x hx =>
    ⟨_, norm_mem_congruentOne L hx, (norm_principal L x.toMul).symm⟩

end Divisor

open Divisor AddSubgroup

variable {K} (S : Set (HeightOneSpectrum (𝓞 K)))

noncomputable abbrev sUnits : AddSubgroup (Additive Kˣ) := (supportedOn S).comap (principal K)

theorem finite_and_finrank_sUnits [Fintype S] :
    Module.Finite ℤ (sUnits S) ∧ finrank ℤ (sUnits S) = Fintype.card S + Units.rank K := by
  let e := Finsupp.supportedEquivFinsupp (R := ℤ) (M := ℤ) S
  have : Module.Finite ℤ (supportedOn S) := .equiv e.symm
  let f := ((principal K).addSubgroupComap (supportedOn S)).toIntLinearMap
  have principal_le : (principal K).range.addSubgroupOf _ ≤ f.range.toAddSubgroup := by
    rintro ⟨_, mem⟩ ⟨x, rfl⟩
    exact ⟨⟨x, mem⟩, rfl⟩
  have := finiteIndex_of_le principal_le
  have divisors : finrank ℤ f.range = Fintype.card S :=
    (finrank_eq_of_finiteIndex f.range.toAddSubgroup).trans (e.finrank_eq.trans (by simp))
  let ι : Additive (𝓞 K)ˣ →ₗ[ℤ] sUnits S :=
    ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)).toAdditive.codRestrict _ fun x =>
      ker_le_comap _ _ (principal_eq_zero_iff.2 ⟨x, rfl⟩)).toIntLinearMap
  have injective : Function.Injective ι := fun _ _ eq =>
    Units.map_injective RingOfIntegers.coe_injective congr($eq.1)
  have units : f.ker = ι.range := Submodule.ext fun x => by
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff]
    exact principal_eq_zero_iff
  have : Module.Finite ℤ (sUnits S) :=
    .of_exact (f := ι) (by simp [LinearMap.exact_iff, units]) f.surjective_rangeRestrict
  refine ⟨this, ?_⟩
  rw [← GeneralLemmas.finrank_range_add_finrank_ker f, divisors, units, ι.finrank_range_of_inj injective,
    Units.finrank_eq]

end NumberField
