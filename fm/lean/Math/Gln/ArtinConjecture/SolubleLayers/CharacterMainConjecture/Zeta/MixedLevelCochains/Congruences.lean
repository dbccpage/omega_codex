import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.Gauss
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.KoszulCochains.Smooth
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.Hermite

noncomputable section
namespace ArtinSoluble.C.Zeta.MixedLevelCochains
open NumberField IsDedekindDomain WithZero Filter Module HeckeSeries₂
open scoped Nat nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {V : Set (Pl K)} {c x y : K} {v : Pl K} {p : ℕ} [hp : Fact p.Prime]

def DividesAt (V : Set (Pl K)) (c x : K) : Prop := ∀ v ∈ V, v.valuation K x ≤ v.valuation K c

namespace DividesAt
theorem rfl : DividesAt V c c := fun _ _ => le_rfl
@[simp] theorem zero : DividesAt V c 0 := fun _ _ => by simp
theorem trans (h : DividesAt V c x) (k : DividesAt V x y) : DividesAt V c y := fun v m => (k v m).trans (h v m)
theorem add (h : DividesAt V c x) (k : DividesAt V c y) : DividesAt V c (x + y) := fun v m => Valuation.map_add_le _ (h v m) (k v m)
theorem mul {d : K} (h : DividesAt V c x) (k : DividesAt V d y) : DividesAt V (c * d) (x * y) := fun v m => by
  simpa using mul_le_mul' (h v m) (k v m)
theorem dividesAt_mul_right (h : DividesAt V c x) (k : DividesAt V 1 y) : DividesAt V c (x * y) := by simpa using h.mul k
theorem dividesAt_mul_left (h : DividesAt V c x) (k : DividesAt V 1 y) : DividesAt V c (y * x) := by simpa using k.mul h
theorem sum {ι : Type} [Fintype ι] {f : ι → K} (h : ∀ i, DividesAt V c (f i)) : DividesAt V c (∑ i, f i) :=
  fun v m => Valuation.map_sum_le _ fun i _ => h i v m
theorem int (h : IsIntegral ℤ x) : DividesAt V 1 x := fun v _ => (val_int v ⟨x, h⟩).trans (map_one _).ge
theorem nat (n : ℕ) : DividesAt V (1 : K) n := fun v _ => (val_nat v n).trans (map_one _).ge
theorem dvd {m n : ℕ} (h : m ∣ n) : DividesAt V (m : K) n := fun v _ => val_dvd v h
theorem unit (g : UnitsAt V) : DividesAt V (1 : K) g.1 := fun v m => by simp [g.2 v m]
theorem inv (g : UnitsAt V) : DividesAt V 1 (g.1 : K)⁻¹ := fun v m => by simp [g.2 v m]
theorem isInt (h : DividesAt V 1 x) (k : DividesAt Vᶜ 1 x) : IsIntegral ℤ x := by
  obtain ⟨y, e⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x fun v =>
    ((em _).elim (h v) (k v)).trans (map_one _).le
  exact e ▸ y.2
end DividesAt

theorem dividesAt_mul_left_iff (h : y ≠ 0) : DividesAt V (y * c) (y * x) ↔ DividesAt V c x :=
  ⟨fun k => by simpa [h] using (DividesAt.rfl (c := y⁻¹)).mul k, DividesAt.rfl.mul⟩

theorem dividesAt_inv_sub_inv_iff {a b : UnitsAt V} : DividesAt V c ((a.1 : K)⁻¹ - (b.1 : K)⁻¹) ↔ DividesAt V c (a.1 - b.1) := forall₂_congr fun v m => by
  rw [inv_sub_inv a.1.ne_zero b.1.ne_zero, map_div₀, map_mul, a.2 v m, b.2 v m, Valuation.map_sub_swap]; simp

theorem exists_den {ι : Type} [Finite ι] (x : ι → K) : ∃ D : ℕ, D ≠ 0 ∧ ∀ i, IsIntegral ℤ (D * x i) := by
  obtain ⟨D, ne, h⟩ := exists_integral_multiples ℤ ℚ (Set.finite_range x).toFinset
  obtain ⟨D, rfl | rfl⟩ := D.eq_nat_or_neg <;> exact ⟨D, by simpa using ne, by simpa using h⟩

theorem exists_dividesAt_pow (hV : V.Finite) (h : ∀ v ∈ V, v.valuation K x < 1) (hc : c ≠ 0) : ∃ n : ℕ, DividesAt V c (x ^ n) :=
  ((hV.eventually_all (l := atTop)).2 fun v m => by
    obtain ⟨n, hn⟩ := exists_pow_lt₀ (h v m) (.mk0 (v.valuation K c) (by simpa))
    exact eventually_atTop.2 ⟨n, fun k hk => by rw [map_pow]; exact (pow_le_pow_right_of_le_one' (h v m).le hk).trans hn.le⟩).exists

theorem exists_int (hc : c ≠ 0) (h : DividesAt V 1 x) : ∃ t : 𝓞 K, DividesAt V c (t - x) := by
  obtain ⟨t, h1, h2⟩ := approx' ((finite_ord hc).inter_of_left V) (fun v => min 1 (v.1.valuation K c))
    (fun v => (lt_min one_pos (zero_lt_iff.2 (by simpa))).ne') fun _ => x
  simp only [Subtype.forall, lt_min_iff, DividesAt, map_one] at h1 h
  have (v : Pl K) : v.valuation K t ≤ 1 := by
    refine (em _).elim (fun m => ?_) (h2 v)
    simpa using Valuation.map_add_le _ (h1 v m).1.le (h v m.2)
  obtain ⟨t, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K t this
  refine ⟨t, fun v m => ?_⟩
  by_cases e : ord v c = 0
  · rw [(ord_eq_zero v hc).1 e]; exact Valuation.map_sub_le _ (this v) (h v m)
  · exact (h1 v ⟨e, m⟩).2.le

theorem exists_code (hc : c ≠ 0) {I : Ideal (𝓞 K)} (hI : ∀ x ∈ I, DividesAt V c x) :
    ∃ f : K → 𝓞 K ⧸ I, ∀ {x y}, DividesAt V 1 x → DividesAt V 1 y → f x = f y → DividesAt V c (x - y) := by
  choose! t ht using fun x => exists_int (V := V) (x := x) hc
  refine ⟨fun x => t x, fun hx hy e v m => le_of_eq_of_le (congrArg _ ?_)
    (Valuation.map_sub_le _ ((hI _ (Ideal.Quotient.eq.1 e)).add (ht _ hy) v m) (ht _ hx v m))⟩
  push_cast; ring

theorem exists_code_nat (V : Set (Pl K)) {M : ℕ} (hM : M ≠ 0) : ∃ (Q : Type) (_ : Finite Q) (f : K → Q),
    Nat.card Q = M ^ finrank ℚ K ∧ ∀ {x y}, DividesAt V 1 x → DividesAt V 1 y → f x = f y → DividesAt V M (x - y) := by
  obtain ⟨f, hf⟩ := exists_code (V := V) (c := M) (mod_cast hM) (I := .span {(M : 𝓞 K)}) fun x h => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 h
    exact DividesAt.rfl.dividesAt_mul_right (.int y.2)
  have : Nat.card (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)}) = M ^ finrank ℚ K := by
    rw [← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]; rfl
  exact ⟨_, Nat.finite_of_card_ne_zero (by simp [this, hM]), f, this, hf⟩

theorem exists_nat (hc : c ≠ 0) : ∃ M : ℕ, M ≠ 0 ∧ ∀ V, DividesAt V c M :=
  (KoszulCochains.exists_nat (KoszulCochains.lv (.mk0 c hc))).imp fun _ h => ⟨h.1.ne', fun _ v _ => (h.2 v).trans (KoszulCochains.val_eq _ v).ge⟩

variable (V c) in
def one : Subgroup (UnitsAt V) where
  carrier := {y | DividesAt V c (y.1 - 1)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by simpa [sub_mul] using (DividesAt.dividesAt_mul_right ha (.unit b)).add hb
  inv_mem' {a} ha := by simpa using (dividesAt_inv_sub_inv_iff (a := a) (b := 1)).2 ha

theorem one_eq {a b : UnitsAt V} : (a : _ ⧸ one V c) = b ↔ DividesAt V c (a.1 - b.1) :=
  QuotientGroup.eq_iff_div_mem.trans (forall₂_congr fun v m => by simp [div_sub_one, b.2 v m])

theorem index_le {Q : Type} [Finite Q] {f : K → Q} (h : ∀ {x y}, DividesAt V 1 x → DividesAt V 1 y → f x = f y → DividesAt V c (x - y)) :
    (one V c).FiniteIndex ∧ (one V c).index ≤ Nat.card Q := by
  have inj : Function.Injective fun a : _ ⧸ one V c => f a.out.1 := fun a b e => by
    simpa using one_eq.2 (h (.unit a.out) (.unit b.out) e)
  have := Finite.of_injective _ inj
  exact ⟨Subgroup.finiteIndex_of_finite_quotient, Nat.card_le_card_of_injective _ inj⟩

theorem finiteIndex (V) (hc : c ≠ 0) : (one V c).FiniteIndex := by
  obtain ⟨M, hM, d⟩ := exists_nat hc
  obtain ⟨Q, _, f, -, hf⟩ := exists_code_nat V hM
  have := (index_le hf).1
  exact Subgroup.finiteIndex_of_le (H := one V M) fun _ => (d V).trans

theorem pow_mem {M w : ℕ} (hM : M ≠ 0) (h : (M ^ finrank ℚ K)! ∣ w) (g : UnitsAt V) : g ^ w ∈ one V M := by
  obtain ⟨Q, _, f, e, hf⟩ := exists_code_nat V hM
  obtain ⟨j, rfl⟩ := (Nat.dvd_factorial (Nat.pos_of_ne_zero (index_le hf).1.1) (e ▸ (index_le hf).2)).trans h
  rw [pow_mul']; exact Subgroup.pow_index_mem _ _

theorem norm_nat (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']

theorem norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [norm_nat, Padic.norm_p]

theorem norm_coprime {m : ℕ} (h : ¬ p ∣ m) : ‖(m : ℂ_[p])‖ = 1 := by
  rw [norm_nat, Padic.norm_natCast_eq_one_iff]; exact hp.out.coprime_iff_not_dvd.2 h

theorem norm_dvd {m n : ℤ} (h : m ∣ n) : ‖(n : ℂ_[p])‖ ≤ ‖(m : ℂ_[p])‖ := by
  obtain ⟨k, rfl⟩ := h
  simpa using mul_le_of_le_one_right (norm_nonneg (m : ℂ_[p])) (IsUltrametricDist.norm_intCast_le_one ℂ_[p] k)

theorem le_norm {n j : ℕ} (h : ¬ p ^ (j + 1) ∣ n) : ‖(p : ℂ_[p])‖ ^ j ≤ ‖(n : ℂ_[p])‖ := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n) (by rintro rfl; simp at h) p hp.out.ne_one
  simpa [norm_coprime hm] using pow_le_pow_of_le_one (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℂ_[p] p)
    (not_lt.1 fun (l : j < e) => h ((pow_dvd_pow p l).mul_right m))

theorem norm_index (hV : V.Finite) (lt : ∀ v ∈ V, v.valuation K p < 1) (hc : c ≠ 0) (i : IsIntegral ℤ c) :
    ‖(Algebra.norm ℚ c : ℂ_[p])‖ ≤ ‖((one V c).index : ℂ_[p])‖ := by
  obtain ⟨c, rfl⟩ : ∃ b : 𝓞 K, (b : K) = c := ⟨⟨c, i⟩, rfl⟩
  obtain ⟨n, hn⟩ := exists_dividesAt_pow hV lt hc
  let I : Ideal (𝓞 K) := .span {c, ((p ^ n : ℕ) : 𝓞 K)}
  obtain ⟨f, hf⟩ := exists_code (V := V) hc (I := I) fun x h => by
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 h
    rw [Nat.cast_pow]
    exact (DividesAt.rfl.dividesAt_mul_left (.int a.2)).add (hn.dividesAt_mul_left (.int b.2))
  have d := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_mono (Set.subset_insert _ _) : _ ≤ I)
  rw [Ideal.absNorm_span_natCast, ← pow_mul, Nat.dvd_prime_pow hp.out] at d
  obtain ⟨j, -, e : I.absNorm = _⟩ := d
  have := I.absNorm_ne_zero_iff.1 (e ▸ pow_ne_zero _ hp.out.ne_zero)
  refine le_trans ?_ (le_norm (j := j) (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (index_le hf).1.1)
    ((index_le hf).2.trans_lt (e.trans_lt (Nat.pow_lt_pow_succ hp.out.one_lt)))))
  simpa [e, ← Algebra.coe_norm_int] using norm_dvd (p := p) (Ideal.absNorm_dvd_norm_of_mem (I := I) (Ideal.subset_span (.inl rfl)))

variable (K p) in
theorem exists_diff : ∃ m : ℕ, ¬ p ∣ m ∧ ((p ^ finrank ℚ K * m : ℕ) : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K) := by
  obtain ⟨e, m, hm, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Ideal.absNorm_eq_zero_iff.not.2 (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))) p hp.out.ne_one
  refine ⟨m ^ finrank ℚ K, fun d => hm (hp.out.dvd_of_dvd_pow d), ?_⟩
  rw [← mul_pow, Nat.cast_pow, ← Ideal.dvd_span_singleton]
  refine FrobeniusInertiaGalois₂.diff_dvd K le_rfl fun P hP u => ?_
  have := Ideal.le_of_dvd (not_not.1 (not_dvd_differentIdeal_iff.not.2 u)) (Ideal.absNorm_mem _)
  rw [h, Nat.cast_mul, Nat.cast_pow] at this
  obtain k | k := hP.mem_or_mem this
  · exact ⟨p, hp.out, by simp, hP.mem_of_pow_mem _ k⟩
  rw [← Nat.factorization_prod_pow_eq_self (n := m) (by rintro rfl; simp at hm), Finsupp.prod] at k
  push_cast at k
  obtain ⟨q, hq, k⟩ := Ideal.IsPrime.prod_mem_iff.1 k
  exact ⟨q, Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).mul_left _, hP.mem_of_pow_mem _ k⟩

theorem codifferent_bounded (lt : ∀ v ∈ V, v.valuation K p < 1) (h : ∀ t : 𝓞 K, IsIntegral ℤ (Algebra.trace ℚ K (x * t))) :
    DividesAt V 1 (p ^ finrank ℚ K * x) := by
  obtain ⟨m, hm, d⟩ := exists_diff K p
  have := (coeSubmodule_differentIdeal ℤ ℚ (𝓞 K) (L := K)).le ⟨_, d, rfl⟩
  obtain ⟨z, hz⟩ := Submodule.mem_one.1 (Submodule.mem_div_iff_forall_mul_mem.1 this x
    (Submodule.mem_traceDual_iff_isIntegral.2 fun a ha => by obtain ⟨a, rfl⟩ := Submodule.mem_one.1 ha; exact h a))
  intro v hv
  have u : v.valuation K m = 1 := (val_nat v m).eq_of_not_lt fun l => by
    obtain ⟨a, b, e⟩ := (hp.out.coprime_iff_not_dvd.2 hm).cast (R := 𝓞 K)
    refine (Valuation.map_add_lt (v.valuation K) (x := a * p) (y := b * m) (g := 1) ?_ ?_).ne (by simpa using congr(v.valuation K ($e : K)))
    · rw [map_mul]; exact Right.mul_lt_one_of_le_of_lt (val_int v a) (lt v hv)
    · rw [map_mul]; exact Right.mul_lt_one_of_le_of_lt (val_int v b) l
  simpa [show (z : K) = _ from hz, u] using val_int v z

theorem norm_vol (ι : ℂ →+* ℂ_[p]) (hV : V.Finite) (lt : ∀ v ∈ V, v.valuation K p < 1) :
    ‖ι (vol V)‖ ≤ (((p : ℝ) ^ finrank ℚ K) ^ finrank ℚ K) ^ (2 * V.ncard) := by
  obtain ⟨m, hm, d⟩ := exists_diff K p
  have key {I : Ideal (𝓞 K)} (h : ((p ^ finrank ℚ K * m : ℕ) : 𝓞 K) ∈ I) {z : ℂ_[p]} (hz : ‖(I.absNorm : ℂ_[p])‖ ≤ ‖z‖) :
      ‖z⁻¹‖ ≤ ((p : ℝ) ^ finrank ℚ K) ^ finrank ℚ K := by
    have := Ideal.absNorm_dvd_absNorm_of_le (I.span_singleton_le_iff_mem.2 h)
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by have := hp.out.pos; positivity)
      (le_trans (by simpa [norm_coprime hm, norm_p] using norm_dvd (p := p) (Int.ofNat_dvd.2 this)) hz)
  lift V to Finset (Pl K) using hV
  rw [vol, finprod_mem_coe_finset, Complex.ofReal_prod, map_prod, norm_prod, Set.ncard_coe_finset, pow_mul _ 2, ← Finset.prod_const, sq]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v hv => ?_
  rw [Complex.ofReal_div, map_div₀, div_eq_mul_inv]
  refine norm_mul_le_of_le ?_ (key (Ideal.le_of_dvd (pow_multiplicity_dvd v.asIdeal _) d) ?_)
  · push_cast
    rw [map_sub, map_inv₀, map_natCast, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((norm_neg _).trans_le (key ?_ le_rfl)))
    · rw [map_one, norm_one]; exact one_le_pow₀ (one_le_pow₀ (mod_cast hp.out.one_le))
    · push_cast
      have := (v.valuation_lt_one_iff_mem (K := K) p).1 (by simpa using lt v hv)
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ this _ (finrank_pos (R := ℚ) (M := K)))
  · rw [map_pow, ← Nat.cast_pow (α := ℝ)]
    generalize v.asIdeal.absNorm ^ (_ : ℕ) = n
    have : ‖ι (√(n : ℝ) : ℝ)‖ ^ 2 = ‖(n : ℂ_[p])‖ := by rw [← norm_pow, ← map_pow, ← Complex.ofReal_pow]; simp
    have l := IsUltrametricDist.norm_natCast_le_one ℂ_[p] n
    exact this ▸ pow_le_of_le_one (norm_nonneg _) (by nlinarith) two_ne_zero

variable (K p) in
theorem norm_torsion : ‖(p : ℂ_[p])‖ ^ finrank ℚ K ≤ ‖(Units.torsionOrder K : ℂ_[p])‖ := le_norm fun ⟨c, hc⟩ => by
  obtain ⟨z, hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Units.torsion K)
  have : IsPrimitiveRoot z (Units.torsionOrder K) := IsPrimitiveRoot.iff_orderOf.2 (by simp [hz, Units.torsionOrder])
  have := ((IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.coe_submonoidClass_iff.2 this)).map_of_injective
    (f := algebraMap (𝓞 K) K) RingOfIntegers.coe_injective).pow (Units.torsionOrder_pos K) (hc.trans (mul_comm _ _))
  have := congr(($(Polynomial.cyclotomic_eq_minpoly_rat this (pow_pos hp.out.pos _))).natDegree).trans_le (minpoly.natDegree_le _)
  rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow_succ hp.out] at this
  exact (Nat.lt_pow_self hp.out.one_lt).not_ge ((Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.out.one_lt)).trans this)

end ArtinSoluble.C.Zeta.MixedLevelCochains
