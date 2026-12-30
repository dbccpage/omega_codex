import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.Counting.Part04

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂.H
open NumberField ProPGrothendieck.MeasureValuedCocycles Finset
variable {l : ℕ} [hl : Fact l.Prime] {K : Type} [Field K] [NumberField K]
def HasPrimeFactorsIn (T : Finset (Ideal (𝓞 K))) (x : 𝓞 K) : Prop := x ≠ 0 ∧ ∀ v : Ideal (𝓞 K), v.IsMaximal → x ∈ v → v ∈ T
omit [NumberField K] in
theorem Ti_prod_pow {T : Finset (Ideal (𝓞 K))} {ι : Type} [Fintype ι] {x : ι → 𝓞 K} (h : ∀ i, HasPrimeFactorsIn T (x i)) (a : ι → ℕ) : HasPrimeFactorsIn T (∏ i, x i ^ a i) :=
  ⟨prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h i).1, fun v m o => let ⟨i, _, e⟩ := (Ideal.IsPrime.prod_mem_iff (hp := m.isPrime)).1 o; (h i).2 v m (m.isPrime.mem_of_pow_mem _ e)⟩
theorem om_span_prod_pow {A ι : Type} [CommGroup A] (d : Ideal (𝓞 K) → A) (s : Finset ι) {x : ι → 𝓞 K} (h : ∀ i, x i ≠ 0) (a : ι → ℕ) : om d (Ideal.span {∏ i ∈ s, x i ^ a i}) = ∏ i ∈ s, om d (Ideal.span {x i}) ^ a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [idealExtension_top₂]
  | insert i s n k => rw [prod_insert n, prod_insert n, ← Ideal.span_singleton_mul_span_singleton, idealExtension_mul₂ d (by simp [h]) (by simp [prod_eq_zero_iff, h]), k, ← Ideal.span_singleton_pow, idealExtension_pow]
omit [NumberField K] in
theorem exists_ringOfIntegers_pow_eq_of_eq_pow {x : 𝓞 K} {y : K} (h : (x : K) = y ^ l) : ∃ z : 𝓞 K, x = z ^ l :=
  ⟨⟨y, .of_pow hl.out.pos (h ▸ x.isIntegral_coe)⟩, RingOfIntegers.ext (h.trans (map_pow (algebraMap (𝓞 K) K) ⟨y, _⟩ l).symm)⟩
theorem exists_hasPrimeFactorsIn_independent_mod_powers [IsTotallyComplex K] {ζ : K} (z : IsPrimitiveRoot ζ l) (T : Finset (Ideal (𝓞 K))) (hT : ∀ q ∈ T, q.IsMaximal) : ∃ x : Fin (InfinitePlace.nrComplexPlaces K + T.card) → 𝓞 K,
    (∀ i, HasPrimeFactorsIn T (x i)) ∧ ∀ (a : _ → ℕ) (y : K), (∏ i, x i ^ a i : 𝓞 K) = y ^ l → ∀ i, l ∣ a i := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [show _ + _ = Units.rank K + 1 by
      have := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
      have := Fintype.card_pos (α := InfinitePlace K)
      have := IsTotallyComplex.nrRealPlaces_eq_zero K
      rw [Units.rank, card_empty]; omega]
    obtain ⟨t, ht⟩ := IsCyclic.exists_monoid_generator (α := Units.torsion K)
    let u : Fin (Units.rank K + 1) → (𝓞 K)ˣ := Fin.cons t.1 (Units.fundSystem K)
    refine ⟨fun i => u i, fun i => ⟨(u i).ne_zero, fun v m o => (m.ne_top (v.eq_top_of_isUnit_mem o (u i).isUnit)).elim⟩, fun a y e => ?_⟩
    obtain ⟨y, e⟩ := exists_ringOfIntegers_pow_eq_of_eq_pow e
    obtain ⟨y, rfl⟩ := (isUnit_pow_iff hl.out.ne_zero).1 (e ▸ IsUnit.prod_univ_iff.2 fun i => (u i).isUnit.pow _)
    obtain ⟨⟨s, b⟩, f, -⟩ := Units.exist_unique_eq_mul_prod K y
    obtain ⟨k, rfl⟩ := ht s
    have := (Units.exist_unique_eq_mul_prod K (y ^ l)).unique (y₁ := (t ^ a 0, fun i => a i.succ)) (y₂ := ((t ^ k) ^ l, fun i => b i * l))
      (Units.ext (by simpa [u, Fin.prod_univ_succ] using e.symm)) (by rw [f, mul_pow, ← prod_pow]; simp [zpow_mul])
    refine Fin.cases ?_ fun i => Int.natCast_dvd_natCast.1 ⟨b i, (congrFun (congrArg Prod.snd this) i).trans (mul_comm _ _)⟩
    have z' := z.toInteger_isPrimitiveRoot
    have zu := z'.isUnit_unit hl.out.ne_zero
    obtain ⟨j, o⟩ := ht ⟨_, (CommGroup.mem_torsion _).2 (isOfFinOrder_iff_pow_eq_one.2 ⟨l, hl.out.pos, zu.pow_eq_one⟩)⟩
    refine zu.dvd_of_pow_eq_one _ ?_ |> fun h : l ∣ orderOf t => (((pow_eq_pow_iff_modEq.1 ((congrArg Prod.fst this).trans (pow_mul t k l).symm)).of_dvd h).dvd_iff dvd_rfl).2 (dvd_mul_left l k)
    refine (congrArg (fun s : Units.torsion K => s.1 ^ orderOf t) o).symm.trans ?_
    rw [← Subgroup.coe_pow, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow, Subgroup.coe_one]
  | insert q T n i =>
    obtain ⟨x, x1, x2⟩ := i fun v o => hT v (mem_insert_of_mem o)
    have m := hT q (mem_insert_self q T)
    let o : 𝓞 K → ℤ := fun y => (om (fun v => Multiplicative.ofAdd (if v = q then 1 else 0)) (Ideal.span {y})).toAdd
    have : ∃ k, ∃ y, HasPrimeFactorsIn (insert q T) y ∧ ¬ (l : ℤ) ^ k ∣ o y := by
      let q' : nonZeroDivisors (Ideal (𝓞 K)) := ⟨q, mem_nonZeroDivisors_of_ne_zero (ringOfIntegers_ne_bot_of_isMaximal m)⟩
      obtain ⟨y, e⟩ := (ClassGroup.mk0_eq_one_iff (q' ^ Fintype.card (ClassGroup (𝓞 K))).2).1 ((map_pow ClassGroup.mk0 q' _).trans pow_card_eq_one)
      have e : Ideal.span {y} = q ^ Fintype.card (ClassGroup (𝓞 K)) := e.symm
      refine ⟨Fintype.card (ClassGroup (𝓞 K)), y, ⟨fun z => pow_ne_zero _ (ringOfIntegers_ne_bot_of_isMaximal m) (e.symm.trans (by simp [z])), fun v a b => m.eq_of_le a.ne_top (a.isPrime.le_of_pow_le (e.ge.trans ((Ideal.span_singleton_le_iff_mem _).2 b))) ▸ mem_insert_self q T⟩, fun d => ?_⟩
      simp only [o, e, idealExtension_pow, om_of_isMaximal _ m, if_true, toAdd_pow, toAdd_ofAdd, nsmul_one] at d
      exact (Nat.le_of_dvd Fintype.card_pos (by exact_mod_cast d)).not_gt (Nat.lt_pow_self hl.out.one_lt)
    obtain ⟨y, y1, y2⟩ := Nat.find_spec this
    have mn := fun k => Nat.find_min this (m := k)
    generalize Nat.find this = k at y2 mn
    obtain _ | k := k
    · simp at y2
    rw [card_insert_of_notMem n, ← add_assoc]
    have ti : ∀ i, HasPrimeFactorsIn (insert q T) (Fin.cons (α := fun _ => 𝓞 K) y x i) := Fin.cases y1 fun i => ⟨(x1 i).1, fun v a b => mem_insert_of_mem ((x1 i).2 v a b)⟩
    refine ⟨Fin.cons y x, ti, fun a w e => ?_⟩
    obtain ⟨w', e'⟩ := exists_ringOfIntegers_pow_eq_of_eq_pow e
    have t := e' ▸ Ti_prod_pow ti a
    obtain ⟨c, hc⟩ : l ∣ a 0 := by_contra fun h => y2 ((Nat.Coprime.cast (R := ℤ) (hl.out.coprime_iff_not_dvd.2 h)).pow_left.dvd_of_dvd_mul_left (by
      have := congrArg o e'
      have z : ∀ i, om (fun v => Multiplicative.ofAdd (if v = q then (1 : ℤ) else 0)) (Ideal.span {x i}) = 1 := fun i => idealExtension_mem_subgroup _ ⊥ fun v a b =>
        congrArg Multiplicative.ofAdd (if_neg fun e : v = q => n (e ▸ (x1 i).2 v a ((Ideal.span_singleton_le_iff_mem _).1 b)))
      simp only [o, om_span_prod_pow _ _ fun i => (ti i).1, ← Ideal.span_singleton_pow, idealExtension_pow, toAdd_pow, nsmul_eq_mul] at this
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, z, one_pow, prod_const_one, mul_one, toAdd_pow, nsmul_eq_mul] at this
      rw [this, pow_succ']
      exact mul_dvd_mul_left _ (not_not.1 fun s => mn k k.lt_succ_self ⟨w', ⟨fun z => t.1 (by rw [z, zero_pow hl.out.ne_zero]), fun v a b => t.2 v a (v.pow_mem_of_mem b _ hl.out.pos)⟩, s⟩)))
    refine Fin.cases ⟨c, hc⟩ (x2 (fun i => a i.succ) (w / y ^ c) ?_)
    rw [div_pow, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ (RingOfIntegers.coe_ne_zero_iff.2 y1.1))), ← e, Fin.prod_univ_succ, hc]
    simp [← pow_mul, mul_comm]
theorem exists_primes_determining_ideal_character : ∃ T : Finset (Ideal (𝓞 K)), (∀ q ∈ T, q.IsMaximal ∧ IsNonzeroCoprimeIdeal l q) ∧ ∀ (d d' : Ideal (𝓞 K) → Multiplicative (ZMod l)), TrivialOffCoprimeMaximal l d → TrivialOffCoprimeMaximal l d' → (∀ q ∈ T, d q = d' q) →
    (∀ ν, IsNonzeroCoprimeIdeal l (Ideal.span {ν}) → om d (Ideal.span {ν}) = om d' (Ideal.span {ν})) → d = d' := by
  classical
  have : ∀ d : Ideal (𝓞 K) → Multiplicative (ZMod l), TrivialOffCoprimeMaximal l d ∧ d ≠ 1 → ∃ q, (q.IsMaximal ∧ IsNonzeroCoprimeIdeal l q) ∧ d q ≠ 1 := fun d a => by_contra fun n => a.2 (funext fun q => by_contra fun e => e (a.1 q fun b => n ⟨q, b, e⟩))
  choose! q q1 q2 using this
  refine ⟨((finite_trivialOffCoprimeMaximal (l := l) (K := K)).toFinset.erase 1).image q, fun _ o => ?_, fun d d' a b c e => mul_inv_eq_one.1 (by_contra fun n => ?_)⟩
  · obtain ⟨d, a, rfl⟩ := mem_image.1 o
    exact q1 d ⟨((Set.Finite.mem_toFinset _).1 (mem_erase.1 a).2).1, (mem_erase.1 a).1⟩
  have k : TrivialOffCoprimeMaximal l (d * d'⁻¹) := fun I o => mul_inv_eq_one.2 ((a I o).trans (b I o).symm)
  exact q2 _ ⟨k, n⟩ (mul_inv_eq_one.2 (c _ (mem_image_of_mem q (mem_erase.2 ⟨n, (Set.Finite.mem_toFinset _).2 ⟨k, fun ν o =>
    (om_mul_fun d _ _).trans (mul_inv_eq_one.2 (e ν o) ▸ congrArg _ (idealExtension_map invMonoidHom d' _))⟩⟩))))
theorem pow_card_mul_encard_le {ι W X Y : Type} [Fintype ι] [AddCommGroup W] [Module (ZMod l) W] [Finite W] (w : ι → W) {A : Set X} {B : Set Y} (f : Y → W →+ ZMod l) (f1 : B.InjOn f) (f2 : ∀ y ∈ B, ∀ i, f y (w i) = 0)
    (g : (ι → ZMod l) → X) (g1 : Function.Injective g) (g2 : ∀ a : ι → ZMod l, ∑ i, (a i).val • w i = 0 → g a ∈ A) : (l : ℕ∞) ^ Fintype.card ι * B.encard ≤ Nat.card W * A.encard := by
  let φ := Fintype.linearCombination (ZMod l) w
  have c : ∀ {V : Type} [AddCommGroup V] [Module (ZMod l) V] [Finite V] (P : Submodule (ZMod l) V), (P : Set V).encard = (l ^ Module.finrank (ZMod l) P : ℕ) := fun P => by
    rw [← (Set.toFinite _).cast_ncard_eq, ← Nat.card_coe_set_eq]
    exact congrArg _ ((Module.natCard_eq_pow_finrank (K := ZMod l) (V := P)).trans (by rw [Nat.card_zmod]))
  have : Finite (Module.Dual (ZMod l) W) := .of_injective _ DFunLike.coe_injective
  have a := (Set.encard_le_encard_of_injOn (f := fun y => (f y).toZModLinearMap l) (t := φ.range.dualAnnihilator) (fun y o => (Submodule.mem_dualAnnihilator _).2 (by
    rintro _ ⟨a, rfl⟩
    simp [φ, Fintype.linearCombination_apply, f2 y o])) fun y o y' o' e => f1 o o' (AddMonoidHom.toZModLinearMap_injective l e)).trans_eq (c _)
  have b := (c φ.ker).ge.trans (Set.encard_le_encard_of_injOn (fun a o => g2 a (by simpa [φ, Fintype.linearCombination_apply, ← Nat.cast_smul_eq_nsmul (ZMod l)] using o)) g1.injOn)
  refine (mul_le_mul_right a _).trans (le_trans (Eq.le ?_) (mul_le_mul_right b _))
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq φ.range
  have := φ.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at this
  rw [Module.natCard_eq_pow_finrank (K := ZMod l), Nat.card_zmod, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← pow_add, ← pow_add]
  rw [← this, add_right_comm]
  exact congrArg (fun n => ((l ^ (n + _) : ℕ) : ℕ∞)) h1
end ProPGrothendieck.NumberFieldCase₂.H
