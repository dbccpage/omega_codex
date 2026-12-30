import Gln.GaussianModel.Arakelov.Digits.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.ClassNumber

noncomputable section
namespace Arakelov
open Finset Filter NumberField nonZeroDivisors
variable {R L I : Type} [CommRing R] [CommRing L] {u : I → ℕ}

theorem Digits.lift_pow {f : I → L} (h : Digits u f) (π : R →+* L) : ∃ S : Finset L, ∀ᶠ C : ℕ in atTop, ∀ (M : Submodule ℤ R), ∀ D ∈ M, (∀ s ∈ S, ∃ a ∈ M, π a = π D * s) →
    ∃ g, Digits u g ∧ ∀ i, g i ∈ M ^ (C * (u i + 1)) ∧ π (g i) = π D ^ (C * (u i + 1)) * f i := by
  classical
  obtain ⟨r, s, V, c, e, few, hc, short, eq⟩ := h.words
  obtain ⟨B, l⟩ := Short.sum (s := univ) short
  refine ⟨univ.image s, (eventually_ge_atTop B).mono fun C le M D hD h => ?_⟩
  replace l v := (l v).trans (Nat.mul_le_mul_right _ le)
  choose a mem ha using fun j => h (s j) (by simp)
  refine ⟨fun i => ∑ v, c ⟨i, v⟩ • (D ^ (C * (u i + 1) - ∑ j, e ⟨i, v⟩ j) * ∏ j, a j ^ e ⟨i, v⟩ j),
    .univ_sum (hc.smul ((Digits.power D ((Short.succ.mul C).mono (by simp))).mul (.finset_prod fun j _ => .power _ (short j)))) few,
    fun i => ⟨sum_mem fun v _ => zsmul_mem ?_ _, ?_⟩⟩
  · convert Submodule.mul_mem_mul (M.pow_mem_pow hD _) (SetLike.prod_mem_graded (M ^ · : ℕ → _) _ _ fun j _ => M.pow_mem_pow (mem j) (e ⟨i, v⟩ j))
    exact (pow_sub_mul_pow _ (l ⟨i, v⟩)).symm
  · rw [eq, map_sum, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [map_zsmul, map_mul, map_prod, map_pow, ha, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_assoc, pow_sub_mul_pow _ (l ⟨i, v⟩), mul_smul_comm]

theorem Digits.clear [Algebra R L] {f : I → L} (h : Digits u f) (M : Submonoid R) [IsLocalization M L] :
    ∃ D ∈ M, ∃ g, Digits u g ∧ ∀ i, algebraMap R L (g i) = algebraMap R L D ^ (u i + 1) * f i := by
  obtain ⟨S, h⟩ := h.lift_pow (algebraMap R L)
  obtain ⟨C, h⟩ := h.exists
  obtain ⟨D, k⟩ := IsLocalization.exist_integer_multiples_of_finset M S
  obtain ⟨g, h, e⟩ := h ⊤ D trivial (by simpa [IsLocalization.IsInteger, Algebra.smul_def] using k)
  exact ⟨_, pow_mem D.2 C, g, h, fun i => by simp [(e i).2, pow_mul]⟩

theorem Digits.norm_le {f : I → ℂ} (h : Digits u f) : ∃ n, HasFewDigits u n ∧ ∀ i, ‖f i‖ ≤ n i := by
  obtain ⟨S, n, fin, few, h⟩ := h.cost
  obtain ⟨c, l⟩ := (fin.image (⌈‖·‖⌉₊)).bddAbove
  have {f n} (h : HasGeneratedWeightLeCost S f n) : ‖f‖ ≤ n ^ (c + 1) := by
    induction h with
    | mem m => exact Nat.ceil_le.1 (((l ⟨_, m, rfl⟩).trans c.le_succ).trans Nat.lt_two_pow_self.le) |>.trans (by simp)
    | add _ _ a b => push_cast; exact (norm_add_le_of_le a b).trans (pow_add_pow_le (by simp) (by simp) (by simp))
    | mul _ _ a b => simpa [mul_pow] using norm_mul_le_of_le a b
    | le _ l a => exact a.trans (by gcongr)
    | _ => simp [*]
  exact ⟨_, few.pow (c + 1), fun i => mod_cast this (h i)⟩

variable {K : Type} [Field K] [NumberField K]

theorem Digits.of_house {f : I → 𝓞 K} {n} (few : HasFewDigits u n) (l : ∀ i, house (f i : K) ≤ n i) : Digits u f := by
  classical
  obtain ⟨c, h⟩ : ∃ c, ∀ (a : 𝓞 K) i, ‖(((integralBasis K).reindex (equivReindex K).symm).repr a i : ℂ)‖ ≤ c * house (a : K) :=
    ⟨_, house.basis_repr_norm_le_const_mul_house K⟩
  refine (finset_sum fun j _ => (intCast (R := ℤ) (((HasFewDigits.const ⌈c⌉₊).mul few).mono fun i => ?_)).smul (.const _)).congr fun i => (RingOfIntegers.basis K).sum_repr (f i)
  have := (h (f i) ((equivReindex K).symm j)).trans (mul_le_mul (Nat.le_ceil c) (l i) (house_nonneg _) (by simp))
  rw [← Nat.cast_le (α := ℝ)]
  simpa [RingOfIntegers.coe_eq_algebraMap, Nat.cast_natAbs] using! this

theorem Digits.integer {f : I → 𝓞 K} (h : Digits u fun i => (f i : K)) : Digits u f := by
  choose n few l using fun φ : K →+* ℂ => (h.map φ).norm_le
  refine of_house (sum_induction (s := univ) n (HasFewDigits u) (fun _ _ => .add) (.const 0) fun φ _ => few φ) fun i => (canonicalEmbedding.norm_le_iff ..).2 fun φ => (l φ i).trans ?_
  exact mod_cast single_le_sum (f := n) (by simp [Pi.le_def]) (mem_univ φ) i

variable {k : Type} [CommRing k] [IsDomain k] [IsIntegrallyClosed k] [Algebra k K] [IsFractionRing k K]

theorem exists_denominators (y : K) : ∃ a b a' b' : 𝓞 K, a * y = a' ∧ b * y = b' ∧ a + y * b = 1 := by
  obtain ⟨A, e⟩ : ∃ A : FractionalIdeal (𝓞 K)⁰ K, A = 1 + .spanSingleton _ y := ⟨_, rfl⟩
  have one : (1 : K) ∈ A := e ▸ (FractionalIdeal.mem_add ..).2 ⟨1, FractionalIdeal.one_mem_one _, 0, FractionalIdeal.zero_mem _, add_zero _⟩
  have mem : y ∈ A := e ▸ (FractionalIdeal.mem_add ..).2 ⟨0, FractionalIdeal.zero_mem _, y, FractionalIdeal.mem_spanSingleton_self _ _, zero_add _⟩
  have ne : A ≠ 0 := fun z => by simp [z] at one
  have int (c) (m : c ∈ A⁻¹) : ∃ a a' : 𝓞 K, a = c ∧ c * y = a' := by
    rw [FractionalIdeal.mem_inv_iff ne] at m
    obtain ⟨a, p⟩ := (FractionalIdeal.mem_one_iff _).1 (m _ one)
    obtain ⟨b, q⟩ := (FractionalIdeal.mem_one_iff _).1 (m _ mem)
    exact ⟨a, b, p.trans (mul_one c), q.symm⟩
  have : (1 : K) ∈ A⁻¹ + .spanSingleton _ y * A⁻¹ := by rw [← one_add_mul, ← e, mul_inv_cancel₀ ne]; exact FractionalIdeal.one_mem_one _
  obtain ⟨_, p, _, q, s⟩ := (FractionalIdeal.mem_add ..).1 this
  obtain ⟨_, q', rfl⟩ := FractionalIdeal.mem_singleton_mul.1 q
  obtain ⟨a, a', rfl, p⟩ := int _ p; obtain ⟨b, b', rfl, q⟩ := int _ q'
  exact ⟨a, b, a', b', p, q, s⟩

theorem exists_generator [IsDedekindDomain L] [Ring.HasFiniteQuotients L] [Finite (ClassGroup L)] (ι : L →+* R) {M : L} (ne : M ≠ 0) :
    ∃ β, IsUnit (ι β) ∧ ∀ (J : Ideal L) (n : ℕ), J.map ι = ⊤ → M ^ n ∈ J → β ^ n ∈ J := by
  obtain ⟨s, mem⟩ := ((Ring.HasFiniteQuotients.finite_setOfPred_mem M ne).sep (·.map ι = ⊤)).exists_finset
  obtain ⟨n, β, h⟩ : ∃ (n : ℕ) (β : _), (∏ J ∈ s, J) ^ (n + 1) = Ideal.span {β} := by
    have m : ∏ J ∈ s, J ∈ (Ideal L)⁰ := prod_mem fun J m => mem_nonZeroDivisors_of_ne_zero fun z => ne (z.le ((mem J).1 m).1)
    generalize ∏ J ∈ s, J = J at m
    obtain ⟨n, e⟩ := Nat.exists_eq_add_one.2 (Nat.card_pos (α := ClassGroup L))
    have := pow_card_eq_one' (x := ClassGroup.mk0 ⟨J, m⟩)
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff, e] at this
    exact ⟨n, this.1⟩
  refine ⟨β, ?_, fun J r top m => ?_⟩
  · rw [← Ideal.span_singleton_eq_top, ← Set.image_singleton, ← Ideal.map_span, ← h, Ideal.map_pow, ← Ideal.mapHom_apply, map_prod, prod_eq_one] <;> simp [mem]
  have : β ∈ Ideal.span {M} ⊔ J := (Ideal.prod_le_inf.trans (inf_le (f := id) ((mem _).2 ⟨Ideal.mem_sup_left (by simp), by simp [Ideal.map_sup, top]⟩)))
    (Ideal.pow_le_self n.succ_ne_zero (h.ge (by simp)))
  obtain ⟨c, b, hb, rfl⟩ := Ideal.mem_span_singleton_sup.1 this
  rw [← Ideal.Quotient.eq_zero_iff_mem] at m hb ⊢
  rw [map_pow, map_add, hb, add_zero, map_mul, mul_pow, ← map_pow _ M, m, mul_zero]

variable (k K) in
theorem exists_integers : ∃ ι : 𝓞 K →+* k, (∀ a, algebraMap k K (ι a) = a) ∧
    ∀ M ≠ (0 : 𝓞 K), ∃ β, IsUnit (ι β) ∧ ∀ (n : ℕ) y, ι M ^ n * y ∈ ι.range → ι β ^ n * y ∈ ι.range := by
  have inj := IsFractionRing.injective k K
  choose j e using fun a : 𝓞 K => IsIntegrallyClosed.algebraMap_eq_of_integral (R := k) (RingOfIntegers.isIntegral_coe a).tower_top
  obtain ⟨ι, e⟩ : ∃ ι : 𝓞 K →+* k, ∀ a, algebraMap k K (ι a) = a := ⟨⟨⟨⟨j, inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩, inj (by simp [e]), fun _ _ => inj (by simp [e])⟩, e⟩
  refine ⟨ι, e, fun M ne => (exists_generator ι ne).imp fun β h => ⟨h.1, fun r y => ?_⟩⟩
  obtain ⟨J, mem⟩ : ∃ J : Ideal (𝓞 K), ∀ c, c ∈ J ↔ ι c * y ∈ ι.range := ⟨⟨⟨⟨{c | ι c * y ∈ ι.range}, fun a b => by simpa only [Set.mem_ofPred, map_add, add_mul] using add_mem a b⟩,
    ⟨0, by simp⟩⟩, fun c _ ⟨a, e⟩ => ⟨c * a, by simp [e, mul_assoc]⟩⟩, fun _ => .rfl⟩
  simp only [← map_pow, ← mem]
  obtain ⟨a, b, a', b', p, q, s⟩ := exists_denominators (algebraMap k K y)
  refine h.2 J r ?_
  rw [Ideal.eq_top_iff_one, show 1 = ι a + y * ι b from inj (by simp [e, s])]
  exact add_mem (J.mem_map_of_mem ι ((mem _).2 ⟨a', inj (by simp [e, p])⟩)) (Ideal.mul_mem_left _ _ (J.mem_map_of_mem ι ((mem _).2 ⟨b', inj (by simp [e, q])⟩)))

theorem Digits.of_algebraMap {f : I → k} (h : Digits u fun i => algebraMap k K (f i)) : Digits u f := by
  obtain ⟨ι, e, split⟩ := exists_integers K k
  obtain ⟨M, ne, g, -, p⟩ := h.clear (𝓞 K)⁰
  obtain ⟨β, unit, q⟩ := split M (nonZeroDivisors.ne_zero ne)
  choose w q using fun i => q (u i + 1) (f i) ⟨g i, IsFractionRing.injective k K (by simpa [e] using p i)⟩
  have : Digits u w := .integer (((Digits.power (β : K) .succ).mul h).congr fun i => by simp [← e, q])
  exact ((Digits.power unit.unit⁻¹.1 .succ).mul (this.map ι)).congr fun i => by simp [q, ← mul_assoc, ← mul_pow]

variable (K) in
include K in
theorem exists_residue (f : I → k) {D : k} (ne : D ≠ 0) : ∃ g, Digits u g ∧ ∀ i, D ^ (u i + 1) ∣ f i - g i := by
  obtain ⟨ι, e, split⟩ := exists_integers K k
  have inj := IsFractionRing.injective k K
  obtain ⟨M, ne, dvd⟩ : ∃ M : ℤ, M ≠ 0 ∧ D ∣ M := (((isAlgebraic_algebraMap_iff inj).1
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (.of_finite ℚ _))).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ne))
  have key (y : k) (n : ℕ) : ∃ w, (M ^ n : k) ∣ y - ι w := by
    obtain ⟨⟨a, c⟩, p⟩ := IsLocalization.surj (𝓞 K)⁰ (algebraMap k K y)
    obtain ⟨β, unit, q⟩ := split c (by simp)
    obtain ⟨w, q⟩ := q 1 y ⟨a, inj (by simpa [e, mul_comm] using p.symm)⟩
    have := Ring.HasFiniteQuotients.finiteQuotient (I := .span {(M ^ n : 𝓞 K)}) (by simp [ne])
    obtain ⟨a, b, l, r⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := fun a : ℕ => Ideal.Quotient.mk (.span {(M ^ n : 𝓞 K)}) (β ^ a)) (by simp)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt l
    refine ⟨β ^ b * w, (unit.pow a).dvd_mul_left.1 ?_⟩
    convert (map_dvd ι (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 r))).mul_right y using 1 <;> simp [q]; ring
  choose w h using fun i => key (f i) (u i + 1)
  let b := RingOfIntegers.basis K
  refine ⟨fun i => ∑ j, ((b.repr (w i) j % M ^ (u i + 1) : ℤ) : k) * ι (b j), .finset_sum fun j _ => (Digits.intCast ⟨M.natAbs, fun i => ?_⟩).mul (.const _),
    fun i => (pow_dvd_pow_of_dvd dvd _).trans (sub_add_sub_cancel _ (ι (w i)) _ ▸ (h i).add ?_)⟩
  · have p := pow_ne_zero (u i + 1) ne
    have := Int.emod_lt (b.repr (w i) j) p; have := Int.emod_nonneg (b.repr (w i) j) p
    rw [← Int.natAbs_pow]; dsimp only; omega
  nth_rw 1 [← b.sum_repr (w i)]
  simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast, ← sum_sub_distrib, ← sub_mul]
  exact dvd_sum fun j _ => .mul_right (by simpa using map_dvd (Int.castRingHom k) (Int.dvd_self_sub_emod (x := b.repr (w i) j) (m := M ^ (u i + 1)))) _

end Arakelov
