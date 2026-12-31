import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.A.H Finsupp Module
open scoped Classical
variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {Q : Type} {W : Q → ValuationSubring E} {s : Q → E} {r : Q → E →ₗ[k] k} {K : IntermediateField k E}
theorem eq_add_card_strict_steps_of_step_le_one (a : ℕ → ℕ) (h : ∀ j, a j ≤ a (j + 1) ∧ a (j + 1) ≤ a j + 1) (N : ℕ) : a N = a 0 + ((Finset.range N).filter fun j => a j < a (j + 1)).card := by
  induction N with
  | zero => simp
  | succ N i =>
    have := h N
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with c
    · rw [Finset.card_insert_of_notMem (by simp)]; omega
    · omega
def boundedPolesSubmodule (K' : Submodule k E) (hL : ∀ q, p2L (W q) (s q) (r q)) (D : Q →₀ ℤ) : Submodule k E where
  carrier := {a | a ∈ K' ∧ ∀ q, a * s q ^ D q ∈ W q}
  add_mem' a b := ⟨add_mem a.1 b.1, fun q => by rw [add_mul]; exact add_mem (a.2 q) (b.2 q)⟩
  zero_mem' := ⟨zero_mem _, fun _ => by simp⟩
  smul_mem' c _ a := ⟨K'.smul_mem c a.1, fun q => by rw [smul_mul_assoc]; exact (hL q).sm c (a.2 q)⟩
variable (hL : ∀ q, p2L (W q) (s q) (r q)) {D D' A : Q →₀ ℤ} {a : E}
variable (hc : ∀ a ∈ K, (∀ q, a ∈ W q) → ∃ c, a = algebraMap k E c)
include hc
theorem riemannRochSpace_zero_eq_span_one : riemannRochSpaceOfDivisor K hL 0 = Submodule.span k {1} := by
  refine le_antisymm (fun a m => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨one_mem _, by simp⟩)
  obtain ⟨c, rfl⟩ := hc a m.1 fun q => by simpa using m.2 q
  exact Submodule.mem_span_singleton.2 ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩
theorem finite_riemannRochSpace_of_places (D : Q →₀ ℤ) : Module.Finite k (riemannRochSpaceOfDivisor K hL D) :=
  have := (finrank_riemannRochSpace_add_degree_le (K := K) hL (le_sup_right : (0 : Q →₀ ℤ) ≤ D ⊔ 0) (by rw [riemannRochSpace_zero_eq_span_one hL hc]; infer_instance)).1
  Submodule.finiteDimensional_of_le (riemannRochSpace_mono₂ hL (le_sup_left : D ≤ D ⊔ 0))
theorem finrank_riemannRochSpace_le_degree_add_one (l : 0 ≤ D) : (finrank k (riemannRochSpaceOfDivisor K hL D) : ℤ) ≤ D.degree + 1 := by
  have := (finrank_riemannRochSpace_add_degree_le (K := K) hL l (finite_riemannRochSpace_of_places hL hc 0)).2
  rw [riemannRochSpace_zero_eq_span_one hL hc, finrank_span_singleton one_ne_zero, map_zero] at this
  omega
section
variable {n : ℕ} (K' : Submodule k E) (o1 : (1 : E) ∈ K') (T : E →ₗ[k] (Fin n → k)) (hT : ∀ a ∈ K', T a = 0 → a ∈ K)
  (pp : ∀ z (j : ℕ), ∃ φ ∈ K', ∀ q, φ - (Pi.single z ((s z)⁻¹ ^ (j + 1)) : Q → E) q ∈ W q)
include o1 hT pp
theorem riemann_inequality_of_nonneg_divisor (l : 0 ≤ D) : D.degree + 1 ≤ finrank k (riemannRochSpaceOfDivisor K hL D) + n := by
  obtain ⟨Y, y, f, d⟩ : ∃ Y ≤ boundedPolesSubmodule K' hL D, Module.Finite k Y ∧ D.degree + 1 ≤ finrank k Y := by
    refine finsupp_induction_add_single (fun D => ∃ Y ≤ boundedPolesSubmodule K' hL D, Module.Finite k Y ∧ D.degree + 1 ≤ finrank k Y)
      ⟨Submodule.span k {1}, (Submodule.span_singleton_le_iff_mem _ _).2 ⟨o1, by simp⟩, inferInstance, by simp [finrank_span_singleton]⟩ (fun D l z ⟨Y, y, f, d⟩ => ?_) l
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (l z)
    obtain ⟨φ, m, e⟩ := pp z j
    have s0 := (hL z).ne
    have n : φ ∉ Y := fun o => (hL z).s0 (by
      convert sub_mem ((y o).2 z) (mul_mem (e z) (pow_mem (hL z).s1 j)) using 1
      simp only [Pi.single_eq_same, hj, zpow_natCast, inv_pow]; field_simp; ring)
    refine ⟨Y ⊔ Submodule.span k {φ}, sup_le (fun a o => ⟨(y o).1, fun q => mul_zpow_mem_of_le (hL q) ((y o).2 q) (by simp [single_apply]; split_ifs <;> simp)⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨m, fun q => ?_⟩), inferInstance, ?_⟩
    · by_cases c : z = q
      · subst c
        convert add_mem (mul_mem (e z) (pow_mem (hL z).s1 (j + 1))) (one_mem _) using 1
        simp only [Finsupp.add_apply, single_eq_same, Pi.single_eq_same, hj, inv_pow]
        rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by simp, zpow_natCast]; field_simp; ring
      · have := e q
        rw [Pi.single_eq_of_ne (Ne.symm c), sub_zero] at this
        exact mul_zpow_mem_of_le (hL q) (n := 0) (by simpa using this) (by simpa [single_apply, c] using l q)
    · have := Submodule.finrank_lt_finrank_of_lt ((le_sup_left : Y ≤ Y ⊔ Submodule.span k {φ}).lt_of_ne fun o =>
        n (o.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self φ))))
      rw [map_add, degree_single]
      omega
  have := finite_riemannRochSpace_of_places hL hc D
  have h1 := (T.domRestrict Y).finrank_range_add_finrank_ker
  have h2 : finrank k (LinearMap.range (T.domRestrict Y)) ≤ n := (Submodule.finrank_le _).trans (by simp)
  have h3 : finrank k (LinearMap.ker (T.domRestrict Y)) ≤ finrank k (riemannRochSpaceOfDivisor K hL D) := by
    rw [← Submodule.finrank_map_subtype_eq Y (LinearMap.ker (T.domRestrict Y))]
    exact Submodule.finrank_mono (by rintro _ ⟨a, m, rfl⟩; exact ⟨hT _ (y a.2).1 m, (y a.2).2⟩)
  omega
theorem degree_add_one_le_finrank_riemannRochSpace_add (D : Q →₀ ℤ) : D.degree + 1 ≤ finrank k (riemannRochSpaceOfDivisor K hL D) + n := by
  have u := (finrank_riemannRochSpace_add_degree_le (K := K) hL (le_sup_left : D ≤ D ⊔ 0) (finite_riemannRochSpace_of_places hL hc D)).2
  have v := riemann_inequality_of_nonneg_divisor hL hc K' o1 T hT pp (le_sup_right : 0 ≤ D ⊔ 0)
  omega
end
variable {n : ℕ} (rm : ∀ D : Q →₀ ℤ, D.degree + 1 ≤ finrank k (riemannRochSpaceOfDivisor K hL D) + n)
include rm
theorem degree_principal_divisor_le (m : a ∈ K) (a0 : a ≠ 0) (e : ∀ q, (W q).valuation a = (W q).valuation (s q) ^ A q) : A.degree ≤ n := by
  have u := finrank_riemannRochSpace_le_degree_add_one hL hc (le_sup_right : 0 ≤ (-A) ⊔ 0)
  have v := rm ((-A) ⊔ 0 + A)
  rw [← finrank_riemannRochSpace_add_principal hL m a0 e, map_add] at v
  omega
theorem degree_principal_divisor_eq_zero_of_valuation (m : a ∈ K) (a0 : a ≠ 0) (e : ∀ q, (W q).valuation a = (W q).valuation (s q) ^ A q) : A.degree = 0 := by
  have u := degree_principal_divisor_le hL hc rm (pow_mem m (n + 1)) (pow_ne_zero _ a0) (A := (n + 1) • A) fun q => by
    rw [map_pow, e, Finsupp.smul_apply, ← zpow_natCast, ← zpow_mul, mul_comm, nsmul_eq_mul]
  have v := degree_principal_divisor_le hL hc rm (pow_mem (inv_mem m) (n + 1)) (pow_ne_zero _ (inv_ne_zero a0)) (A := (n + 1) • -A) fun q => by
    rw [map_pow, map_inv₀, e, Finsupp.smul_apply, Finsupp.neg_apply, ← zpow_neg, ← zpow_natCast, ← zpow_mul, mul_comm, nsmul_eq_mul]
  rw [map_nsmul, nsmul_eq_mul] at u v
  rw [map_neg] at v
  push_cast at u v
  by_contra h
  rcases lt_or_gt_of_ne h with h | h <;> nlinarith
omit hc rm in
theorem mem_riemannRochSpace_single_iff₂ {y : Q} {j : ℤ} {f : E} : f ∈ riemannRochSpaceOfDivisor K hL (single y j) ↔ f ∈ K ∧ f * s y ^ j ∈ W y ∧ ∀ z ≠ y, f ∈ W z := by
  refine ⟨fun m => ⟨m.1, by simpa using m.2 y, fun z o => by simpa [single_apply, Ne.symm o] using m.2 z⟩, fun ⟨a, b, c⟩ => ⟨a, fun q => ?_⟩⟩
  by_cases h : q = y
  · subst h; simpa using b
  · simpa [single_apply, Ne.symm h] using c q h
theorem form_order_eq_two_mul_sub_two {y : Q} {δ : Q → E} {ω : E} {e : ℤ} (n2 : 2 ≤ n) (wK : ω ∈ K) (RS : ∀ u ∈ K, (∀ z ≠ y, u / δ z ∈ W z) → r y (u / δ y) = 0)
    (h1 : ∀ z ≠ y, (W z).valuation (ω / δ z) = 1) (h2 : (W y).valuation (ω / δ y) = (W y).valuation (s y) ^ e)
    {m : Fin n → E} (mK : ∀ i, m i ∈ K) (mW : ∀ i z, m i / δ z ∈ W z) (li : LinearIndependent k m) : e = 2 * n - 2 := by
  have s0 := (hL y).ne
  have v0 : (W y).valuation (s y) ≠ 0 := (map_ne_zero _).2 s0
  have q0 : ω / δ y ≠ 0 := fun o => zpow_ne_zero e v0 (by rw [← h2, o, map_zero])
  have w0 : ω ≠ 0 := fun o => q0 (by rw [o, zero_div])
  have t1 : ∀ (f : E) (j : ℤ), f * (ω / δ y) * s y ^ j ∈ W y ↔ f * s y ^ (e + j) ∈ W y := fun f j => by
    rw [← (W y).valuation_le_one_iff, ← (W y).valuation_le_one_iff, zpow_add₀ s0]
    simp only [map_mul, h2, map_zpow₀, mul_assoc]
  have key : ∀ f ∈ K, (∀ z ≠ y, f ∈ W z) → f * s y ^ (e + 1) ∈ W y → f * s y ^ e ∈ W y := fun f fK o u => by
    have := (hL y).step (b := f * (ω / δ y)) (by simpa using (t1 f 1).2 u)
    rw [← mul_div_assoc, RS _ (mul_mem fK wK) fun z c => by rw [mul_div_assoc]; exact mul_mem (o z c) (((W z).valuation_le_one_iff _).1 (h1 z c).le), zero_smul, sub_zero, mul_div_assoc] at this
    simpa using (t1 f 0).1 (by simpa using this)
  have fin := finite_riemannRochSpace_of_places (K := K) hL hc
  have hA : finrank k (riemannRochSpaceOfDivisor K hL (single y (e + 1))) ≤ finrank k (riemannRochSpaceOfDivisor K hL (single y e)) := Submodule.finrank_mono fun f o => by
    obtain ⟨a, b, c⟩ := (mem_riemannRochSpace_single_iff₂ hL).1 o
    exact (mem_riemannRochSpace_single_iff₂ hL).2 ⟨a, key f a c b, c⟩
  have hB : n ≤ finrank k (riemannRochSpaceOfDivisor K hL (single y e)) := by
    have l1 : LinearIndependent k fun i => ω⁻¹ * m i := li.map' (LinearMap.mulLeft k ω⁻¹) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (inv_ne_zero w0)))
    have l2 : ∀ i, ω⁻¹ * m i ∈ riemannRochSpaceOfDivisor K hL (single y e) := fun i => (mem_riemannRochSpace_single_iff₂ hL).2 ⟨mul_mem (inv_mem wK) (mK i), ?_, fun z c => ?_⟩
    · have l3 : LinearIndependent k fun i => (⟨_, l2 i⟩ : riemannRochSpaceOfDivisor K hL (single y e)) := .of_comp (riemannRochSpaceOfDivisor K hL (single y e)).subtype l1
      simpa using l3.fintype_card_le_finrank
    · have := (t1 (ω⁻¹ * m i) 0).1 (by
        convert mW i y using 1
        have : δ y ≠ 0 := fun o => q0 (by rw [o, div_zero])
        rw [zpow_zero]; field_simp)
      simpa using this
    · have d0 : ω / δ z ≠ 0 := fun o => by simpa [o] using h1 z c
      convert mul_mem (mW i z) ((valuation_eq_one_iff_mem_and_inv_mem₇ d0).1 (h1 z c)).2 using 1
      have : δ z ≠ 0 := fun o => d0 (by rw [o, div_zero])
      field_simp
  have hR := rm (single y (e + 1))
  rw [degree_single] at hR
  have z1 : finrank k (riemannRochSpaceOfDivisor K hL (single y ((0 : ℕ) : ℤ))) = 1 := by rw [Nat.cast_zero, single_zero, riemannRochSpace_zero_eq_span_one hL hc, finrank_span_singleton one_ne_zero]
  obtain ⟨e', rfl⟩ : ∃ e' : ℕ, e = e' := ⟨e.toNat, (Int.toNat_of_nonneg (by
    by_contra c
    have := Submodule.finrank_mono (riemannRochSpace_mono₂ (K := K) hL (single_mono (show e ≤ ((0 : ℕ) : ℤ) by simp; omega) : single y e ≤ single y _))
    omega)).symm⟩
  have st : ∀ j : ℕ, finrank k (riemannRochSpaceOfDivisor K hL (single y (j : ℤ))) ≤ finrank k (riemannRochSpaceOfDivisor K hL (single y ((j + 1 : ℕ) : ℤ))) ∧
      finrank k (riemannRochSpaceOfDivisor K hL (single y ((j + 1 : ℕ) : ℤ))) ≤ finrank k (riemannRochSpaceOfDivisor K hL (single y (j : ℤ))) + 1 := fun j => by
    have l : single y (j : ℤ) ≤ single y ((j + 1 : ℕ) : ℤ) := single_mono (by simp)
    have := (finrank_riemannRochSpace_add_degree_le (K := K) hL l (fin _)).2
    rw [degree_single, degree_single] at this
    exact ⟨Submodule.finrank_mono (riemannRochSpace_mono₂ hL l), by push_cast at this ⊢; omega⟩
  have cn := eq_add_card_strict_steps_of_step_le_one _ st e'
  rw [z1] at cn
  set J := (Finset.range e').filter fun j : ℕ => finrank k (riemannRochSpaceOfDivisor K hL (single y (j : ℤ))) < finrank k (riemannRochSpaceOfDivisor K hL (single y ((j + 1 : ℕ) : ℤ))) with hJ
  have ex : ∀ j ∈ J, ∃ f ∈ K, f ≠ 0 ∧ (∀ z ≠ y, f ∈ W z) ∧ f * s y ^ (j + 1) ∈ W y ∧ (f * s y ^ (j + 1))⁻¹ ∈ W y := fun j o => by
    obtain ⟨f, a, b⟩ := SetLike.not_le_iff_exists.1 fun c => (Finset.mem_filter.1 o).2.not_ge (Submodule.finrank_mono c)
    obtain ⟨a1, a2, a3⟩ := (mem_riemannRochSpace_single_iff₂ hL).1 a
    refine ⟨f, a1, fun c => b (c ▸ zero_mem _), a3, by rwa [zpow_natCast] at a2, ?_⟩
    have := (hL y).u (f * s y ^ j) fun c => b ((mem_riemannRochSpace_single_iff₂ hL).2 ⟨a1, by rwa [zpow_natCast], a3⟩)
    rwa [mul_assoc, ← pow_succ] at this
  have dj : ∀ j ∈ J, e' - 1 - j ∈ Finset.range e' \ J := fun j o => by
    have lt := Finset.mem_range.1 (Finset.mem_filter.1 o).1
    refine Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (by omega), fun o' => (hL y).s0 ?_⟩
    obtain ⟨f, f1, f0, f2, f3, f4⟩ := ex j o
    obtain ⟨g, g1, g0, g2, g3, g4⟩ := ex _ o'
    have he : e' = j + (e' - 1 - j) + 1 := by omega
    have := key (f * g) (mul_mem f1 g1) (fun z c => mul_mem (f2 z c) (g2 z c)) (by
      convert mul_mem f3 g3 using 1
      rw [show ((e' : ℤ) + 1) = ((j + 1 + (e' - 1 - j + 1) : ℕ) : ℤ) by omega, zpow_natCast, pow_add]; ring)
    rw [zpow_natCast] at this
    convert mul_mem this (mul_mem f4 g4) using 1
    generalize e' - 1 - j = i at he
    rw [he]; field_simp; ring
  have c1 := Finset.card_le_card_of_injOn (fun j => e' - 1 - j) dj (fun i hi j hj h => by
    have := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1
    have := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1
    simp only at h; omega)
  have c2 : J.card ≤ e' := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range e')
  rw [Finset.card_sdiff_of_subset (show J ⊆ Finset.range e' from Finset.filter_subset _ _), Finset.card_range] at c1
  omega
end ProPGrothendieck.CurveTowers.W
