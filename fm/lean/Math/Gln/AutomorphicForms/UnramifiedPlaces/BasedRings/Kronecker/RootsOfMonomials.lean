import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Kronecker.PrimeInduction
set_option autoImplicit false
open Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.K
open Finset ChamberAlternants
variable {n : ℕ} {Ω : Type*} [Field Ω] [Algebra (WeightLaurentPolynomials n) Ω] [FaithfulSMul (WeightLaurentPolynomials n) Ω]
def sc (n l : ℕ) : WeightLattice n →+ WeightLattice n := DistribSMul.toAddMonoidHom _ l
theorem sc_ap (l : ℕ) (a : WeightLattice n) : sc n l a = l • a := rfl
theorem sc_inj {l : ℕ} (h : l ≠ 0) : Function.Injective (sc n l) := fun a b e => nsmul_right_injective h e
theorem sc_sc (p l : ℕ) (f : WeightLaurentPolynomials n) : mp (sc n p) (mp (sc n l) f) = mp (sc n (p * l)) f := by
  rw [eq_sum f]; simp [map_term_addMonoidHom, sc, mul_assoc]
theorem sc_le {l d : ℕ} (h : l ≠ 0) {f : WeightLaurentPolynomials n} (a : ∀ x, |f.coeff x| ≤ d) (x : WeightLattice n) : |(mp (sc n l) f).coeff x| ≤ d := by
  show |Finsupp.mapDomain (sc n l) f.coeff x| ≤ d
  by_cases c : x ∈ Set.range (sc n l)
  · obtain ⟨y, rfl⟩ := c; rw [Finsupp.mapDomain_apply_of_injective (sc_inj h)]; exact a y
  · rw [Finsupp.mapDomain_notin_range _ _ c]; simp
variable (n) in
def IsUnitaryOnMonomials (χ : Ω →+* ℂ) : Prop := ∀ a : WeightLattice n, ‖χ (algebraMap (WeightLaurentPolynomials n) Ω (tm a))‖ = 1
theorem inD {y : Ω} (hy : IsIntegral (WeightLaurentPolynomials n) y) {c f : WeightLaurentPolynomials n} (c0 : c ≠ 0) (h : algebraMap _ Ω c * y = algebraMap _ Ω f) :
    ∃ g : WeightLaurentPolynomials n, algebraMap _ Ω g = y := by
  let := FractionRing.liftAlgebra (WeightLaurentPolynomials n) Ω
  have c1 : algebraMap _ Ω c ≠ 0 := by simpa using c0
  have e : algebraMap (FractionRing (WeightLaurentPolynomials n)) Ω (algebraMap _ _ f / algebraMap _ _ c) = y := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← h, mul_div_cancel_left₀ _ c1]
  rw [← e, isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff] at hy
  obtain ⟨g, hg⟩ := hy
  exact ⟨g, by rw [← e, ← hg, ← IsScalarTower.algebraMap_apply]⟩
variable [Algebra.IsAlgebraic (WeightLaurentPolynomials n) Ω]
theorem ext {L : Type*} [Field L] [IsAlgClosed L] (e : WeightLaurentPolynomials n →+* L) (he : Function.Injective e) : ∃ χ : Ω →+* L, ∀ f, χ (algebraMap _ _ f) = e f := by
  let := e.toAlgebra
  have : FaithfulSMul (WeightLaurentPolynomials n) L := (faithfulSMul_iff_algebraMap_injective _ _).2 he
  exact ⟨(IsAlgClosed.lift (R := WeightLaurentPolynomials n) (S := Ω) (M := L)).toRingHom, fun f => AlgHom.commutes _ f⟩
theorem coef (f : WeightLaurentPolynomials n) (d : ℝ) (h : ∀ χ : Ω →+* ℂ, IsUnitaryOnMonomials n χ → ‖χ (algebraMap _ _ f)‖ ≤ d) (x : WeightLattice n) : (|f.coeff x| : ℤ) ≤ d := by
  obtain ⟨e, he, u⟩ := ex_ev (n := n)
  have k : ∀ j : ℕ, ‖∑ i ∈ f.coeff.support, (f.coeff i : ℂ) * e (tm i) ^ (j + 1)‖ ≤ d := fun j => by
    obtain ⟨χ, hχ⟩ := ext (Ω := Ω) (e.comp (mp (sc n (j + 1)))) (he.comp (AddMonoidAlgebra.mapDomain_injective (sc_inj j.succ_ne_zero)))
    have := h χ fun a => by rw [hχ, RingHom.comp_apply, map_term_addMonoidHom, u]
    rw [hχ, eq_sum f] at this
    simpa only [map_sum, map_mul, map_intCast, RingHom.comp_apply, map_term_addMonoidHom, ← map_pow, monomial_pow_eq, sc_ap] using this
  by_cases c : x ∈ f.coeff.support
  · simpa using mean _ _ _ (fun i _ => u i) (he.comp monomial_injective_laurent).injOn d k c
  · rw [Finsupp.notMem_support_iff.1 c]; simpa using (norm_nonneg _).trans (k 0)
theorem kronecker_pow_eq_monomial {J : Type*} [Fintype J] (b : J → Ω) (hi : ∀ j, IsIntegral (WeightLaurentPolynomials n) (b j)) (hb : ∀ j χ, IsUnitaryOnMonomials n χ → ‖χ (b j)‖ ≤ 1)
    (hP : ∀ k, ∃ f : WeightLaurentPolynomials n, algebraMap _ Ω f = ∑ j, b j ^ k) (i : J) (b0 : b i ≠ 0) :
    ∃ M ≠ 0, ∃ a : WeightLattice n, b i ^ M = algebraMap _ Ω (tm a) := by
  have : CharZero Ω := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective (WeightLaurentPolynomials n) Ω)
  choose P hP using hP
  have bd : ∀ k x, |(P k).coeff x| ≤ Fintype.card J := fun k x => by
    have := coef (Ω := Ω) (P k) (Fintype.card J) (fun χ u => by
      rw [hP, map_sum]
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp))
      rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb j χ u)) x
    exact_mod_cast this
  have fr : ∀ p k, p.Prime → 2 * Fintype.card J < p → P (p * k) = mp (sc n p) (P k) := fun p k hp l => by
    refine eq_small l ?_ (bd _) (sc_le hp.ne_zero (bd _))
    obtain ⟨y, hy⟩ := sum_frob hp univ fun j => (⟨b j, hi j⟩ ^ k : integralClosure (WeightLaurentPolynomials n) Ω)
    have e : algebraMap (WeightLaurentPolynomials n) Ω p * y = algebraMap _ Ω (P k ^ p - P (p * k)) := by
      have := congrArg (integralClosure (WeightLaurentPolynomials n) Ω).val hy
      simp only [map_sub, map_pow, map_sum, map_mul, map_natCast, Subalgebra.coe_val, ← pow_mul, mul_comm k] at this
      rw [map_sub, map_pow, hP, hP, this, map_natCast]
    obtain ⟨g, hg⟩ := inD y.2 (Nat.cast_ne_zero.2 hp.ne_zero) e
    rw [← hg, ← map_mul] at e
    have := (frob hp (P k)).sub ⟨g, (FaithfulSMul.algebraMap_injective _ Ω e).symm⟩
    rwa [sub_sub_sub_cancel_left] at this
  have : ∀ j, ∃ o ≠ 0, ∀ m ≠ 0, b j ^ m = b i ^ m → b j ^ o = b i ^ o := fun j => by
    by_cases c : ∃ m ≠ 0, b j ^ m = b i ^ m
    · obtain ⟨m, m0, c⟩ := c; exact ⟨m, m0, fun _ _ _ => c⟩
    · exact ⟨1, one_ne_zero, fun m m0 e => absurd ⟨m, m0, e⟩ c⟩
  choose o o0 ho using this
  obtain ⟨k, k0, hk⟩ : ∃ k ≠ 0, ∀ j, ∀ m ≠ 0, b j ^ m = b i ^ m → b j ^ k = b i ^ k :=
    ⟨∏ j, o j, prod_ne_zero_iff.2 fun j _ => o0 j, fun j m m0 e => by
      obtain ⟨c, hc⟩ := dvd_prod_of_mem o (mem_univ j)
      rw [hc, pow_mul, pow_mul, ho j m m0 e]⟩
  set M := (2 * Fintype.card J).factorial
  have M0 : M * k ≠ 0 := mul_ne_zero (Nat.factorial_ne_zero _) k0
  have al : ∀ j, P ((1 + M * j) * k) = mp (sc n (1 + M * j)) (P k) :=
    big_ind (P := fun l => P (l * k) = mp (sc n l) (P k)) (by rw [one_mul, eq_sum (P k)]; simp [map_term_addMonoidHom, sc])
      fun p l hp c _ h => by rw [mul_assoc, fr p _ hp c, h, sc_sc]
  have := geo univ (P k).coeff.support (fun j => b j ^ k) (fun j => b j ^ (M * k))
    (fun a => (P k).coeff a * algebraMap _ Ω (tm a)) (fun a => algebraMap _ Ω (tm (M • a))) (fun j => by
      have := congrArg (algebraMap _ Ω) (al j)
      rw [hP, eq_sum (P k)] at this
      simp only [map_sum, map_mul, map_intCast, map_term_addMonoidHom, sc_ap, ← monomial_pow_eq, map_pow] at this ⊢
      refine (sum_congr rfl fun _ _ => by ring).trans (this.trans (sum_congr rfl fun _ _ => by ring))) (b i ^ (M * k))
  by_contra! c
  rw [sum_congr rfl fun j hj => hk j _ M0 (mem_filter.1 hj).2, filter_false_of_mem (s := (P k).coeff.support) fun a _ e => c _ M0 _ e.symm] at this
  simp only [sum_const, sum_empty, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, card_eq_zero, pow_ne_zero k b0, or_false] at this
  exact filter_eq_empty_iff.1 this (mem_univ i) rfl
open IntermediateField in
theorem exists_pow_eq_monomial_kronecker [IsAlgClosed Ω] {β : Ω} (b0 : β ≠ 0) (hi : IsIntegral (WeightLaurentPolynomials n) β) (hb : ∀ χ, IsUnitaryOnMonomials n χ → ‖χ β‖ ≤ 1) :
    ∃ M ≠ 0, ∃ a : WeightLattice n, β ^ M = algebraMap _ Ω (tm a) := by
  let K := FractionRing (WeightLaurentPolynomials n)
  let := FractionRing.liftAlgebra (WeightLaurentPolynomials n) Ω
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective (WeightLaurentPolynomials n) K)
  have : Algebra.IsAlgebraic K Ω := .extendScalars (IsFractionRing.injective (WeightLaurentPolynomials n) K)
  have : FiniteDimensional K K⟮β⟯ := adjoin.finiteDimensional hi.tower_top
  have : Normal K Ω := by have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩; infer_instance
  let g := AdjoinSimple.gen K β
  have ex : ∀ σ : K⟮β⟯ →ₐ[K] Ω, ∃ τ : Ω →ₐ[WeightLaurentPolynomials n] Ω, τ β = σ g := fun σ =>
    ⟨(σ.liftNormal Ω).restrictScalars _, σ.liftNormal_commutes Ω g⟩
  have it : ∀ σ : K⟮β⟯ →ₐ[K] Ω, IsIntegral (WeightLaurentPolynomials n) (σ g) := fun σ => by obtain ⟨τ, h⟩ := ex σ; exact h ▸ hi.map τ
  refine kronecker_pow_eq_monomial (fun σ : K⟮β⟯ →ₐ[K] Ω => σ g) it (fun σ χ u => ?_) (fun k => ?_) K⟮β⟯.val b0
  · obtain ⟨τ, h⟩ := ex σ
    exact h ▸ hb (χ.comp τ.toRingHom) fun a => by simpa using u a
  · obtain ⟨f, c, c0, e⟩ := IsFractionRing.div_surjective (A := WeightLaurentPolynomials n) (Algebra.trace K K⟮β⟯ (g ^ k))
    have c1 := nonZeroDivisors.ne_zero c0
    refine inD (IsIntegral.sum _ fun σ _ => (it σ).pow k) c1 (f := f) ?_
    have := trace_eq_sum_embeddings Ω (K := K) (x := g ^ k)
    simp only [map_pow] at this
    rw [← this, ← e, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, mul_div_cancel₀]
    simpa using c1
end UnramifiedPlaces.BasedRingRigidity.K
