import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Polynomial
open scoped Matrix
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
theorem derivation_aevalAeval (Ψ : k[X][X]) : ∃ Θ : k[X][X], ∀ (R : Type) [CommRing R] [Algebra k R] (δ : Derivation k R R) (x y : R),
    δ (aevalAeval x y Ψ) = aevalAeval x y Θ * δ x + aevalAeval x y (derivative Ψ) * δ y := by
  induction Ψ using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, fun R _ _ δ x y => by simp only [map_add, ha, hb]; ring⟩
  | monomial n a =>
    refine ⟨monomial n (derivative a), fun R _ _ δ x y => ?_⟩
    rw [derivative_monomial]
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, Derivation.leibniz, Derivation.leibniz_pow,
      Derivation.map_aeval, smul_eq_mul, nsmul_eq_mul, map_natCast]
    ring
theorem algHom_map_aevalAeval {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (x y : R) (Ψ : k[X][X]) :
    f (aevalAeval x y Ψ) = aevalAeval (f x) (f y) Ψ := by
  induction Ψ using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a => simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_algHom_apply]
theorem exists_aevalAeval_eq_zero_derivative_ne_zero [CharZero k] (d : Algebra.trdeg k Ω = 1) {t : Ω} (ht : Transcendental k t) (g : Ω) :
    ∃ Ψ : k[X][X], aevalAeval t g Ψ = 0 ∧ aevalAeval t g (derivative Ψ) ≠ 0 := by
  classical
  have i : AlgebraicIndependent k ![t] := algebraicIndependent_unique_type_iff.2 ht
  have b := (i.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [d])).isAlgebraic
  rw [show Set.range ![t] = {t} by simp] at b
  let e := Polynomial.algEquivOfTranscendental k t ht
  have ex : ∃ n, ∃ Ψ : k[X][X], Ψ ≠ 0 ∧ aevalAeval t g Ψ = 0 ∧ Ψ.natDegree = n := by
    obtain ⟨q, q0, hq⟩ := b.isAlgebraic g
    obtain ⟨Ψ, rfl⟩ := map_surjective (e : k[X] →+* _) e.surjective q
    refine ⟨_, Ψ, by rintro rfl; simp at q0, ?_, rfl⟩
    rw [← hq]
    clear hq q0
    induction Ψ using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
    | monomial n a => simp [← C_mul_X_pow_eq_monomial, e]
  obtain ⟨Ψ, n0, z, dg⟩ := Nat.find_spec ex
  have c : Ψ.natDegree ≠ 0 := fun c => by
    rw [eq_C_of_natDegree_eq_zero c] at z n0
    rw [aevalAeval_C] at z
    exact ht ⟨_, fun h => n0 (by rw [h, map_zero]), z⟩
  refine ⟨Ψ, z, fun h => Nat.find_min ex (dg ▸ natDegree_derivative_lt c) ⟨_, fun h0 => c (derivative_eq_zero.1 h0), h, rfl⟩⟩
theorem exists_eq_algebraMap_of_isAlgebraic₂ [IsAlgClosed k] {f : Ω} (h : IsAlgebraic k f) : ∃ s, f = algebraMap k Ω s := by
  obtain ⟨s, hs⟩ := minpoly.mem_range_of_degree_eq_one k f (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))
  exact ⟨s, hs.symm⟩
theorem transcendental_of_derivation_eq_one₂ [IsAlgClosed k] {D : Derivation k Ω Ω} {t : Ω} (h : D t = 1) : Transcendental k t := fun a => by
  obtain ⟨s, rfl⟩ := exists_eq_algebraMap_of_isAlgebraic₂ a
  simp at h
theorem exists_eq_algebraMap_of_derivation_eq_zero₂ [CharZero k] [IsAlgClosed k] (d : Algebra.trdeg k Ω = 1) {D : Derivation k Ω Ω} {t : Ω} (h : D t = 1) {f : Ω} (hf : D f = 0) :
    ∃ s, f = algebraMap k Ω s := exists_eq_algebraMap_of_isAlgebraic₂ (by_contra fun a => by
  obtain ⟨Ψ, z, n⟩ := exists_aevalAeval_eq_zero_derivative_ne_zero d a t
  obtain ⟨Θ, e⟩ := derivation_aevalAeval Ψ
  have := e Ω D f t
  rw [z, hf, h, map_zero, mul_zero, zero_add, mul_one] at this
  exact n this.symm)
theorem exists_ode_solutions_mem_span_pair (D : Derivation k Ω Ω) (K : ∀ f, D f = 0 → ∃ s, f = algebraMap k Ω s) (a b c : Ω) (hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : ∃ u v : Ω, ∀ f : Ω,
    a * f + b * D f + c * D (D f) = 0 → f ∈ Submodule.span k ({u, v} : Set Ω) := by
  by_cases h0 : ∃ u : Ω, u ≠ 0 ∧ a * u + b * D u + c * D (D u) = 0
  swap
  · refine ⟨0, 0, fun f hf => ?_⟩
    have : f = 0 := by_contra fun h => h0 ⟨f, h, hf⟩
    rw [this]; exact zero_mem _
  obtain ⟨u, hu, eu⟩ := h0
  have red : ∀ f : Ω, a * f + b * D f + c * D (D f) = 0 →
      (b * u + 2 * c * D u) * D (f / u) + c * u * D (D (f / u)) = 0 := by
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = u * g := ⟨f / u, by field_simp⟩
    rw [mul_div_cancel_left₀ _ hu]
    simp only [Derivation.leibniz, map_add, smul_eq_mul] at hf
    linear_combination hf - g * eu
  by_cases h1 : ∃ v : Ω, D (v / u) ≠ 0 ∧ a * v + b * D v + c * D (D v) = 0
  swap
  · refine ⟨u, u, fun f hf => ?_⟩
    have : D (f / u) = 0 := by_contra fun h => h1 ⟨f, h, hf⟩
    obtain ⟨s, hs⟩ := K _ this
    refine Submodule.mem_span_pair.mpr ⟨s, 0, ?_⟩
    rw [zero_smul, add_zero, Algebra.smul_def, ← hs]; field_simp
  obtain ⟨v, hv, ev⟩ := h1
  have rv := red v ev
  have hc : c ≠ 0 := by
    rintro rfl
    simp only [mul_zero, zero_mul, add_zero, mul_eq_zero, hu, hv, or_false] at rv
    subst rv
    simp only [zero_mul, add_zero, mul_eq_zero, hu, or_false] at eu
    exact hn ⟨eu, rfl, rfl⟩
  refine ⟨u, v, fun f hf => ?_⟩
  have rf := red f hf
  have : D (D (f / u) / D (v / u)) = 0 := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    apply mul_eq_zero_of_right
    apply mul_left_cancel₀ (mul_ne_zero hc hu)
    linear_combination D (v / u) * rf - D (f / u) * rv
  obtain ⟨s, hs⟩ := K _ this
  have : D (f / u - s • (v / u)) = 0 := by
    rw [map_sub, Derivation.map_smul, Algebra.smul_def, ← hs]; field_simp; ring
  obtain ⟨t, ht⟩ := K _ this
  refine Submodule.mem_span_pair.mpr ⟨t, s, ?_⟩
  rw [Algebra.smul_def, ← ht, Algebra.smul_def, Algebra.smul_def]; field_simp; ring
theorem wronskian_three_ne_zero_of_linearIndependent (D : Derivation k Ω Ω) (K : ∀ f, D f = 0 → ∃ s, f = algebraMap k Ω s) (f : Fin 3 → Ω) (li : LinearIndependent k f) :
    (Matrix.of fun (e : Fin 3) (i : Fin 3) => D^[e] (f i)).det ≠ 0 := by
  classical
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit, Fintype.linearIndependent_iff]
  intro g hg
  by_contra hn
  obtain ⟨u, v, h⟩ := exists_ode_solutions_mem_span_pair D K (g 0) (g 1) (g 2) (by
    rintro ⟨h0, h1, h2⟩
    apply hn
    intro i
    fin_cases i <;> assumption)
  have le : Submodule.span k (Set.range f) ≤ Submodule.span k (({u, v} : Finset Ω) : Set Ω) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have := congrFun hg i
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simpa using h (f i) this
  have h1 := Submodule.finrank_mono le
  have h2 := finrank_span_finset_le_card (R := k) ({u, v} : Finset Ω)
  have h4 : ({u, v} : Finset Ω).card ≤ 2 := Finset.card_le_two
  rw [finrank_span_eq_card li, Fintype.card_fin] at h1
  unfold Set.finrank at h2
  omega
theorem exists_specialisation_det_ne_zero (sp : CountableConstantsSpecialise) [IsAlgClosed k] [Uncountable k] {n : ℕ} {J : Type} [Fintype J] (A : Matrix (Fin n) J Ω) (h : 3 ≤ A.rank) :
    ∃ (α : Fin 3 → J → Ω) (b : Matrix (Fin n) (Fin 3) k) (L : Matrix (Fin 3) (Fin n) k), L * b = 1 ∧
      ∀ W : Matrix (Fin 3) (Fin n) k, (W * b).det ≠ 0 → (W.map (algebraMap k Ω) * Matrix.of fun l j => (A *ᵥ α j) l).det ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank h
  choose α hα using fun j => (v j).2
  set a : Matrix (Fin n) (Fin 3) Ω := Matrix.of fun l j => (A *ᵥ α j) l with ha
  have li : LinearIndependent Ω a.col := by
    rw [show a.col = Submodule.subtype _ ∘ v from funext fun j => hα j]
    exact hv.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  obtain ⟨G, hG⟩ := (Matrix.toLin' a).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (Matrix.mulVec_injective_iff.2 li))
  obtain ⟨M, rfl⟩ := Matrix.toLin'.surjective G
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_one, Matrix.toLin'.injective.eq_iff] at hG
  let T : Set Ω := Set.range (Function.uncurry a) ∪ Set.range (Function.uncurry M)
  obtain ⟨φ⟩ := sp k Ω T ((Set.finite_range _).union (Set.finite_range _)).countable
  let a' : Matrix (Fin n) (Fin 3) (Algebra.adjoin k T) := Matrix.of fun l j => ⟨a l j, Algebra.subset_adjoin (.inl ⟨(l, j), rfl⟩)⟩
  let M' : Matrix (Fin 3) (Fin n) (Algebra.adjoin k T) := Matrix.of fun l j => ⟨M l j, Algebra.subset_adjoin (.inr ⟨(l, j), rfl⟩)⟩
  let ι : Algebra.adjoin k T →+* Ω := (Algebra.adjoin k T).val
  have ij : Function.Injective ι := Subtype.val_injective
  have e : M' * a' = 1 := Matrix.map_injective ij (by
    simp only
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact hG)
  refine ⟨α, a'.map φ, M'.map φ, ?_, fun W hW z => hW ?_⟩
  · rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  · have : (W.map (algebraMap k (Algebra.adjoin k T)) * a').det = 0 := ij (by
      rw [RingHom.map_det, map_zero, ← z, RingHom.mapMatrix_apply, Matrix.map_mul]
      rfl)
    have := congrArg φ this
    rw [AlgHom.map_det, map_zero, AlgHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_map] at this
    convert this
    ext i j
    simp
theorem exists_coordinates_closed_under_derivation [CharZero k] [IsAlgClosed k] (d : Algebra.trdeg k Ω = 1) {D : Derivation k Ω Ω} {t : Ω} (h : D t = 1) {n : ℕ} (G : Fin n → Ω) :
    ∃ (m : ℕ) (u : Fin (m + 1) → Ω) (V : Fin (m + 1) → MvPolynomial (Fin (m + 1)) k) (y : Fin n → Fin (m + 1)),
      u 0 = t ∧ V 0 = 1 ∧ (∀ j, MvPolynomial.aeval u (V j) = D (u j)) ∧ ∀ i, u (y i) = G i := by
  choose Ψ z nz using fun i => exists_aevalAeval_eq_zero_derivative_ne_zero d (transcendental_of_derivation_eq_one₂ h) (G i)
  let u : Fin (n + n + 1) → Ω := Fin.cons t (Fin.append G fun i => (aevalAeval t (G i) (derivative (Ψ i)))⁻¹)
  let R := (MvPolynomial.aeval (R := k) u).range
  have uG : ∀ i, u (Fin.castAdd n i).succ = G i := fun i => by simp [u]
  have uw : ∀ i, u (Fin.natAdd n i).succ = (aevalAeval t (G i) (derivative (Ψ i)))⁻¹ := fun i => by
    simp only [u, Fin.cons_succ, Fin.append_right]
  have mu : ∀ j, u j ∈ R := fun j => ⟨MvPolynomial.X j, MvPolynomial.aeval_X u j⟩
  have ma : ∀ i (Θ : k[X][X]), aevalAeval t (G i) Θ ∈ R := fun i Θ => ⟨aevalAeval (MvPolynomial.X 0) (MvPolynomial.X (Fin.castAdd n i).succ) Θ, by
    change MvPolynomial.aeval u _ = _
    rw [algHom_map_aevalAeval, MvPolynomial.aeval_X, MvPolynomial.aeval_X, uG]; rfl⟩
  have mG : ∀ i, D (G i) ∈ R := fun i => by
    obtain ⟨Θ, e⟩ := derivation_aevalAeval (Ψ i)
    have := e Ω D t (G i)
    rw [z, h, map_zero, mul_one] at this
    have q : D (G i) = -aevalAeval t (G i) Θ * u (Fin.natAdd n i).succ := by
      rw [uw, eq_mul_inv_iff_mul_eq₀ (nz i)]
      linear_combination -this
    rw [q]
    exact mul_mem (neg_mem (ma _ _)) (mu _)
  have hV : ∀ j, ∃ v : MvPolynomial _ k, MvPolynomial.aeval u v = D (u j) ∧ (j = 0 → v = 1) := by
    intro j
    refine Fin.cases ⟨1, by rw [map_one]; exact h.symm, fun _ => rfl⟩ (fun j => ?_) j
    suffices D (u j.succ) ∈ R by
      obtain ⟨v, hv⟩ := this
      exact ⟨v, hv, fun e => (Fin.succ_ne_zero _ e).elim⟩
    refine Fin.addCases (fun i => uG i ▸ mG i) (fun i => ?_) j
    obtain ⟨Θ, e⟩ := derivation_aevalAeval (derivative (Ψ i))
    rw [uw, Derivation.leibniz_inv, e, h, mul_one, smul_eq_mul, ← uw]
    exact mul_mem (neg_mem (pow_mem (mu _) 2)) (add_mem (ma _ _) (mul_mem (ma _ _) (mG _)))
  choose V hV V0 using hV
  exact ⟨_, u, V, _, rfl, V0 0 rfl, hV, uG⟩
open MvPolynomial in
theorem aeval_iterate_mkDerivation {J : Type} (D : Derivation k Ω Ω) (u : J → Ω) (V : J → MvPolynomial J k) (hV : ∀ j, MvPolynomial.aeval u (V j) = D (u j)) (e : ℕ) (q : MvPolynomial J k) :
    MvPolynomial.aeval u ((mkDerivation k V)^[e] q) = D^[e] (MvPolynomial.aeval u q) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    generalize (mkDerivation k V)^[e] q = r
    induction r using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.derivation_C, map_zero, MvPolynomial.aeval_C, Derivation.map_algebraMap]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp => simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, MvPolynomial.aeval_X, MvPolynomial.mkDerivation_X, hp, hV]
theorem iterate_derivation_sum_smul {R : Type} [CommRing R] [Algebra k R] (D : Derivation k R R) {J : Type} [Fintype J] (a : J → k) (f : J → R) (e : ℕ) :
    D^[e] (∑ i, a i • f i) = ∑ i, a i • D^[e] (f i) := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [Function.iterate_succ_apply', ih, map_sum, Derivation.map_smul]
end
end ProPGrothendieck.HyperbolicCurves
