import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Polynomial
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_isTrivialOn_of_place {V : ValuationSubring F} (h : IsPlaceTrivialOnConstants K V) : V.valuation.IsTrivialOn K := by
  refine ⟨fun a ha => le_antisymm ((V.valuation_le_one_iff _).2 (h.2 _ (isAlgebraic_algebraMap a))) ?_⟩
  have h1 : V.valuation (algebraMap K F a)⁻¹ ≤ 1 :=
    (V.valuation_le_one_iff _).2 (h.2 _ (isAlgebraic_algebraMap a).inv)
  have h0 : 0 < V.valuation (algebraMap K F a) := by simpa [zero_lt_iff] using ha
  rwa [map_inv₀, inv_le_one₀ h0] at h1

theorem aeval_mem_place₂ {V : ValuationSubring F} (h : IsPlaceTrivialOnConstants K V) {u : F} (hu : u ∈ V) (P : K[X]) :
    aeval u P ∈ V := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (h.2 _ (isAlgebraic_algebraMap _)) (pow_mem hu _)

theorem mem_place_of_valuation_sub_lt_one₂ {V : ValuationSubring F} (h : IsPlaceTrivialOnConstants K V) {u : F} {c : K}
    (hc : V.valuation (u - algebraMap K F c) < 1) : u ∈ V := by
  have := add_mem ((V.valuation_le_one_iff _).1 hc.le) (h.2 _ (isAlgebraic_algebraMap c))
  simpa using this

theorem valuation_aeval_eq_one_of_eval_ne_zero₅ {V : ValuationSubring F} (h : IsPlaceTrivialOnConstants K V) {u : F} {c : K}
    (hc : V.valuation (u - algebraMap K F c) < 1) {P : K[X]} (hP : P.eval c ≠ 0) :
    V.valuation (aeval u P) = 1 := by
  have := valuation_isTrivialOn_of_place h
  have e : aeval u P = algebraMap K F (P.eval c) + (u - algebraMap K F c) * aeval u (P /ₘ (X - C c)) := by
    conv_lhs => rw [← modByMonic_add_div P (X - C c), modByMonic_X_sub_C_eq_C_eval]
    simp
  have e1 : V.valuation (algebraMap K F (P.eval c)) = 1 := Valuation.IsTrivialOn.eq_one _ hP
  rw [e, Valuation.map_add_eq_of_lt_left, e1]
  rw [e1, map_mul]
  exact mul_lt_one_of_lt_of_le hc ((V.valuation_le_one_iff _).2 (aeval_mem_place₂ h (mem_place_of_valuation_sub_lt_one₂ h hc) _))

theorem exists_const_eq_of_isAlgebraic [IsAlgClosed K] {x : F} (hx : IsAlgebraic K x) : ∃ a, algebraMap K F a = x :=
  minpoly.mem_range_of_degree_eq_one K x (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hx.isIntegral))

theorem exists_place_valuation_lt_one [IsAlgClosed K] {t : F} (ht : Transcendental K t) :
    ∃ V : ValuationSubring F, IsPlaceTrivialOnConstants K V ∧ V.valuation t < 1 := by
  let A : Subring F := (aeval t : K[X] →ₐ[K] F).range.toSubring
  have hI : Ideal.span {(⟨t, X, by simp⟩ : A)} ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton']
    rintro ⟨⟨_, P, rfl⟩, hP⟩
    have h1 : aeval t P * t = 1 := congrArg Subtype.val hP
    refine ht ⟨P * X - 1, fun h0 => ?_, by simp [h1]⟩
    simpa using congrArg (eval 0) h0
  obtain ⟨V, hA, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hv : V.valuation t < 1 := V.mem_nonunits_iff.1 (hV ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)
  have t0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  refine ⟨V, ⟨fun h => ?_, fun x hx => ?_⟩, hv⟩
  · have h1 : V.valuation t⁻¹ ≤ 1 := (V.valuation_le_one_iff _).2 (h ▸ trivial)
    have h0 : 0 < V.valuation t := by simpa [zero_lt_iff] using t0
    rw [map_inv₀, inv_le_one₀ h0] at h1
    exact hv.not_ge h1
  · obtain ⟨a, rfl⟩ := exists_const_eq_of_isAlgebraic hx
    exact hA ⟨C a, by simp⟩

theorem mem_adjoin_of_fixed_kummer [CharZero K] {u y h : F} {n : ℕ} (hn : 0 < n) (d : F →+* F) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hd : ∀ x ∈ K⟮u⟯, d x = x) (hy : d y = algebraMap K F ζ * y) (hL : y ^ n ∈ K⟮u⟯)
    (hh : h ∈ K⟮u, y⟯) (hf : d h = h) : h ∈ K⟮u⟯ := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hal : IsAlgebraic K⟮u⟯ y := IsAlgebraic.of_pow hn (isAlgebraic_algebraMap (⟨_, hL⟩ : K⟮u⟯))
  rw [← adjoin_simple_adjoin_simple, mem_restrictScalars, ← mem_toSubalgebra,
    adjoin_simple_toSubalgebra_of_isAlgebraic hal, Algebra.adjoin_singleton_eq_range_aeval] at hh
  obtain ⟨P, hP⟩ := hh
  have hP : aeval y P = h := hP
  have h1 : ∀ i x, d x = x → (d ^ i) x = x := fun i x hx => by
    rw [RingHom.coe_pow]; exact Function.iterate_fixed hx i
  have h2 : ∀ i, (d ^ i) y = algebraMap K F ζ ^ i * y := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, hy, map_mul, ih, h1 _ _ (hd _ (_root_.algebraMap_mem _ _))]
      ring
  have key : ∀ Q : K⟮u⟯[X], ∑ i ∈ Finset.range n, (d ^ i) (aeval y Q) ∈ K⟮u⟯ := fun Q => by
    induction Q using Polynomial.induction_on' with
    | add P Q hP hQ => simp only [map_add, Finset.sum_add_distrib]; exact add_mem hP hQ
    | monomial j a =>
      have e : ∑ i ∈ Finset.range n, (d ^ i) (aeval y (monomial j a)) =
          a * (algebraMap K F (∑ i ∈ Finset.range n, (ζ ^ j) ^ i) * y ^ j) := by
        rw [map_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [aeval_monomial, map_mul, map_pow, h2, IntermediateField.algebraMap_apply, h1 _ _ (hd _ a.2)]
        simp only [map_pow]
        rw [mul_pow, pow_right_comm]
      rw [e]
      refine mul_mem a.2 ?_
      by_cases hj : n ∣ j
      · obtain ⟨b, rfl⟩ := hj
        exact mul_mem (_root_.algebraMap_mem _ _) (by rw [pow_mul]; exact pow_mem hL _)
      · rw [geom_sum_eq (fun h => hj ((hζ.pow_eq_one_iff_dvd j).1 h)), pow_right_comm, hζ.pow_eq_one]
        simp
  have := key P
  simp only [hP, h1 _ _ hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  have h3 := mul_mem (inv_mem (_root_.natCast_mem K⟮u⟯ n)) this
  rwa [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')] at h3
end ProPGrothendieck.AbsoluteGenusZero.N
