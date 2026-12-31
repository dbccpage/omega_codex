import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open Polynomial IntermediateField

section
variable {A Ω : Type} [Field A] [Field Ω] [Algebra A Ω]

theorem exists_valuationSubring_valuation_sub_const_lt_one (t : Ω) (ht : Transcendental A t) (a : A) :
    ∃ V : ValuationSubring Ω, V ≠ ⊤ ∧ (∀ c : A, algebraMap A Ω c ∈ V) ∧ V.valuation (t - algebraMap A Ω a) < 1 := by
  let R : Subring Ω := (aeval (R := A) t).range.toSubring
  have hm : t - algebraMap A Ω a ∈ R := ⟨X - C a, by simp⟩
  have hI : Ideal.span {(⟨_, hm⟩ : R)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top, isUnit_iff_exists_inv]
    rintro ⟨⟨_, P, rfl⟩, h⟩
    have h1 : aeval t ((X - C a) * P - 1) = 0 := by
      have := congrArg Subtype.val h
      simp only [map_sub, map_mul, aeval_X, aeval_C, map_one]
      exact sub_eq_zero.2 this
    have h2 := transcendental_iff.1 ht _ h1
    have := congrArg (eval a) h2
    simp at this
  obtain ⟨V, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have h3 : V.valuation (t - algebraMap A Ω a) < 1 := h2 ⟨_, Ideal.subset_span rfl, rfl⟩
  refine ⟨V, ?_, fun c => h1 ⟨C c, by simp⟩, h3⟩
  rintro rfl
  rcases (ValuationSubring.mem_nonunits_iff_or _).1 h3 with h | h
  · exact ht (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap a)
  · exact h (ValuationSubring.mem_top _)

theorem valuation_eq_one_of_mem_of_inv_mem₉ (V : ValuationSubring Ω) {x : Ω} (h0 : x ≠ 0) (h1 : x ∈ V) (h2 : x⁻¹ ∈ V) : V.valuation x = 1 := by
  apply le_antisymm ((V.valuation_le_one_iff x).2 h1)
  have := (V.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at this
  exact (inv_le_one₀ (by simpa [pos_iff_ne_zero] using h0)).1 this

theorem valuation_aeval_eq_pow_rootMultiplicity₃ (V : ValuationSubring Ω) (t : Ω) (a : A) (hA : ∀ c : A, algebraMap A Ω c ∈ V)
    (ha : V.valuation (t - algebraMap A Ω a) < 1) (P : A[X]) (hP : P ≠ 0) :
    V.valuation (aeval t P) = V.valuation (t - algebraMap A Ω a) ^ P.rootMultiplicity a := by
  have htV : t ∈ V := by
    have := V.add_mem _ _ ((V.valuation_le_one_iff _).1 ha.le) (hA a)
    simpa using this
  have hall : ∀ T : A[X], aeval t T ∈ V := by
    intro T
    induction T using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact V.add_mem _ _ hp hq
    | monomial n c => rw [aeval_monomial]; exact V.mul_mem _ _ (hA c) (pow_mem htV n)
  obtain ⟨S, h1, h2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP a
  have h3 : S.eval a ≠ 0 := fun h => h2 (dvd_iff_isRoot.2 h)
  obtain ⟨T, hT⟩ := X_sub_C_dvd_sub_C_eval (p := S) (a := a)
  have h4 : aeval t S = algebraMap A Ω (S.eval a) + (t - algebraMap A Ω a) * aeval t T := by
    have := congrArg (aeval t) hT
    simp only [map_sub, map_mul, aeval_X, aeval_C] at this
    rw [← this]; ring
  have h5 : V.valuation (algebraMap A Ω (S.eval a)) = 1 :=
    valuation_eq_one_of_mem_of_inv_mem₉ V (by simpa using h3) (hA _) (by rw [← map_inv₀]; exact hA _)
  have h6 : V.valuation (aeval t S) = 1 := by
    rw [h4, Valuation.map_add_eq_of_lt_left, h5]
    rw [h5, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (hall T))) ha
  conv_lhs => rw [h1]
  simp [h6]

theorem exists_eq_pow_of_dvd_rootMultiplicity [IsAlgClosed A] (R : A[X]) (N : ℕ) (hN : N ≠ 0) (h : ∀ a, N ∣ R.rootMultiplicity a) :
    ∃ S : A[X], R = S ^ N := by
  classical
  choose k hk using h
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq R.leadingCoeff (Nat.pos_of_ne_zero hN)
  refine ⟨C c * ∏ a ∈ R.roots.toFinset, (X - C a) ^ k a, ?_⟩
  conv_lhs => rw [(IsAlgClosed.splits R).eq_prod_roots, prod_multiset_root_eq_finset_root]
  rw [mul_pow, ← C_pow, hc, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [hk, ← pow_mul, mul_comm]

theorem exists_mem_adjoin_pow_eq_of_valuation_eq [IsAlgClosed A] (t : Ω) (ht : Transcendental A t) (N : ℕ) (hN : N ≠ 0) (r : Ω) (hr : r ≠ 0)
    (hx : r ^ N ∈ A⟮t⟯) (h : ∀ V : ValuationSubring Ω, V ≠ ⊤ → (∀ c : A, algebraMap A Ω c ∈ V) →
      ∃ y ∈ A⟮t⟯, V.valuation r = V.valuation y) : ∃ y ∈ A⟮t⟯, r ^ N = y ^ N := by
  obtain ⟨P, Q, hPQ⟩ := (mem_adjoin_simple_iff A _).1 hx
  have hx0 : r ^ N ≠ 0 := pow_ne_zero _ hr
  have hQ : aeval t Q ≠ 0 := fun h => hx0 (by rw [hPQ, h, div_zero])
  have hR : aeval t (P * Q ^ (N - 1)) = (r * aeval t Q) ^ N := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    rw [mul_pow, hPQ]; simp [pow_succ]; field_simp
  have hR0 : P * Q ^ (N - 1) ≠ 0 := fun h => by
    rw [h, map_zero] at hR; exact pow_ne_zero _ (mul_ne_zero hr hQ) hR.symm
  obtain ⟨S, hS⟩ := exists_eq_pow_of_dvd_rootMultiplicity (P * Q ^ (N - 1)) N hN fun a => by
    obtain ⟨V, h1, h2, h3⟩ := exists_valuationSubring_valuation_sub_const_lt_one t ht a
    obtain ⟨y, hy, hv⟩ := h V h1 h2
    obtain ⟨P', Q', rfl⟩ := (mem_adjoin_simple_iff A _).1 hy
    have hy0 : aeval t P' / aeval t Q' ≠ 0 := fun h => by
      rw [h, map_zero] at hv; exact hr (by simpa using hv)
    have hP' : P' ≠ 0 := by rintro rfl; simp at hy0
    have hQ' : Q' ≠ 0 := by rintro rfl; simp at hy0
    have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
    have e := valuation_aeval_eq_pow_rootMultiplicity₃ V t a h2 h3 _ hR0
    have w0 : V.valuation (t - algebraMap A Ω a) ≠ 0 := by
      simpa [sub_eq_zero] using fun h : t = algebraMap A Ω a => ht (h ▸ isAlgebraic_algebraMap a)
    rw [hR, map_pow, map_mul, hv, map_div₀, valuation_aeval_eq_pow_rootMultiplicity₃ V t a h2 h3 _ hP', valuation_aeval_eq_pow_rootMultiplicity₃ V t a h2 h3 _ hQ',
      valuation_aeval_eq_pow_rootMultiplicity₃ V t a h2 h3 _ hQ0, div_mul_eq_mul_div, div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ w0)),
      ← pow_add, ← pow_mul, ← pow_mul, ← pow_add] at e
    have e' := pow_right_injective₀ (pos_iff_ne_zero.2 w0) h3.ne e
    exact (Nat.dvd_add_left (Dvd.intro_left _ rfl)).1 (e' ▸ Dvd.intro_left _ rfl)
  refine ⟨aeval t S / aeval t Q, (mem_adjoin_simple_iff A _).2 ⟨_, _, rfl⟩, ?_⟩
  rw [div_pow, ← map_pow, ← hS, hR, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hQ)]
end

theorem eq_of_pow_eq_one_of_norm_sub_lt_one₂ {E : Type} [NormedField E] [IsUltrametricDist E] {N : ℕ} (hN : ‖(N : E)‖ = 1) {a b : E}
    (ha : a ^ N = 1) (hb : b ^ N = 1) (h : ‖a - b‖ < 1) : a = b := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have n1 : ∀ x : E, x ^ N = 1 → ‖x‖ = 1 := fun x hx =>
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN0).1 (by rw [← norm_pow, hx, norm_one])
  have hb0 : b ≠ 0 := by rintro rfl; simp [hN0] at hb
  have hc : (a / b) ^ N = 1 := by rw [div_pow, ha, hb, div_one]
  have hc1 : ‖a / b - 1‖ < 1 := by
    rw [div_sub_one hb0, norm_div, n1 b hb, div_one]; exact h
  have nc := n1 _ hc
  by_contra hne
  have hne' : a / b ≠ 1 := fun e => hne ((div_eq_one_iff_eq hb0).1 e)
  generalize a / b = c at *
  have h1 : ∀ i : ℕ, ‖c ^ i - 1‖ < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have : c ^ (i + 1) - 1 = c * (c ^ i - 1) + (c - 1) := by ring
      rw [this]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hc1)
      rwa [norm_mul, nc, one_mul]
  have h2 : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, c ^ i - n‖ < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have : ∑ i ∈ Finset.range (n + 1), c ^ i - ((n + 1 : ℕ) : E) = (∑ i ∈ Finset.range n, c ^ i - n) + (c ^ n - 1) := by
        rw [Finset.sum_range_succ]; push_cast; ring
      rw [this]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ih (h1 n))
  have h3 := h2 N
  rw [geom_sum_eq hne', hc] at h3
  simp [hN] at h3

theorem frobenius_apply_rootOfUnity_eq_pow {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {q : ℕ} [Fact q.Prime]
    (j : algebraicClosure F Ω →+* PadicAlgCl q) (n : ℕ) (s : Ω ≃ₐ[F] Ω) (hs : Fr F j n s) {N : ℕ} (hN : q.Coprime N)
    (z : Ω) (hz : z ^ N = 1) : s z = z ^ q ^ n := by
  have hN1 : ‖(N : PadicAlgCl q)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[q] (PadicAlgCl q)), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact hN
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN1
  have al : ∀ w : Ω, w ^ N = 1 → w ∈ algebraicClosure F Ω := fun w hw =>
    mem_algebraicClosure_iff.2 (IsAlgebraic.of_pow (Nat.pos_of_ne_zero hN0) (hw ▸ isAlgebraic_one))
  have hz' : s z ^ N = 1 := by rw [← map_pow, hz, map_one]
  let x : algebraicClosure F Ω := ⟨z, al z hz⟩
  let y : algebraicClosure F Ω := ⟨s z, al _ hz'⟩
  have hx : j x ^ N = 1 := by rw [← map_pow, show x ^ N = 1 from Subtype.ext hz, map_one]
  have hy : j y ^ N = 1 := by rw [← map_pow, show y ^ N = 1 from Subtype.ext hz', map_one]
  have nx : ‖j x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN0).1 (by rw [← norm_pow, hx, norm_one])
  have e := eq_of_pow_eq_one_of_norm_sub_lt_one₂ hN1 hy (by rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]) ((hs.2 x y rfl).2 nx.le)
  rw [← map_pow] at e
  exact congrArg Subtype.val (j.injective e)

theorem isFinitelyGeneratedField_adjoin_simple {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (h : IsFinitelyGeneratedField K) (t : Ω) : IsFinitelyGeneratedField K⟮t⟯ := by
  classical
  obtain ⟨s, hs⟩ := h
  refine ⟨insert (AdjoinSimple.gen K t) (s.image (algebraMap K K⟮t⟯)), ?_⟩
  set S := Subfield.closure ((insert (AdjoinSimple.gen K t) (s.image (algebraMap K K⟮t⟯)) : Finset K⟮t⟯) : Set K⟮t⟯)
  have h1 : ∀ c : K, algebraMap K K⟮t⟯ c ∈ S := fun c => by
    have : Subfield.closure (s : Set K) ≤ S.comap (algebraMap K K⟮t⟯) :=
      Subfield.closure_le.2 fun c hc => Subfield.subset_closure (by
        simp only [Finset.coe_insert, Finset.coe_image]; exact Or.inr ⟨c, hc, rfl⟩)
    exact this (hs ▸ Subfield.mem_top c)
  have h2 : AdjoinSimple.gen K t ∈ S := Subfield.subset_closure (by simp)
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using adjoin_induction with
  | mem x hx => obtain rfl : x = t := hx; exact h2
  | algebraMap c => exact h1 c
  | add x y hx hy a b => exact S.add_mem a b
  | mul x y hx hy a b => exact S.mul_mem a b
  | inv x hx a => exact S.inv_mem a

end FinitelyGeneratedFields
end ProPGrothendieck
