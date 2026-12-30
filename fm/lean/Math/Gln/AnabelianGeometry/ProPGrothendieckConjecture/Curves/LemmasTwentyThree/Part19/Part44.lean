import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part43

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.A.H
open scoped Classical
theorem false_of_three_distinct_mem_pair {α : Type} {a b c y z : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : a = y ∨ a = z) (hb : b = y ∨ b = z) (hc : c = y ∨ c = z) : False := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all
variable {k E : Type} [Field k] [Field E] [Algebra k E]
theorem mul_zpow_neg_one_mem_iff_valuation_lt_one {W : ValuationSubring E} {s a : E} {r : E →ₗ[k] k} (h : p2L W s r) : a * s ^ (-1 : ℤ) ∈ W ↔ W.valuation a < 1 := by
  rw [zpow_neg_one]
  constructor
  · intro m
    have := valuation_mul_lt_one_of_mem₈ ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (.inr h.s0)) m
    rwa [inv_mul_cancel_right₀ h.ne] at this
  · intro l
    by_cases a0 : a = 0
    · simp [a0]
    · have := h.u a⁻¹ (inv_notMem_of_valuation_lt_one l a0)
      rwa [mul_inv, inv_inv] at this
theorem valuation_algebraMap_eq_one_of_ne_zero₃ {W : ValuationSubring E} {s : E} {r : E →ₗ[k] k} (h : p2L W s r) {c : k} (c0 : c ≠ 0) : W.valuation (algebraMap k E c) = 1 :=
  (valuation_eq_one_iff_mem_and_inv_mem₇ (by simpa using c0)).2 ⟨h.c c, by rw [← map_inv₀]; exact h.c _⟩
variable {Q : Type} {W : Q → ValuationSubring E} {s δ : Q → E} {r : Q → E →ₗ[k] k} {K : IntermediateField k E}
theorem eq_const_of_twoPoles_of_no_short_cycles [IsAlgClosed k] (hL : ∀ q, p2L (W q) (s q) (r q)) (RS : ∀ y, ∀ u ∈ K, (∀ z ≠ y, u / δ z ∈ W z) → r y (u / δ y) = 0) (hc : ∀ a ∈ K, (∀ q, a ∈ W q) → ∃ c, a = algebraMap k E c)
    (bp : ∀ q, ∃ m ∈ K, formPolesBoundedBy W s δ m 0 ∧ (W q).valuation (m / δ q) = 1) (fo : ∀ q, ∀ a ∈ K, a ≠ 0 → ∃ n : ℕ, a⁻¹ * s q ^ n ∈ W q) (δK : ∀ q, δ q ∈ K) (δ0 : ∀ q, δ q ≠ 0)
    {m₁ m₂ : E} (k₁ : m₁ ∈ K) (k₂ : m₂ ∈ K) (r₁ : formPolesBoundedBy W s δ m₁ 0) (r₂ : formPolesBoundedBy W s δ m₂ 0) (li : ∀ a b : k, a • m₁ + b • m₂ = 0 → a = 0 ∧ b = 0)
    (dg : ∀ a ∈ K, a ≠ 0 → ∃ A : Q →₀ ℤ, (∀ q, (W q).valuation a = (W q).valuation (s q) ^ A q) ∧ A.degree = 0)
    (τ : E →ₐ[k] E) (τK : ∀ a ∈ K, τ a ∈ K) (σ : Equiv.Perm Q) (hτ : ∀ f ∈ K, ∀ q (j : ℤ), τ f * s q ^ j ∈ W q ↔ f * s (σ q) ^ j ∈ W (σ q))
    (σ1 : ∀ q, σ q ≠ q) (σ2 : ∀ q, σ (σ q) ≠ q) {f : E} (fK : f ∈ K) {y z : Q} (h : functionPolesBoundedBy W s f (Pi.single y 1 + Pi.single z 1)) : ∃ c, f = algebraMap k E c := by
  by_contra nc
  replace nc : ∀ c, f ≠ algebraMap k E c := fun c e => nc ⟨c, e⟩
  have nc' : ∀ c, τ f ≠ algebraMap k E c := fun c e => nc c (τ.toRingHom.injective (by simpa using e))
  have sg : ∀ (y q : Q), (Pi.single (σ.symm y) 1 : Q → ℤ) q = (Pi.single y 1 : Q → ℤ) (σ q) := fun y q => by simp [Pi.single_apply, Equiv.eq_symm_apply]
  have h' : functionPolesBoundedBy W s (τ f) (Pi.single (σ.symm y) 1 + Pi.single (σ.symm z) 1) := fun q => by
    rw [hτ f fK, Pi.add_apply, sg, sg]; exact h (σ q)
  obtain ⟨a, b, e⟩ | ⟨a, b, c, e⟩ := twoPole_functions_affine_or_bilinear_relation hL RS hc bp fo δK δ0 k₁ k₂ r₁ r₂ li fK (τK f fK) nc nc' h h'
  · have a0 : a ≠ 0 := fun o => nc' b (by rw [e, o, zero_smul, zero_add])
    have pq : ∀ q, f ∉ W q → f ∉ W (σ q) := fun q n m => n (by
      have t : τ f ∈ W q := by simpa using (hτ f fK q 0).2 (by simpa using m)
      rw [e] at t
      have := (hL q).sm a⁻¹ (sub_mem t ((hL q).c b))
      rwa [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ a0, one_smul] at this)
    obtain ⟨q, n⟩ : ∃ q, f ∉ W q := by
      by_contra o
      obtain ⟨c, e⟩ := hc f fK fun q => by_contra fun n => o ⟨q, n⟩
      exact nc c e
    have yz : ∀ q, f ∉ W q → q = y ∨ q = z := fun q n => by
      by_contra o
      rw [not_or] at o
      exact n (by simpa [Pi.single_eq_of_ne o.1, Pi.single_eq_of_ne o.2] using h q)
    exact false_of_three_distinct_mem_pair (σ1 q).symm (σ2 q).symm (σ1 (σ q)).symm (yz _ n) (yz _ (pq _ n)) (yz _ (pq _ (pq _ n)))
  · obtain ⟨x0, hx⟩ := IsAlgClosed.exists_root (Polynomial.C (1 : k) * Polynomial.X ^ 2 + Polynomial.C (-(a + b)) * Polynomial.X + Polynomial.C (-c)) (by
      rw [Polynomial.degree_quadratic one_ne_zero]; decide)
    have hx' : x0 ^ 2 = (a + b) * x0 + c := by
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hx
      linear_combination hx
    obtain ⟨H, eH⟩ : ∃ H, H = f - algebraMap k E x0 := ⟨_, rfl⟩
    have HK : H ∈ K := eH ▸ sub_mem fK (K.algebraMap_mem x0)
    have τH : τ H = τ f - algebraMap k E x0 := by rw [eH, map_sub, τ.commutes]
    have ncH : ∀ c, H ≠ algebraMap k E c := fun c o => nc (c + x0) (by rw [map_add, ← o, eH]; ring)
    have ncH' : ∀ c, τ H ≠ algebraMap k E c := fun c o => nc' (c + x0) (by rw [map_add, ← o, τH]; ring)
    have H0 : H ≠ 0 := fun o => ncH 0 (by simpa using o)
    have rel : H * τ H = algebraMap k E (a - x0) * H + algebraMap k E (b - x0) * τ H := by
      rw [τH, eH]
      simp only [Algebra.smul_def] at e
      have := congrArg (algebraMap k E) hx'
      simp only [map_add, map_mul, map_pow, map_sub] at this ⊢
      linear_combination e - this
    have A0 : a - x0 ≠ 0 := fun o => by
      rw [o, map_zero, zero_mul, zero_add] at rel
      rcases mul_eq_zero.1 (show (H - algebraMap k E (b - x0)) * τ H = 0 by linear_combination rel) with u | u
      · exact ncH _ (sub_eq_zero.1 u)
      · exact ncH' 0 (by simpa using u)
    have B0 : b - x0 ≠ 0 := fun o => by
      rw [o, map_zero, zero_mul, add_zero] at rel
      rcases mul_eq_zero.1 (show (τ H - algebraMap k E (a - x0)) * H = 0 by linear_combination rel) with u | u
      · exact ncH' _ (sub_eq_zero.1 u)
      · exact H0 u
    have st : ∀ q, (W q).valuation H < 1 → (W (σ q)).valuation H < 1 := fun q l => by
      have v1 : (W q).valuation (H - algebraMap k E (b - x0)) = 1 := by
        rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [valuation_algebraMap_eq_one_of_ne_zero₃ (hL q) B0]), valuation_algebraMap_eq_one_of_ne_zero₃ (hL q) B0]
      have := congrArg (W q).valuation (show τ H * (H - algebraMap k E (b - x0)) = algebraMap k E (a - x0) * H by linear_combination rel)
      rw [map_mul, v1, mul_one, map_mul, valuation_algebraMap_eq_one_of_ne_zero₃ (hL q) A0, one_mul] at this
      exact (mul_zpow_neg_one_mem_iff_valuation_lt_one (hL _)).1 ((hτ H HK q (-1)).1 ((mul_zpow_neg_one_mem_iff_valuation_lt_one (hL q)).2 (this ▸ l)))
    obtain ⟨q, l⟩ : ∃ q, (W q).valuation H < 1 := by
      by_contra o
      obtain ⟨c, e⟩ := hc H⁻¹ (inv_mem HK) fun q => p1_inv fun l => o ⟨q, l⟩
      exact ncH c⁻¹ (by rw [map_inv₀, ← e, inv_inv])
    obtain ⟨D, ho, hd⟩ := dg H HK H0
    have v0 : ∀ q, (W q).valuation (s q) ≠ 0 := fun q => (map_ne_zero _).2 (hL q).ne
    have hH : functionPolesBoundedBy W s H (Pi.single y 1 + Pi.single z 1) := fun q => by
      rw [eH, sub_mul]; exact sub_mem (h q) (functionPolesBoundedBy_mono hL (add_nonneg (pi_single_one_nonneg y) (pi_single_one_nonneg z)) (functionPolesBoundedBy_algebraMap hL x0) q)
    have lo : ∀ q, 0 ≤ D q + (Pi.single y 1 + Pi.single z 1 : Q → ℤ) q := fun q => nonneg_of_zpow_mem (hL q) (by
      rw [← ValuationSubring.valuation_le_one_iff, map_zpow₀, zpow_add₀ (v0 q), ← ho q, ← map_zpow₀, ← map_mul, ValuationSubring.valuation_le_one_iff]; exact hH q)
    have hi : ∀ q, (W q).valuation H < 1 → 1 ≤ D q := fun q l => by
      have := nonneg_of_zpow_mem (hL q) (n := D q + -1) (by
        rw [← ValuationSubring.valuation_le_one_iff, map_zpow₀, zpow_add₀ (v0 q), ← ho q, ← map_zpow₀, ← map_mul, ValuationSubring.valuation_le_one_iff]; exact (mul_zpow_neg_one_mem_iff_valuation_lt_one (hL q)).2 l)
      omega
    obtain ⟨T, eT⟩ : ∃ T : Q →₀ ℤ, T = D + Finsupp.single y 1 + Finsupp.single z 1 - Finsupp.single q 1 - Finsupp.single (σ q) 1 - Finsupp.single (σ (σ q)) 1 := ⟨_, rfl⟩
    have aT : ∀ x, T x = D x + (Pi.single y 1 + Pi.single z 1 : Q → ℤ) x - (Pi.single q 1 : Q → ℤ) x - (Pi.single (σ q) 1 : Q → ℤ) x - (Pi.single (σ (σ q)) 1 : Q → ℤ) x := fun x => by
      simp [eT, Finsupp.single_eq_pi_single, add_assoc]
    have T0 : 0 ≤ T.degree := by
      rw [Finsupp.degree_apply]
      refine Finset.sum_nonneg fun x _ => ?_
      rw [aT]
      have e0 : 0 ≤ (Pi.single y 1 + Pi.single z 1 : Q → ℤ) x := add_nonneg (pi_single_one_nonneg y) (pi_single_one_nonneg z) x
      by_cases c0 : x = q
      · subst c0
        have := hi x l
        rw [Pi.single_eq_same, Pi.single_eq_of_ne (σ1 x).symm, Pi.single_eq_of_ne (σ2 x).symm]
        omega
      by_cases c1 : x = σ q
      · subst c1
        have := hi _ (st q l)
        rw [Pi.single_eq_same, Pi.single_eq_of_ne c0, Pi.single_eq_of_ne (σ1 (σ q)).symm]
        omega
      by_cases c2 : x = σ (σ q)
      · subst c2
        have := hi _ (st _ (st q l))
        rw [Pi.single_eq_same, Pi.single_eq_of_ne c0, Pi.single_eq_of_ne c1]
        omega
      · have := lo x
        rw [Pi.single_eq_of_ne c0, Pi.single_eq_of_ne c1, Pi.single_eq_of_ne c2]
        omega
    rw [eT] at T0
    simp only [map_add, map_sub, Finsupp.degree_single, hd] at T0
    omega
end ProPGrothendieck.CurveTowers.W
