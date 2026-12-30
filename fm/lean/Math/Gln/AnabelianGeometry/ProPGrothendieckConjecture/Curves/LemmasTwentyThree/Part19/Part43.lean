import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part42

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.A.H
open scoped Classical
variable {k E : Type} [Field k] [Field E] [Algebra k E] {Q : Type} {W : Q → ValuationSubring E} {s δ : Q → E} {r : Q → E →ₗ[k] k} {K : IntermediateField k E}
theorem pi_single_one_nonneg (y : Q) : (0 : Q → ℤ) ≤ Pi.single y 1 := Pi.single_nonneg.2 zero_le_one
variable (hL : ∀ q, p2L (W q) (s q) (r q))
include hL
theorem exists_functionPolesBoundedBy_sub_const {f : E} {e : Q → ℤ} {b : Q} (e0 : 0 ≤ e) (eb : e b = 0) (h : functionPolesBoundedBy W s f e) : ∃ c : k, functionPolesBoundedBy W s (f - algebraMap k E c) (e - Pi.single b 1) := by
  obtain ⟨c, hc⟩ := (hL b).ev f (by simpa [eb] using h b)
  refine ⟨c, fun q => ?_⟩
  by_cases o : q = b
  · subst o
    rwa [Pi.sub_apply, eb, Pi.single_eq_same, zero_sub, zpow_neg_one]
  · rw [Pi.sub_apply, Pi.single_eq_of_ne o, sub_zero, sub_mul]
    exact sub_mem (h q) (functionPolesBoundedBy_mono hL e0 (functionPolesBoundedBy_algebraMap hL c) q)
variable (RS : ∀ y, ∀ u ∈ K, (∀ z ≠ y, u / δ z ∈ W z) → r y (u / δ y) = 0) (hc : ∀ a ∈ K, (∀ q, a ∈ W q) → ∃ c, a = algebraMap k E c)
  (bp : ∀ q, ∃ m ∈ K, formPolesBoundedBy W s δ m 0 ∧ (W q).valuation (m / δ q) = 1) (fo : ∀ q, ∀ a ∈ K, a ≠ 0 → ∃ n : ℕ, a⁻¹ * s q ^ n ∈ W q) (δK : ∀ q, δ q ∈ K) (δ0 : ∀ q, δ q ≠ 0)
  {m₁ m₂ : E} (k₁ : m₁ ∈ K) (k₂ : m₂ ∈ K) (r₁ : formPolesBoundedBy W s δ m₁ 0) (r₂ : formPolesBoundedBy W s δ m₂ 0) (li : ∀ a b : k, a • m₁ + b • m₂ = 0 → a = 0 ∧ b = 0)
include k₁ k₂ r₁ r₂ li in
theorem exists_form_vanishing_at (b : Q) : ∃ ω ∈ K, ω ≠ 0 ∧ formPolesBoundedBy W s δ ω (-Pi.single b 1) := by
  obtain ⟨c₁, h₁⟩ := (hL b).ev (m₁ / δ b) (by simpa using r₁ b)
  obtain ⟨c₂, h₂⟩ := (hL b).ev (m₂ / δ b) (by simpa using r₂ b)
  by_cases z : c₁ = 0
  · refine ⟨m₁, k₁, fun o => one_ne_zero (li 1 0 (by simp [o])).1, fun q => ?_⟩
    by_cases o : q = b
    · subst o
      simpa [z] using h₁
    · simpa [Pi.single_eq_of_ne o] using r₁ q
  · refine ⟨c₂ • m₁ + (-c₁) • m₂, add_mem (K.smul_mem k₁) (K.smul_mem k₂), fun o => z (neg_eq_zero.1 (li _ _ o).2), fun q => ?_⟩
    by_cases o : q = b
    · subst o
      have := add_mem ((hL q).sm c₂ h₁) ((hL q).sm (-c₁) h₂)
      rw [Pi.neg_apply, Pi.single_eq_same, zpow_neg_one]
      convert this using 1
      simp only [Algebra.smul_def, map_neg]
      ring
    · have := add_mem ((hL q).sm c₂ (r₁ q)) ((hL q).sm (-c₁) (r₂ q))
      rw [Pi.neg_apply, Pi.single_eq_of_ne o, neg_zero]
      convert this using 1
      simp only [Algebra.smul_def, map_neg, Pi.zero_apply]
      ring
include RS hc bp fo δK δ0 k₁ k₂ r₁ r₂ li
theorem false_of_twoPole_functions_third_point {f f' : E} (fK : f ∈ K) (fK' : f' ∈ K) (nc : ∀ c, f ≠ algebraMap k E c) (nc' : ∀ c, f' ≠ algebraMap k E c) {y z b : Q} (n₁ : b ≠ y) (n₂ : b ≠ z)
    (h : functionPolesBoundedBy W s f (Pi.single y 1 + Pi.single z 1)) (h' : functionPolesBoundedBy W s f' (Pi.single y 1 + Pi.single b 1)) : False := by
  have f0' : f' ≠ 0 := fun o => nc' 0 (by simpa using o)
  have u' : (f' * s y)⁻¹ ∈ W y := by
    by_contra n
    obtain ⟨c, e⟩ := eq_const_of_functionPolesBoundedBy_single hL RS hc bp fK' (y := b) (by simpa using functionPolesBoundedBy_sub_single_of_notMem hL y h' (by simpa [Pi.single_eq_of_ne n₁.symm] using n))
    exact nc' c e
  obtain ⟨c, hθ⟩ := exists_functionPolesBoundedBy_sub_const hL (b := b) (add_nonneg (pi_single_one_nonneg y) (pi_single_one_nonneg z)) (by simp [Pi.single_eq_of_ne n₁, Pi.single_eq_of_ne n₂]) h
  obtain ⟨θ, eθ⟩ : ∃ θ, θ = f - algebraMap k E c := ⟨_, rfl⟩
  rw [← eθ] at hθ
  have θK : θ ∈ K := eθ ▸ sub_mem fK (K.algebraMap_mem c)
  have θy : θ ∉ W y := fun m => by
    have fy : f ∈ W y := by rw [eq_add_of_sub_eq eθ.symm]; exact add_mem m ((hL y).c c)
    obtain ⟨c', e⟩ := eq_const_of_functionPolesBoundedBy_single hL RS hc bp fK (y := z) fun q => by
      by_cases o : q = y
      · subst o
        exact mul_zpow_mem_of_le (hL q) (n := 0) (by simpa using fy) (pi_single_one_nonneg z q)
      · simpa [Pi.single_eq_of_ne o] using h q
    exact nc c' e
  have θu := (hL y).u _ θy
  have θ0 : θ ≠ 0 := fun o => θy (o ▸ zero_mem _)
  have step : ∀ ω ∈ K, formPolesBoundedBy W s δ ω (-Pi.single b 1) → formPolesBoundedBy W s δ (θ * ω) (-Pi.single b 1) := fun ω ωK hω => by
    have a1 := formPolesBoundedBy_zero_of_single hL RS (mul_mem fK' ωK) (y := y) (by simpa using formPolesBoundedBy_mul hL h' hω)
    have a2 : formPolesBoundedBy W s δ ω (-Pi.single b 1 - Pi.single y 1) := fun q => by
      by_cases o : q = y
      · subst o
        have := mul_mem (a1 q) u'
        rw [Pi.sub_apply, Pi.neg_apply, Pi.single_eq_of_ne n₁.symm, Pi.single_eq_same, neg_zero, zero_sub, zpow_neg_one]
        convert this using 1
        rw [Pi.zero_apply, zpow_zero, mul_one, mul_inv, mul_div_assoc, mul_mul_mul_comm, mul_inv_cancel₀ f0', one_mul]
      · simpa [Pi.single_eq_of_ne o] using hω q
    have a3 := formPolesBoundedBy_mul hL hθ a2
    have a4 := formPolesBoundedBy_zero_of_single hL RS (mul_mem θK ωK) (y := z) (formPolesBoundedBy_mono hL (fun q => by
      have := pi_single_one_nonneg b q
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at this ⊢
      omega) a3)
    intro q
    by_cases o : q = b
    · subst o
      exact mul_zpow_mem_of_le (hL q) (a3 q) (by simp [Pi.single_eq_of_ne n₁, Pi.single_eq_of_ne n₂])
    · simpa [Pi.single_eq_of_ne o] using a4 q
  obtain ⟨ω, ωK, ω0, hω⟩ := exists_form_vanishing_at hL k₁ k₂ r₁ r₂ li b
  have it : ∀ j : ℕ, θ ^ j * ω ∈ K ∧ formPolesBoundedBy W s δ (θ ^ j * ω) (-Pi.single b 1) := fun j => by
    induction j with
    | zero => simpa using ⟨ωK, hω⟩
    | succ j ih => rw [pow_succ', mul_assoc]; exact ⟨mul_mem θK ih.1, step _ ih.1 ih.2⟩
  obtain ⟨n, hn⟩ := fo y (ω / δ y) (div_mem ωK (δK y)) (div_ne_zero ω0 (δ0 y))
  have a := (it (n + 1)).2 y
  rw [Pi.neg_apply, Pi.single_eq_of_ne n₁.symm, neg_zero, zpow_zero, mul_one] at a
  refine (hL y).s0 ?_
  convert mul_mem (mul_mem a (pow_mem θu (n + 1))) hn using 1
  have s0 := (hL y).ne
  have A0 := div_ne_zero ω0 (δ0 y)
  have T0 := pow_ne_zero (n + 1) θ0
  have S0 := pow_ne_zero n s0
  rw [mul_div_assoc, inv_pow, mul_pow, pow_succ (s y) n]
  generalize ω / δ y = A at A0
  generalize θ ^ (n + 1) = T at T0
  generalize s y ^ n = S at S0
  field_simp
theorem eq_smul_add_const_of_common_pole {f f' : E} (fK : f ∈ K) (fK' : f' ∈ K) (nc : ∀ c, f ≠ algebraMap k E c) (nc' : ∀ c, f' ≠ algebraMap k E c) {y z z' : Q}
    (h : functionPolesBoundedBy W s f (Pi.single y 1 + Pi.single z 1)) (h' : functionPolesBoundedBy W s f' (Pi.single y 1 + Pi.single z' 1)) : ∃ a b : k, f' = a • f + algebraMap k E b := by
  by_cases e : z' = z
  · subst e
    have u : (f * s y ^ (Pi.single y 1 + Pi.single z' 1 : Q → ℤ) y)⁻¹ ∈ W y := by
      by_contra n
      obtain ⟨c, e⟩ := eq_const_of_functionPolesBoundedBy_single hL RS hc bp fK (y := z') (by simpa using functionPolesBoundedBy_sub_single_of_notMem hL y h n)
      exact nc c e
    obtain ⟨c, hcc⟩ := exists_functionPolesBoundedBy_sub_smul_sub_single hL y (fun o => nc 0 (by simpa using o)) h h' u
    obtain ⟨b, e⟩ := eq_const_of_functionPolesBoundedBy_single hL RS hc bp (sub_mem fK' (K.smul_mem fK)) (y := z') (by simpa using hcc)
    exact ⟨c, b, by rw [← e]; ring⟩
  · exfalso
    by_cases o : z' = y
    · subst o
      exact false_of_twoPole_functions_third_point hL RS hc bp fo δK δ0 k₁ k₂ r₁ r₂ li fK' fK nc' nc (Ne.symm e) (Ne.symm e) h' h
    · exact false_of_twoPole_functions_third_point hL RS hc bp fo δK δ0 k₁ k₂ r₁ r₂ li fK fK' nc nc' o e h h'
theorem twoPole_functions_affine_or_bilinear_relation {f f' : E} (fK : f ∈ K) (fK' : f' ∈ K) (nc : ∀ c, f ≠ algebraMap k E c) (nc' : ∀ c, f' ≠ algebraMap k E c) {y z y' z' : Q}
    (h : functionPolesBoundedBy W s f (Pi.single y 1 + Pi.single z 1)) (h' : functionPolesBoundedBy W s f' (Pi.single y' 1 + Pi.single z' 1)) :
    (∃ a b : k, f' = a • f + algebraMap k E b) ∨ ∃ a b c : k, f * f' = a • f + b • f' + algebraMap k E c := by
  have U := @eq_smul_add_const_of_common_pole k E _ _ _ Q W s δ r K hL RS hc bp fo δK δ0 m₁ m₂ k₁ k₂ r₁ r₂ li
  have hs : functionPolesBoundedBy W s f (Pi.single z 1 + Pi.single y 1) := by rw [add_comm]; exact h
  have hs' : functionPolesBoundedBy W s f' (Pi.single z' 1 + Pi.single y' 1) := by rw [add_comm]; exact h'
  by_cases e₁ : y' = y
  · subst e₁; exact .inl (U fK fK' nc nc' h h')
  by_cases e₂ : y' = z
  · subst e₂; exact .inl (U fK fK' nc nc' hs h')
  by_cases e₃ : z' = y
  · subst e₃; exact .inl (U fK fK' nc nc' h hs')
  by_cases e₄ : z' = z
  · subst e₄; exact .inl (U fK fK' nc nc' hs hs')
  obtain ⟨a, ha⟩ := exists_functionPolesBoundedBy_sub_const hL (b := y') (add_nonneg (pi_single_one_nonneg y) (pi_single_one_nonneg z)) (by simp [Pi.single_eq_of_ne e₁, Pi.single_eq_of_ne e₂]) h
  obtain ⟨a', ha'⟩ := exists_functionPolesBoundedBy_sub_const hL (b := y) (add_nonneg (pi_single_one_nonneg y') (pi_single_one_nonneg z')) (by simp [Pi.single_eq_of_ne (Ne.symm e₁), Pi.single_eq_of_ne (Ne.symm e₃)]) h'
  have P : functionPolesBoundedBy W s ((f - algebraMap k E a) * (f' - algebraMap k E a')) (Pi.single z 1 + Pi.single z' 1) := by
    convert functionPolesBoundedBy_mul hL ha ha' using 1
    abel
  refine .inr ?_
  by_cases o : ∃ c, (f - algebraMap k E a) * (f' - algebraMap k E a') = algebraMap k E c
  · obtain ⟨c, e⟩ := o
    refine ⟨a', a, c - a * a', ?_⟩
    simp only [Algebra.smul_def, map_sub, map_mul]
    linear_combination e
  · obtain ⟨l, b, e⟩ := U fK (mul_mem (sub_mem fK (K.algebraMap_mem a)) (sub_mem fK' (K.algebraMap_mem a'))) nc (fun c e => o ⟨c, e⟩) hs P
    refine ⟨a' + l, a, b - a * a', ?_⟩
    rw [Algebra.smul_def] at e
    simp only [Algebra.smul_def, map_sub, map_mul, map_add]
    linear_combination e
end ProPGrothendieck.CurveTowers.W
