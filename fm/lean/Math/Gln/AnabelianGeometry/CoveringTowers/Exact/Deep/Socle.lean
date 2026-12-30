import Gln.AnabelianGeometry.CoveringTowers.Exact.Deep.Subspaces

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Deep

open Module IsLocalRing

variable (k R H : Type*) [Field k] [CommRing R] [IsLocalRing R] [Algebra k R] [AddCommGroup H]
  [Module k H] [Module R H] [IsScalarTower k R H]

def socle (n : ℕ) : Submodule k H :=
  (Submodule.torsionBySet R H (maximalIdeal R ^ n : Ideal R)).restrictScalars k

variable {k R H} {η : H} {n j : ℕ}

theorem mem_socle : η ∈ socle k R H n ↔ ∀ a ∈ maximalIdeal R ^ n, a • η = 0 := by
  simp [socle]

theorem mem_socle_iff_le : η ∈ socle k R H n ↔ maximalIdeal R ^ n ≤ Ideal.torsionOf R H η := mem_socle

@[simp]
theorem socle_zero : socle k R H 0 = ⊥ :=
  eq_bot_iff.2 fun η h => by simpa using mem_socle.1 h 1

theorem socle_mono : Monotone (socle k R H) := fun _ _ h _ hη =>
  mem_socle.2 fun a ha => mem_socle.1 hη a (Ideal.pow_le_pow_right h ha)

theorem smul_mem_socle (a : R) (h : η ∈ socle k R H n) : a • η ∈ socle k R H n :=
  Submodule.smul_mem (Submodule.torsionBySet R H _) a h

theorem mem_socle_add :
    η ∈ socle k R H (n + j) ↔ ∀ a ∈ maximalIdeal R ^ j, a • η ∈ socle k R H n := by
  rw [mem_socle_iff_le, pow_add, Ideal.mul_le]
  simp only [mem_socle, Ideal.mem_torsionOf_iff, mul_smul]
  exact forall₂_comm

theorem apply_mem_socle {e : End k H} {σ : R ≃+* R} (he : ∀ (a : R) η, e (a • η) = σ a • e η)
    (h : η ∈ socle k R H n) : e η ∈ socle k R H n := by
  rw [mem_socle_iff_le, ← map_ringEquiv_maximalIdeal σ, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
  intro a ha
  simp [← he, mem_socle.1 h a ha]

section Monomials

variable {d δ : ℕ} {X : Fin d → R} (hX : Ideal.span (Set.range X) = maximalIdeal R)
include hX

theorem monomial_mem {β : Fin d → ℕ} (h : n ≤ ∑ i, β i) : ∏ i, X i ^ β i ∈ maximalIdeal R ^ n := by
  refine Ideal.pow_le_pow_right h ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hX ▸ Ideal.subset_span ⟨i, rfl⟩) _

theorem exists_form {a : R} (h : a ∈ maximalIdeal R ^ n) :
    ∃ (s : Finset (Fin d →₀ ℕ)) (c : (Fin d →₀ ℕ) → R),
      (∀ α ∈ s, ∑ i, α i = n) ∧ a = ∑ α ∈ s, c α * ∏ i, X i ^ α i := by
  rw [← hX, Ideal.mem_span_pow_iff_exists_isHomogeneous] at h
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨f.support, _, fun α hα => ?_, MvPolynomial.eval_eq' _ _⟩
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hf (MvPolynomial.mem_support_iff.1 hα)

theorem mem_socle_of_monomials {ν : R} (hν : ν ∉ maximalIdeal R ^ δ) (hη : η ∈ socle k R H (n + 1))
    (hνη : ν • η ∈ socle k R H (n - δ))
    (h : ∀ β : Fin d → ℕ, ∑ i, β i = n → ∀ i, β i < δ → (∏ i, X i ^ β i) • η = 0) :
    η ∈ socle k R H n := by
  classical
  obtain ⟨t, ht, ht'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun t => ν ∉ maximalIdeal R ^ t) (by simp) ⟨δ, hν⟩
  rw [not_not] at ht
  have htδ : t < δ := not_le.1 fun h => hν (Ideal.pow_le_pow_right h ht)
  obtain ⟨s, c, hs, rfl⟩ := exists_form hX ht
  obtain ⟨α, hα, hmax⟩ := (s.filter (c · ∉ maximalIdeal R)).exists_max_image toLex <| by
    rw [Finset.filter_nonempty_iff]
    contrapose! ht'
    rw [pow_succ']
    exact sum_mem fun α hα => Ideal.mul_mem_mul (ht' α hα) (monomial_mem hX (hs α hα).ge)
  rw [Finset.mem_filter] at hα
  have key (β : Fin d →₀ ℕ) : ∑ i, β i = n → (∏ i, X i ^ β i) • η = 0 := by
    induction β using (InvImage.wf (toLex (α := Fin d →₀ ℕ)) wellFounded_lt).induction with | _ β ih
    intro hβ
    by_cases! hsmall : ∃ i, β i < δ
    · exact hsmall.elim (h β hβ)
    obtain ⟨γ, rfl⟩ : ∃ γ, β = α + γ := exists_add_of_le fun i =>
      ((Finset.single_le_sum (f := α) (by simp) (Finset.mem_univ i)).trans
        ((hs α hα.1).le.trans htδ.le)).trans (hsmall i)
    have hdeg (α) (hα : α ∈ s) : ∑ i, (α + γ) i = t + ∑ i, γ i := by
      simp [Finset.sum_add_distrib, hs α hα]
    rw [hdeg α hα.1] at hβ
    have hsum : ∑ α ∈ s, c α • (∏ i, X i ^ (α + γ) i) • η = 0 := by
      rw [← mem_socle.1 hνη _ (monomial_mem hX (β := γ) (by omega)), smul_comm, Finset.sum_smul]
      simp [pow_add, Finset.prod_mul_distrib, mul_smul]
    rwa [Finset.sum_eq_single_of_mem α hα.1, (notMem_maximalIdeal.1 hα.2).smul_eq_zero] at hsum
    intro α' hα' hne
    by_cases hc : c α' ∈ maximalIdeal R
    · rw [smul_comm]
      exact mem_socle.1 (mem_socle_add.1 hη _ (by rwa [pow_one])) _
        (monomial_mem hX ((hdeg α' hα').trans hβ).ge)
    · have hlt := (hmax α' (Finset.mem_filter.2 ⟨hα', hc⟩)).lt_of_ne hne
      rw [ih (α' + γ) (add_lt_add_left hlt (toLex γ)) ((hdeg α' hα').trans hβ), smul_zero]
  refine mem_socle.2 fun a ha => ?_
  obtain ⟨s, c, hs, rfl⟩ := exists_form hX ha
  rw [Finset.sum_smul]
  exact Finset.sum_eq_zero fun β hβ => by rw [mul_smul, key β (hs β hβ), smul_zero]

end Monomials

variable [∀ n, FiniteDimensional k (socle k R H n)] {d : ℕ} {X : Fin (d + 2) → R}

variable (k H) in
theorem exists_finrank_inf_socle_le (hX : Ideal.span (Set.range X) = maximalIdeal R) (δ : ℕ) :
    ∃ b : ℕ, ∀ ν ∉ maximalIdeal R ^ δ, ∀ (n : ℕ) (A : Submodule k H),
      (∀ η ∈ A, ν • η ∈ socle k R H (n - δ)) → ∀ w,
        finrank k ↥(A ⊓ socle k R H (n + w)) ≤ finrank k ↥(A ⊓ socle k R H n) + w * b * (n + w) ^ d := by
  obtain ⟨b, hb⟩ : ∃ b, b = (d + 2) * δ * finrank k (socle k R H 1) := ⟨_, rfl⟩
  refine ⟨b, fun ν hν n A hA w => ?_⟩
  have step (j : ℕ) (hj : n ≤ j) :
      finrank k ↥(A ⊓ socle k R H (j + 1)) ≤ finrank k ↥(A ⊓ socle k R H j) + b * (j + 1) ^ d := by
    let β (x : Fin (d + 2) × Fin δ × (Fin d → Fin (j + 1))) : Fin (d + 2) → ℕ :=
      Fin.insertNth x.1 x.2.1 (Fin.cons (j - x.2.1 - ∑ i, (x.2.2 i : ℕ)) fun i => x.2.2 i)
    refine (finrank_le_add_card_mul (V' := A ⊓ socle k R H j) (socle k R H 1)
      (fun x => Algebra.lsmul k k H (∏ i, X i ^ β x i)) (fun x η hη => ?_) fun η hη h => ?_).trans_eq ?_
    · refine mem_socle_add.1 (add_comm j 1 ▸ hη.2) _ (monomial_mem hX ?_)
      simp only [β, Fin.sum_insertNth, Fin.sum_cons]
      omega
    · refine ⟨hη.1, mem_socle_of_monomials hX hν hη.2 (socle_mono (by omega) (hA η hη.1))
        fun γ hγ i hi => ?_⟩
      have hlt (i) : γ i < j + 1 :=
        Nat.lt_succ_of_le (hγ ▸ Finset.single_le_sum (f := γ) (by simp) (Finset.mem_univ i))
      have : β (i, ⟨_, hi⟩, fun l => ⟨_, hlt (i.succAbove l.succ)⟩) = γ := by
        rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succ] at hγ
        refine Fin.insertNth_eq_iff.2 ⟨rfl, funext (Fin.cases ?_ fun _ => rfl)⟩
        simp only [Fin.cons_zero, Fin.removeNth]
        omega
      rw [← this]
      exact h _
    · simp only [hb, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      ring
  induction w with
  | zero => exact Nat.le_add_right _ _
  | succ w ih =>
    have h₁ := step (n + w) (by omega)
    have h₂ : w * b * (n + w) ^ d ≤ w * b * (n + w + 1) ^ d := by gcongr _ * ?_ ^ _; omega
    rw [← add_assoc]
    linarith

end MainClauses.AnabelianReciprocity.Tower.Exact.Deep
