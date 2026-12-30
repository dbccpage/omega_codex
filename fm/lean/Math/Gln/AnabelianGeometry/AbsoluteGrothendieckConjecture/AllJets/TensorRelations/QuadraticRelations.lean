import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.TensorRelations.KoszulExactness

namespace AbsoluteGrothendieck.DepthThreeToAllJets.TensorRelations
open MvPolynomial
noncomputable section
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

theorem exists_double_koszul_decomposition (ρ : ι → MvPolynomial ι K) (D : ι → Derivation K (MvPolynomial ι K) (MvPolynomial ι K))
    (F : dualDerivationFrame ρ D) (h1 : ∀ r, (ρ r).IsHomogeneous 1) (h0 : ∀ r, ρ r ≠ 0) (hc : 4 ≤ Fintype.card ι) (n : ℕ)
    (μ : ι → ι → ι → ι → MvPolynomial ι K)
    (hμ : ∀ r s i j : ι, (μ r s i j).IsHomogeneous n ∧ μ s r i j = -μ r s i j ∧ μ r s j i = -μ r s i j)
    (hA : ∀ r s t i j : ι, ρ t * μ r s i j + ρ r * μ s t i j + ρ s * μ t r i j = 0)
    (hB : ∀ r s i j k : ι, X k * μ r s i j + X i * μ r s j k + X j * μ r s k i = 0) :
    ∃ m : ι → ι → MvPolynomial ι K, (∀ r i, (m r i).IsHomogeneous (n - 1 - 1) ∧ (n - 1 = 0 → m r i = 0)) ∧
      ∀ r s i j, μ r s i j = ρ s * (X j * m r i - X i * m r j) - ρ r * (X j * m s i - X i * m s j) := by
  obtain ⟨v, hv, hva, hvμ⟩ := koszul_exact_degree_two_isHomogeneous F hc n (fun (a : ι × ι) r s => μ r s a.1 a.2) (fun a r s => (hμ r s _ _).1)
    (fun a r s => (hμ r s _ _).2.1) (fun a r s t => hA r s t _ _)
  have hv2 : ∀ i j r, v (j, i) r = - v (i, j) r := fun i j => hva (i, j) (j, i) fun r s => (hμ r s i j).2.2
  have hv3 : ∀ r s i j, μ r s i j = ρ s * v (i, j) r - ρ r * v (i, j) s := fun r s i j => hvμ (i, j) r s
  obtain ⟨r0⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hγ : ∀ i j k, ∃ γ : MvPolynomial ι K, γ.IsHomogeneous (n - 1) ∧
      ∀ r, X k * v (i, j) r + X i * v (j, k) r + X j * v (k, i) r = ρ r * γ := by
    intro i j k
    have hx : ∀ l a r, (X l * v a r).IsHomogeneous (1 + (n - 1)) := fun l a r => (isHomogeneous_X K l).mul (hv a r).1
    have := koszul_exact_degree_one_isHomogeneous F hc (1 + (n - 1)) (fun r => X k * v (i, j) r + X i * v (j, k) r + X j * v (k, i) r)
      (fun r => ((hx _ _ _).add (hx _ _ _)).add (hx _ _ _)) (fun r s => by
        have h := hB r s i j k
        rw [hv3, hv3, hv3] at h
        linear_combination h)
    rwa [Nat.add_sub_cancel_left] at this
  choose γ hγh hγ using hγ
  obtain ⟨η, hη, hηa, hηγ⟩ := koszul_exact_degree_three_isHomogeneous dualDerivationFrame_X_pderiv hc (n - 1) γ hγh
    (fun i j k => mul_left_cancel₀ (h0 r0) (by
      rw [mul_neg, ← hγ, ← hγ, hv2 i j, hv2 k i, hv2 j k]; ring))
    (fun i j k => mul_left_cancel₀ (h0 r0) (by
      rw [mul_neg, ← hγ, ← hγ, hv2 i j, hv2 k i, hv2 j k]; ring))
    (fun l i j k => mul_left_cancel₀ (h0 r0) (by
      have e1 := hγ i j k r0
      have e2 := hγ l j k r0
      have e3 := hγ l i k r0
      have e4 := hγ l i j r0
      rw [hv2 i k] at e1
      rw [hv2 j l] at e2
      linear_combination (-X l) * e1 + X i * e2 - X j * e3 + X k * e4))
  have hρη : ∀ r i j, (ρ r * η i j).IsHomogeneous (n - 1) := by
    intro r i j
    by_cases e : n - 1 = 0
    · rw [(hη i j).2 e, mul_zero]; exact isHomogeneous_zero _ _ _
    · have := (h1 r).mul (hη i j).1
      rwa [show 1 + (n - 1 - 1) = n - 1 by omega] at this
  obtain ⟨m, hm, -, hmv⟩ := koszul_exact_degree_two_isHomogeneous dualDerivationFrame_X_pderiv hc (n - 1) (fun r i j => v (i, j) r - ρ r * η i j)
    (fun r i j => (hv _ _).1.sub (hρη r i j)) (fun r i j => by rw [hv2 i j, hηa i j]; ring) (fun r i j k => by
      have e := hγ i j k r
      rw [hηγ i j k] at e
      rw [hηa i k]
      linear_combination e)
  refine ⟨m, hm, fun r s i j => ?_⟩
  rw [hv3, ← hmv, ← hmv]
  ring

theorem exists_eq_C_mul_of_three_relations (π : Equiv.Perm ι) (ε : ι → K)
    (n : ℕ) (μ : ι → ι → ι → ι → MvPolynomial ι K) (ρ : ι → MvPolynomial ι K) (hc : 4 ≤ Fintype.card ι) (hn : n ≤ 2)
    (hρ : ∀ r : ι, π (π r) = r ∧ ε r ≠ 0 ∧ ε (π r) = -ε r ∧ ρ r = C (ε r) * X (π r))
    (hμ : ∀ r s i j : ι, (μ r s i j).IsHomogeneous n ∧ μ s r i j = -μ r s i j ∧ μ r s j i = -μ r s i j)
    (hA : ∀ r s t i j : ι, ρ t * μ r s i j + ρ r * μ s t i j + ρ s * μ t r i j = 0)
    (hB : ∀ r s i j k : ι, X k * μ r s i j + X i * μ r s j k + X j * μ r s k i = 0)
    (hC : ∀ s i j : ι, ∑ r : ι, X r * μ r s i j = 0) :
    ∃ κ : K, (n = 2 ∨ κ = 0) ∧ ∀ r s i j : ι, μ r s i j = C κ *
      (ρ s * ((if r = i then X j else 0) - if r = j then X i else 0) -
        ρ r * ((if s = i then X j else 0) - if s = j then X i else 0)) := by
  have h0 : ∀ r, ρ r ≠ 0 := fun r => by
    rw [(hρ r).2.2.2]; exact mul_ne_zero (C_ne_zero.2 (hρ r).2.1) (X_ne_zero _)
  obtain ⟨m, hm, hmμ⟩ := exists_double_koszul_decomposition ρ _ (dualDerivationFrame_perm_rescale π ε ρ (fun r => (hρ r).2.1) fun r => (hρ r).2.2.2)
    (fun r => by rw [(hρ r).2.2.2]; exact (isHomogeneous_X K _).C_mul _) h0 hc n μ hμ hA hB
  by_cases e : n = 2
  swap
  · refine ⟨0, Or.inr rfl, fun r s i j => ?_⟩
    have hz : ∀ r i, m r i = 0 := fun r i => (hm r i).2 (by omega)
    rw [hmμ]; simp [hz]
  subst e
  choose a ha using fun r i => exists_eq_C_of_isHomogeneous_zero (m r i) (hm r i).1
  obtain ⟨r0⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hS : ∑ r, X r * ρ r = 0 := by
    have h1 : ∑ r, X r * ρ r = - ∑ r, X r * ρ r := by
      conv_lhs => rw [← Equiv.sum_comp π]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [(hρ (π r)).2.2.2, (hρ r).1, (hρ r).2.2.1, (hρ r).2.2.2, map_neg]
      ring
    obtain ⟨c, hc2⟩ := exists_C_mul_natCast_eq_one (K := K) (ι := ι) 2 (by omega)
    push_cast at hc2
    linear_combination C c * h1 - (∑ r, X r * ρ r) * hc2
  obtain ⟨k, hk, hku⟩ := koszul_exact_degree_one_isHomogeneous dualDerivationFrame_X_pderiv hc 1 (fun i => ∑ r, X r * m r i)
    (fun i => IsHomogeneous.sum _ _ _ fun r _ => (isHomogeneous_X K r).mul (hm r i).1)
    (fun i j => mul_left_cancel₀ (h0 r0) (by
      have h1 := hC r0 i j
      have h2 : ∑ r, X r * μ r r0 i j = ρ r0 * (X j * ∑ r, X r * m r i) - ρ r0 * (X i * ∑ r, X r * m r j) -
          (∑ r, X r * ρ r) * (X j * m r0 i - X i * m r0 j) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ => by rw [hmμ]; ring
      rw [h1, hS] at h2
      linear_combination -h2))
  obtain ⟨κ, rfl⟩ := exists_eq_C_of_isHomogeneous_zero k hk
  have hd : ∀ r i, m r i = if r = i then C κ else 0 := by
    intro r i
    have h1 := congrArg (pderiv r) (hku i)
    simp only [ha, map_sum, Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_apply, smul_eq_mul, mul_zero, zero_add,
      mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    rw [ha, h1]
    simp only [eq_comm]
  refine ⟨κ, Or.inl rfl, fun r s i j => ?_⟩
  rw [hmμ, hd, hd, hd, hd]
  split_ifs <;> ring
end
end AbsoluteGrothendieck.DepthThreeToAllJets.TensorRelations
