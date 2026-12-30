import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.SheetSumDefs

noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG
open Matrix Classical

theorem left_inverse_entry_mem_of_entry_mem {p : ℕ} [Fact p.Prime] (k : IntermediateField ℚ_[p] ℂ_[p]) {G : Type} [Fintype G]
    (B M : Matrix G G ℂ_[p]) (hMB : M * B = 1) (hBk : ∀ σ a, B σ a ∈ k) : ∀ a σ, M a σ ∈ k := by
  obtain ⟨Bk, hmap⟩ : ∃ Bk : Matrix G G k, Bk.map (algebraMap k ℂ_[p]) = B :=
    ⟨fun i j => ⟨B i j, hBk i j⟩, by ext i j; rfl⟩
  have hdet : (algebraMap k ℂ_[p]) Bk.det ≠ 0 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
    intro h0
    have h1 := congrArg Matrix.det hMB
    rw [det_mul, h0, mul_zero, det_one] at h1
    exact zero_ne_one h1
  have hu : IsUnit Bk.det := isUnit_iff_ne_zero.mpr (fun h => hdet (by rw [h, map_zero]))
  have hinv : B * (Bk⁻¹).map (algebraMap k ℂ_[p]) = 1 := by
    rw [← hmap, ← Matrix.map_mul, mul_nonsing_inv _ hu, Matrix.map_one _ (map_zero _) (map_one _)]
  have hM : M = (Bk⁻¹).map (algebraMap k ℂ_[p]) := by
    calc M = M * (B * (Bk⁻¹).map (algebraMap k ℂ_[p])) := by rw [hinv, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hMB, Matrix.one_mul]
  intro a σ
  rw [hM, Matrix.map_apply]
  exact (Bk⁻¹ a σ).2

theorem sum_nested_prod_eq_iterated_sum {I A O G Γ D β : Type} [Fintype I] [Fintype A] [Fintype O] [Fintype G] [Fintype Γ]
    [Fintype D] [AddCommMonoid β] (f : ((I × A) × O × G) × Γ × D → β) :
    ∑ y, f y = ∑ i', ∑ c', ∑ m, ∑ g, ∑ s, ∑ a, f (((i', g), m, a), c', s) := by
  rw [Fintype.sum_equiv (⟨fun y => ((y.1.1.1, y.2.1), ((y.1.2.1, y.1.1.2), y.2.2), y.1.2.2),
      fun v => (((v.1.1, v.2.1.1.2), v.2.1.1.1, v.2.2), v.1.2, v.2.1.2), fun _ => rfl, fun _ => rfl⟩ :
      (((I × A) × O × G) × Γ × D) ≃ (I × Γ) × ((O × A) × D) × G) f
      (fun v => f (((v.1.1, v.2.1.1.2), v.2.1.1.1, v.2.2), v.1.2, v.2.1.2)) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]

theorem sheet_sums_holds : SheetSumProperty := by
  unfold SheetSumProperty
  intro p _ k G Γ I O A D Z _ _ _ _ _ _ _ κ mv pm B M J J' γ R R' hbij hMB hJ hBk hMR hR hR' hJ'
  have hBM : B * M = 1 := mul_eq_one_comm.mp hMB
  have hMk : ∀ a σ, M a σ ∈ k := left_inverse_entry_mem_of_entry_mem k B M hMB hBk
  have hinj : ∀ σ σ' c c', κ σ = κ σ' → mv σ c = mv σ' c' → σ = σ' ∧ c = c' := by
    intro σ σ' c c' hκ he
    have h := @hbij.1 (σ, c) (σ', c') (show (mv σ c, κ σ) = (mv σ' c', κ σ') by rw [he, hκ])
    exact Prod.mk.inj h
  have hcard : Nat.card {σ // κ σ = γ} * Nat.card Γ = Nat.card G := by
    rw [← Nat.card_prod]
    refine Nat.card_congr (Equiv.ofBijective (fun y : {σ // κ σ = γ} × Γ => mv y.1.1 y.2) ⟨?_, ?_⟩)
    · rintro ⟨⟨σ, hσ⟩, c⟩ ⟨⟨σ', hσ'⟩, c'⟩ h
      have h' : mv σ c = mv σ' c' := h
      obtain ⟨rfl, rfl⟩ := hinj σ σ' c c' (hσ.trans hσ'.symm) h'
      rfl
    · intro g
      obtain ⟨⟨σ, c⟩, h⟩ := hbij.2 (g, γ)
      have h' := Prod.mk.inj h
      exact ⟨(⟨σ, h'.2⟩, c), h'.1⟩
  have horth : ∀ σ σ' c c', κ σ = κ σ' →
      ∑ a, M a (mv σ c) * B (mv σ' c') a = if σ = σ' ∧ c = c' then 1 else 0 := by
    intro σ σ' c c' hκ
    have h1 : ∑ a, M a (mv σ c) * B (mv σ' c') a = (B * M) (mv σ' c') (mv σ c) := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [h1, hBM, Matrix.one_apply]
    by_cases h : σ = σ' ∧ c = c'
    · rw [if_pos h, if_pos (by rw [h.1, h.2])]
    · rw [if_neg h, if_neg (fun he => h (hinj σ σ' c c' hκ he.symm))]
  have h4 : ∀ σ c c' i g m s z, κ σ = γ * c' →
      ∑ a, M a (mv σ c) * sheetSumMatrix κ mv pm B J γ (((pm σ i, g), m, a), c', s) z =
        if z.1.1 = i ∧ z.2 = c then J ((m, σ, g), s) z.1.2 else 0 := by
    intro σ c c' i g m s z hσ
    have key : ∀ σ', ∑ a, M a (mv σ c) * (if κ σ' = γ * c' ∧ pm σ' z.1.1 = pm σ i then
        B (mv σ' z.2) a * J ((m, σ', g), s) z.1.2 else 0) =
        if σ' = σ then (if z.1.1 = i ∧ z.2 = c then J ((m, σ, g), s) z.1.2 else 0) else 0 := by
      intro σ'
      by_cases hc : κ σ' = γ * c' ∧ pm σ' z.1.1 = pm σ i
      · simp only [if_pos hc]
        rw [show ∑ a, M a (mv σ c) * (B (mv σ' z.2) a * J ((m, σ', g), s) z.1.2) =
            (∑ a, M a (mv σ c) * B (mv σ' z.2) a) * J ((m, σ', g), s) z.1.2 by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm]
        rw [horth σ σ' c z.2 (hσ.trans hc.1.symm)]
        by_cases hss : σ' = σ
        · rw [hss] at hc ⊢
          have hi : z.1.1 = i := (pm σ).injective hc.2
          by_cases hcz : c = z.2
          · rw [if_pos ⟨rfl, hcz⟩, if_pos rfl, if_pos ⟨hi, hcz.symm⟩, one_mul]
          · rw [if_neg (fun h => hcz h.2), if_pos rfl, if_neg (fun h => hcz h.2.symm), zero_mul]
        · rw [if_neg (fun h => hss h.1.symm), if_neg hss, zero_mul]
      · simp only [if_neg hc, mul_zero, Finset.sum_const_zero]
        by_cases hss : σ' = σ
        · rw [hss] at hc
          rw [if_pos hss, if_neg (fun h => hc ⟨hσ, by rw [h.1]⟩)]
        · rw [if_neg hss]
    simp only [sheetSumMatrix, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [key, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨hMk, hcard, horth, h4, Matrix.of fun x y => ∑ σ, if κ σ = γ * y.2.1 ∧ y.1.1.1 = pm σ x.1.1 then
    J' x.1.2 ((y.1.2.1, σ, y.1.1.2), y.2.2) * M y.1.2.2 (mv σ x.2) else 0, ?_, ?_⟩
  · ext ⟨⟨i, z⟩, c⟩ ⟨⟨i₂, w⟩, c₂⟩
    have hL : ∀ σ, ∑ y, (if κ σ = γ * y.2.1 ∧ y.1.1.1 = pm σ i then
        J' z ((y.1.2.1, σ, y.1.1.2), y.2.2) * M y.1.2.2 (mv σ c) else 0) *
          sheetSumMatrix κ mv pm B J γ y ((i₂, w), c₂) =
        ∑ m, ∑ g, ∑ s, J' z ((m, σ, g), s) * (if i₂ = i ∧ c₂ = c then J ((m, σ, g), s) w else 0) := by
      intro σ
      have hc' : κ σ = γ * (γ⁻¹ * κ σ) := (mul_inv_cancel_left γ (κ σ)).symm
      rw [sum_nested_prod_eq_iterated_sum]
      dsimp only
      rw [Fintype.sum_eq_single (pm σ i)]
      swap
      · intro i' hne
        refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero
          fun g _ => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a _ => ?_
        rw [if_neg (fun h => hne h.2), zero_mul]
      rw [Fintype.sum_eq_single (γ⁻¹ * κ σ)]
      swap
      · intro c' hne
        have hne' : ¬ κ σ = γ * c' := fun h => hne (by rw [h, inv_mul_cancel_left])
        refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero
          fun g _ => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a _ => ?_
        rw [if_neg (fun h => hne' h.1), zero_mul]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl
        fun s _ => ?_
      have h4' := h4 σ c (γ⁻¹ * κ σ) i g m s ((i₂, w), c₂) hc'
      dsimp only at h4'
      rw [← h4', Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [if_pos ⟨hc', rfl⟩]
      ring
    have hJ1 : ∑ m, ∑ σ, ∑ g, ∑ s, J' z ((m, σ, g), s) * J ((m, σ, g), s) w = (1 : Matrix Z Z ℂ_[p]) z w := by
      rw [← hJ, Matrix.mul_apply]; simp only [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun σ _ => hL σ, Finset.sum_comm]
    by_cases hic : i₂ = i ∧ c₂ = c
    · simp only [if_pos hic]
      rw [hJ1, Matrix.one_apply, Matrix.one_apply, hic.1, hic.2]
      simp
    · simp only [if_neg hic, mul_zero, Finset.sum_const_zero]
      rw [Matrix.one_apply, if_neg]
      intro h
      apply hic
      simp only [Prod.mk.injEq] at h
      exact ⟨h.1.1.symm, h.2.symm⟩
  · intro x y
    rw [Matrix.of_apply]
    constructor
    · exact sum_mem fun σ _ => by
        split_ifs
        · exact mul_mem (hJ' _ _).1 (hMk _ _)
        · exact zero_mem _
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hR hR') fun σ _ => ?_
      split_ifs
      · rw [norm_mul, mul_comm R]
        exact mul_le_mul (hJ' _ _).2 (hMR _ _) (norm_nonneg _) hR'
      · rw [norm_zero]; exact mul_nonneg hR hR'

end MumfordTateTateForms.LU
