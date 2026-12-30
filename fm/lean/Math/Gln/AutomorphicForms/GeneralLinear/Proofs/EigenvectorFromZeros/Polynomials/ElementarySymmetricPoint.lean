import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Polynomials.WeightedHomogeneousComponents

open MvPolynomial
namespace GeneralLinearForms.Proofs₂.ElementarySymmetricPoint

noncomputable def pt (m : ℕ) (β β' : Fin m → ℂ) : Fin m ⊕ Fin m → ℂ :=
  Sum.elim (fun i : Fin m => (Finset.univ.val.map β).esymm (i.val + 1))
    fun i : Fin m => (Finset.univ.val.map β').esymm (i.val + 1)

theorem one (m f₂ f₃ : ℕ) (i j a b : Fin m) (hij : i ≠ j) (hab : a ≠ b) :
    ∃ P : MvPolynomial (Fin m ⊕ Fin m) ℂ, P ≠ 0 ∧ ∀ (β β' : Fin m → ℂ) (t : ℂ),
      β i = t ^ f₂ * β j → β' a = t ^ f₃ * β' b → eval (pt m β β') P = 0 := by
  classical
  let ι := {s : Fin m ⊕ Fin m // s ≠ Sum.inl i}
  let Y : Fin m ⊕ Fin m → MvPolynomial ι ℂ := fun s => if h : s = Sum.inl i then 0 else X ⟨s, h⟩
  let B : Fin m → MvPolynomial ι ℂ := fun k =>
    if k = i then Y (Sum.inr a) ^ f₂ * Y (Sum.inl j) else Y (Sum.inl k)
  let B' : Fin m → MvPolynomial ι ℂ := fun k =>
    if k = a then Y (Sum.inr a) ^ f₃ * Y (Sum.inr b) else Y (Sum.inr k)
  let v : Fin m ⊕ Fin m → MvPolynomial ι ℂ :=
    Sum.elim (fun k => aeval B (esymm (Fin m) ℂ (k.val + 1)))
      (fun k => aeval B' (esymm (Fin m) ℂ (k.val + 1)))
  have hc : Fintype.card ι < Fintype.card (Fin m ⊕ Fin m) :=
    Fintype.card_subtype_lt (x := Sum.inl i) (fun h => h rfl)
  obtain ⟨P, hP, h0⟩ := dep hc v
  refine ⟨P, hP, fun β β' t h1 h2 => ?_⟩
  let p : ι → ℂ := fun s => if s.1 = Sum.inr a then t else Sum.elim β β' s.1
  have hY : ∀ s (h : s ≠ Sum.inl i), aeval p (Y s) = p ⟨s, h⟩ := fun s h => by
    simp only [Y, dif_neg h, aeval_X]
  have hB : (fun k => aeval p (B k)) = β := by
    funext k
    by_cases hk : k = i
    · simp only [B, if_pos hk, map_mul, map_pow]
      rw [hY _ (by simp), hY _ (by simpa using hij.symm), hk, h1]
      simp [p]
    · simp only [B, if_neg hk]
      rw [hY _ (by simpa using hk)]
      simp [p]
  have hB' : (fun k => aeval p (B' k)) = β' := by
    funext k
    by_cases hk : k = a
    · simp only [B', if_pos hk, map_mul, map_pow]
      rw [hY _ (by simp), hY _ (by simp), hk, h2]
      simp [p, hab.symm]
    · simp only [B', if_neg hk]
      rw [hY _ (by simp)]
      simp [p, hk]
  have h3 := congrArg (aeval p) h0
  rw [comp_aeval_apply, map_zero, aeval_eq_eval] at h3
  rw [← h3]
  congr 2
  funext s
  rcases s with k | k
  · simp only [pt, v, Sum.elim_inl]
    rw [comp_aeval_apply, hB, aeval_esymm_eq_multiset_esymm]
  · simp only [pt, v, Sum.elim_inr]
    rw [comp_aeval_apply, hB', aeval_esymm_eq_multiset_esymm]

theorem pt_scale (m f₂ f₃ : ℕ) (β β' : Fin m → ℂ) (s : ℂ) :
    pt m (fun i => s ^ f₂ * β i) (fun i => s ^ f₃ * β' i) = fun k =>
      s ^ ((Sum.elim (fun i : Fin m => (i.val + 1) * f₂) fun i : Fin m => (i.val + 1) * f₃) k)
        * pt m β β' k := by
  funext k
  rcases k with k | k
  · simp only [pt, Sum.elim_inl]
    rw [mul_comm _ f₂, pow_mul, ← esymm_smul, Multiset.map_map]; rfl
  · simp only [pt, Sum.elim_inr]
    rw [mul_comm _ f₃, pow_mul, ← esymm_smul, Multiset.map_map]; rfl

theorem main : GeneralLinearForms.EigenvectorFromZeros.St_pi2 := by
  classical
  intro m f₂ f₃ _ _
  have h1 : ∀ q : (Fin m × Fin m) × (Fin m × Fin m), ∃ P : MvPolynomial (Fin m ⊕ Fin m) ℂ, P ≠ 0 ∧
      (q.1.1 ≠ q.1.2 → q.2.1 ≠ q.2.2 → ∀ (β β' : Fin m → ℂ) (t : ℂ),
      β q.1.1 = t ^ f₂ * β q.1.2 → β' q.2.1 = t ^ f₃ * β' q.2.2 → eval (pt m β β') P = 0) := by
    intro q
    by_cases h : q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2
    · obtain ⟨P, hP, hv⟩ := one m f₂ f₃ _ _ _ _ h.1 h.2
      exact ⟨P, hP, fun _ _ => hv⟩
    · exact ⟨1, one_ne_zero, fun x y => absurd ⟨x, y⟩ h⟩
  choose R hR hv using h1
  have hne : (∏ q, R q) ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ => hR q
  have hvan : ∀ (β β' : Fin m → ℂ) (t : ℂ), (∃ i j, i ≠ j ∧ β i = t ^ f₂ * β j) →
      (∃ i j, i ≠ j ∧ β' i = t ^ f₃ * β' j) → eval (pt m β β') (∏ q, R q) = 0 := by
    rintro β β' t ⟨i, j, hij, e1⟩ ⟨a, b, hab, e2⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ((i, j), (a, b))) (hv _ hij hab β β' t e1 e2)
  obtain ⟨d, hd⟩ := exists_comp
    (Sum.elim (fun i : Fin m => (i.val + 1) * f₂) fun i : Fin m => (i.val + 1) * f₃) _ hne
  refine ⟨_, d, hd, weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  rintro β β' t ⟨i, j, hij, e1⟩ ⟨a, b, hab, e2⟩
  refine comp_vanish _ _ (pt m β β') (fun s => ?_) d
  rw [← pt_scale]
  exact hvan _ _ t ⟨i, j, hij, by rw [e1]; ring⟩ ⟨a, b, hab, by rw [e2]; ring⟩

end GeneralLinearForms.Proofs₂.ElementarySymmetricPoint
