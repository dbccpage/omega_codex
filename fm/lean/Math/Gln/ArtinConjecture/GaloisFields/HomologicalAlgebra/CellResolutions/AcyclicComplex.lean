import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.CellResolutions.Cells
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.IntegralCellResolution

theorem cst_comp {α β δ : Type} (f : α → β →₀ ℤ) (g : β → δ →₀ ℤ)
    (h : Function.Exact (Finsupp.linearCombination ℤ f) (Finsupp.linearCombination ℤ g)) (a : α) :
    Finsupp.linearCombination ℂ (cst g) (cst f a) = 0 := by
  have := (transfer f g h).apply_apply_eq_zero (Finsupp.single a 1)
  rwa [Finsupp.linearCombination_single, one_smul] at this

variable {Γ : Type} [Group Γ] (m : ℕ → ℕ) (dP : ∀ k, Fin (m (k + 1)) × Γ → (Fin (m k) × Γ →₀ ℤ))
  (n : Fin (m 0) → ℤ) (j0 : Fin (m 0))

theorem dC_equivariant (heq : ∀ k (γ : Γ) p, dP k (sm γ p) = (dP k p).mapDomain (sm γ)) (k : ℕ) (γ : Γ)
    (p : Fin (m (k + 1)) × Γ) : dC m dP n j0 k (sm γ p) = (dC m dP n j0 k p).mapDomain (sm γ) := by
  cases k with
  | zero =>
    show Finsupp.linearCombination ℂ (th n j0) (cst (dP 0) (sm γ p)) =
      (Finsupp.linearCombination ℂ (th n j0) (cst (dP 0) p)).mapDomain (sm γ)
    rw [cst_equiv _ γ (heq 0 γ) p, lc_equiv _ γ (th_equiv n j0 γ)]
  | succ k => exact cst_equiv _ γ (heq (k + 1) γ) p

theorem linearCombination_dC_dC_succ_eq_zero (hk : ∀ k, Function.Exact (Finsupp.linearCombination ℤ (dP (k + 1)))
    (Finsupp.linearCombination ℤ (dP k))) (k : ℕ) (p : Fin (m (k + 2)) × Γ) :
    Finsupp.linearCombination ℂ (dC m dP n j0 k) (dC m dP n j0 (k + 1) p) = 0 := by
  cases k with
  | zero =>
    show Finsupp.linearCombination ℂ (fun p => Finsupp.linearCombination ℂ (th n j0) (cst (dP 0) p))
      (cst (dP 1) p) = 0
    rw [lc_comp, cst_comp _ _ (hk 0), map_zero]
  | succ k => exact cst_comp _ _ (hk (k + 1)) p

theorem cellRes_of (heq : ∀ k (γ : Γ) p, dP k (sm γ p) = (dP k p).mapDomain (sm γ))
    (h0 : Function.Exact (Finsupp.linearCombination ℤ (dP 0))
      (Finsupp.linearCombination ℤ (fun p : Fin (m 0) × Γ => Finsupp.single () (n p.1))))
    (hk : ∀ k, Function.Exact (Finsupp.linearCombination ℤ (dP (k + 1))) (Finsupp.linearCombination ℤ (dP k)))
    (hj : n j0 ≠ 0) (q : ℕ) : ArtinGalois.ArithmeticCellResolution.CellRes Γ q := by
  have ex0 := transfer _ _ h0
  refine ⟨Cell Γ m, cact m, fun c => c.1,
    (Finset.univ : Finset (Σ k : Fin (q + 2), Fin (m k))).image (fun x => cm m x.1 (x.2, 1)),
    dd m dP n j0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro γ ⟨k, i, g⟩ h
    have h2 : γ * g = g := congrArg (fun c : Cell Γ m => c.2.2) h
    calc γ = γ * g * g⁻¹ := by group
      _ = 1 := by rw [h2]; group
  · intro γ c; rfl
  · rintro ⟨k, i, g⟩ hk'
    have hk2 : k ≤ q + 1 := hk'
    refine ⟨g, cm m k (i, 1), Finset.mem_image.2 ⟨⟨⟨k, by omega⟩, i⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    show (⟨k, (i, g)⟩ : Cell Γ m) = ⟨k, (i, g * 1)⟩
    rw [mul_one]
  · rintro γ ⟨k, p⟩
    cases k with
    | zero =>
      show dd m dP n j0 (cm m 0 (sm γ p)) = (dd m dP n j0 (cm m 0 p)).mapDomain (γ • ·)
      rw [dd_cm_zero, dd_cm_zero, Finsupp.mapDomain_zero]
    | succ k =>
      show dd m dP n j0 (cm m (k + 1) (sm γ p)) = (dd m dP n j0 (cm m (k + 1) p)).mapDomain (γ • ·)
      rw [dd_cm_succ, dd_cm_succ, dC_equivariant m dP n j0 heq, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      rfl
  · rintro ⟨k, p⟩ c' hc'
    cases k with
    | zero =>
      have e : dd m dP n j0 ⟨0, p⟩ = 0 := rfl
      rw [e] at hc'
      simp at hc'
    | succ k =>
      have e := supp_cm m k (dC m dP n j0 k p) c' hc'
      show c'.1 + 1 = k + 1
      rw [e]
  · rintro ⟨k, p⟩
    cases k with
    | zero =>
      show Finsupp.linearCombination ℂ (dd m dP n j0) 0 = 0
      simp
    | succ k =>
      show Finsupp.linearCombination ℂ (dd m dP n j0) ((dC m dP n j0 k p).mapDomain (cm m k)) = 0
      cases k with
      | zero => exact linearCombination_dd_mapDomain_zero m dP n j0 _
      | succ k => rw [linearCombination_dd_mapDomain_succ, linearCombination_dC_dC_succ_eq_zero m dP n j0 hk, Finsupp.mapDomain_zero]
  · rintro ⟨k, p⟩ hk1
    have e : k = 1 := hk1
    subst e
    show ((dC m dP n j0 0 p).mapDomain (cm m 0)).sum (fun _ a => a) = 0
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), sum_eq_lc]
    show Finsupp.linearCombination ℂ (fun _ => (1 : ℂ))
      (Finsupp.linearCombination ℂ (th n j0) (cst (dP 0) p)) = 0
    rw [sum_th]
    have h1 := cst_comp _ _ h0 p
    rw [aug_eq] at h1
    exact Finsupp.single_eq_zero.1 h1
  · exact ⟨cm m 0 (j0, 1), rfl⟩
  · intro z hz hs
    obtain ⟨z', rfl⟩ := deg_rep m 0 z hz
    have hy : Finsupp.linearCombination ℂ (cst fun p : Fin (m 0) × Γ => Finsupp.single () (n p.1))
        (Finsupp.linearCombination ℂ (thi n j0) z') = 0 := by
      rw [aug_eq, ← sum_th, linearCombination_th_thi_cancel n j0 hj, ← sum_eq_lc]
      rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at hs
      rw [hs, Finsupp.single_zero]
    obtain ⟨w, hw⟩ := (ex0 _).1 hy
    refine ⟨w.mapDomain (cm m 1), supp_cm m 1 w, ?_⟩
    rw [linearCombination_dd_mapDomain_succ]
    show (Finsupp.linearCombination ℂ (fun p => Finsupp.linearCombination ℂ (th n j0) (cst (dP 0) p)) w).mapDomain
      (cm m 0) = _
    rw [lc_comp, hw, linearCombination_th_thi_cancel n j0 hj]
  · intro k hk1 _ z hz hdz
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', rfl⟩ := deg_rep m (k + 1) z hz
    rw [linearCombination_dd_mapDomain_succ] at hdz
    have h1 : Finsupp.linearCombination ℂ (dC m dP n j0 k) z' = 0 :=
      Finsupp.mapDomain_injective (cm_inj m k) (hdz.trans Finsupp.mapDomain_zero.symm)
    have h2 : Finsupp.linearCombination ℂ (cst (dP k)) z' = 0 := by
      cases k with
      | zero =>
        have h3 : Finsupp.linearCombination ℂ (th n j0) (Finsupp.linearCombination ℂ (cst (dP 0)) z') = 0 := by
          rw [← lc_comp]; exact h1
        rw [← linearCombination_thi_th_cancel n j0 hj (Finsupp.linearCombination ℂ (cst (dP 0)) z'), h3, map_zero]
      | succ k => exact h1
    obtain ⟨w, hw⟩ := ((transfer _ _ (hk k)) z').1 h2
    refine ⟨w.mapDomain (cm m (k + 2)), supp_cm m (k + 2) w, ?_⟩
    rw [linearCombination_dd_mapDomain_succ]
    show (Finsupp.linearCombination ℂ (cst (dP (k + 1))) w).mapDomain (cm m (k + 1)) = _
    rw [hw]

end ArtinGaloisProofs.IntegralCellResolution
