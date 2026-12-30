import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FiniteResolution.FiniteEndomorphism
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.CellResolutionFiniteness
open ArtinGalois.ArithmeticFiniteResolution

variable {G : Type} [Group G]

lemma lc_comp (L : (List G →₀ ℂ) →ₗ[ℂ] (List G →₀ ℂ)) (v : List G → (List G →₀ ℂ)) (w : List G →₀ ℂ) :
    L (Finsupp.linearCombination ℂ v w) = Finsupp.linearCombination ℂ (fun u => L (v u)) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s c => simp [Finsupp.linearCombination_single, map_smul]

lemma lc_add (v₁ v₂ : List G → (List G →₀ ℂ)) (w : List G →₀ ℂ) :
    Finsupp.linearCombination ℂ (fun u => v₁ u + v₂ u) w =
      Finsupp.linearCombination ℂ v₁ w + Finsupp.linearCombination ℂ v₂ w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single s c => simp [Finsupp.linearCombination_single, smul_add]

lemma lc_sub (v₁ v₂ : List G → (List G →₀ ℂ)) (w : List G →₀ ℂ) :
    Finsupp.linearCombination ℂ (fun u => v₁ u - v₂ u) w =
      Finsupp.linearCombination ℂ v₁ w - Finsupp.linearCombination ℂ v₂ w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single s c => simp [Finsupp.linearCombination_single, smul_sub]

lemma lc_single_one (w : List G →₀ ℂ) :
    Finsupp.linearCombination ℂ (fun u => Finsupp.single u (1 : ℂ)) w = w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s c => simp [Finsupp.linearCombination_single]

lemma boundary_homotopy_add_homotopy_boundary (f : List G → (List G →₀ ℂ)) (n : ℕ)
    (IH : ∀ u : List G, u.length = n →
      bd (hh f u) + Finsupp.linearCombination ℂ (hh f) (bdL u) = Finsupp.single u 1 - f u)
    (w : List G →₀ ℂ) (hw : ∀ u ∈ w.support, u.length = n) :
    bd (Finsupp.linearCombination ℂ (hh f) w) + Finsupp.linearCombination ℂ (hh f) (bd w) =
      w - Finsupp.linearCombination ℂ f w := by
  have e1 : Finsupp.linearCombination ℂ (hh f) (bd w) =
      Finsupp.linearCombination ℂ (fun u => Finsupp.linearCombination ℂ (hh f) (bdL u)) w := by
    rw [bd, lc_comp]
  rw [lc_comp, e1, ← lc_add, lc_congr_len _ (fun u => Finsupp.single u (1 : ℂ) - f u) n w hw (fun u hu => IH u hu),
    lc_sub, lc_single_one]

theorem htpy (f : List G → (List G →₀ ℂ)) (q : ℕ) (hf0 : f [] = Finsupp.single [] 1)
    (hfe : ∀ (γ : G) v, f (v.map (γ * ·)) = tr γ (f v))
    (hfc : ∀ σ : List G, σ.length ≤ q + 1 → bd (f σ) = Finsupp.linearCombination ℂ f (bdL σ)) :
    ∀ n, n ≤ q + 1 → ∀ τ : List G, τ.length = n →
      bd (hh f τ) + Finsupp.linearCombination ℂ (hh f) (bdL τ) = Finsupp.single τ 1 - f τ := by
  intro n
  induction n with
  | zero =>
    intro _ τ hτ
    rw [List.length_eq_zero_iff] at hτ
    subst hτ
    simp [hh_nil_eq_zero, bdL, hf0]
  | succ n ih =>
    intro hn τ hτ
    cases τ with
    | nil => simp at hτ
    | cons x s =>
      have hs : s.length = n := by simpa using hτ
      have hnorm := norm_eq x s
      rw [hh_cons_eq]
      set r := (x :: s).map (x⁻¹ * ·) with hr_def
      have hr : r.length = n + 1 := by rw [hr_def]; simp [hs]
      have hw : ∀ u ∈ (bdL r).support, u.length = n := by
        intro u hu; have := length_of_mem_support_listBoundary r u hu; omega
      have key := boundary_homotopy_add_homotopy_boundary f n (fun u hu => ih (by omega) u hu) (bdL r) hw
      rw [boundary_listBoundary, map_zero, add_zero] at key
      have hZ : bd (Finsupp.single r 1 - f r - Finsupp.linearCombination ℂ (hh f) (bdL r)) = 0 := by
        rw [map_sub, map_sub, key, bd_single, one_smul, hfc r (by omega)]
        abel
      rw [bd_tr, boundary_consChain₂, hZ, map_zero, sub_zero, ← hnorm, listBoundary_map_mul x r, lc_tr (hh f) x (fun u => hh_map_mul_left f x u), hfe x r,
        ← tr_single x r, map_sub, map_sub]
      abel

theorem finRes_of_finEndo (q : ℕ) (h : FinEndo G q) : FinRes G q := by
  obtain ⟨T, f, hf0, hfe, hfs, hfc⟩ := h
  refine ⟨T, fun σ => if σ.length = q + 1 then f σ else 0, hh f, hh f, hh_nil_eq_zero f, fun γ v => hh_map_mul_left f γ v, ?_, ?_⟩
  · intro σ u hu
    by_cases h : σ.length = q + 1
    · dsimp only at hu; rw [if_pos h] at hu; exact hfs σ h u hu
    · dsimp only at hu; rw [if_neg h] at hu; simp at hu
  · intro σ hσ
    have e := htpy f q hf0 hfe hfc (q + 1) le_rfl σ hσ
    have e' : Finsupp.linearCombination ℂ bdL (hh f σ) + Finsupp.linearCombination ℂ (hh f) (bdL σ) =
        Finsupp.single σ 1 - f σ := e
    dsimp only
    rw [if_pos hσ, add_assoc, e']
    abel

end ArtinGaloisProofs.CellResolutionFiniteness
