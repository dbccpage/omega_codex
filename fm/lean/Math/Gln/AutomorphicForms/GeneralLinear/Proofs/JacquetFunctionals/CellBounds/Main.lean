import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.CellBounds.BaseCase

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CellWordDerivatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem wordDeriv_smul_add (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) {m : ℕ} {M : List CharacterEntry} {f f' : GL (Fin m) 𝕜 → ℂ} (h : f ∈ NormalisedPrincipalSeries M) (h' : f' ∈ NormalisedPrincipalSeries M) (c : ℂ)
    (w : List (Fin m × Fin m × Bool)) : wordDerivative w (c • f + f') = c • wordDerivative w f + wordDerivative w f' := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change fld p (wordDerivative w (c • f + f')) = c • fld p (wordDerivative w f) + fld p (wordDerivative w f')
    rw [ih]
    exact (k1b 𝕜 m _ _ ((k1d 𝕜 m M f f h h).2.2.2.1 w).1 ((k1d 𝕜 m M f' f' h' h').2.2.2.1 w).1 _).2.2.2.1 c

theorem wordDeriv_concat {m : ℕ} (w : List (Fin m × Fin m × Bool)) (p) (f : GL (Fin m) 𝕜 → ℂ) : wordDerivative (w ++ [p]) f = wordDerivative w (fld p f) := by
  simp [wordDerivative]

def Gd {m : ℕ} (M : List CharacterEntry) (N : ℕ) (f : GL (Fin m) 𝕜 → ℂ) (b : ℝ) : Prop := f ∈ NormalisedPrincipalSeries M ∧ PBk N f b

theorem Gd_smul_add (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) {m : ℕ} {M : List CharacterEntry} {N : ℕ} {f f' : GL (Fin m) 𝕜 → ℂ} {b b' : ℝ} (h : Gd M N f b) (h' : Gd M N f' b') (c : ℂ) :
    Gd M N (c • f + f') (‖c‖ * b + b') := by
  refine ⟨(k1d 𝕜 m M f f' h.1 h'.1).1 c, fun w hw x hx => ?_⟩
  rw [wordDeriv_smul_add k1b k1d h.1 h'.1]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h'.2 w hw x hx))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h.2 w hw x hx) (norm_nonneg _)
theorem derivBounded_add (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) {m : ℕ} {M : List CharacterEntry} {N : ℕ} {f f' : GL (Fin m) 𝕜 → ℂ} {b b' : ℝ} (h : Gd M N f b) (h' : Gd M N f' b') :
    Gd M N (f + f') (b + b') := by
  simpa using Gd_smul_add k1b k1d h h' 1
theorem derivBounded_zero (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) {m : ℕ} {M : List CharacterEntry} {N : ℕ} {f : GL (Fin m) 𝕜 → ℂ} (h : f ∈ NormalisedPrincipalSeries M) : Gd M N (0 : GL (Fin m) 𝕜 → ℂ) 0 := by
  have e : (0 : GL (Fin m) 𝕜 → ℂ) = (-1 : ℂ) • f + f := by simp
  refine ⟨by simpa using smul_mem_inducedSpace₂ k1d h 0, fun w _ x _ => ?_⟩
  rw [e, wordDeriv_smul_add k1b k1d h h]; simp
theorem derivBounded_smul (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) {m : ℕ} {M : List CharacterEntry} {N : ℕ} {f : GL (Fin m) 𝕜 → ℂ} {b : ℝ} (h : Gd M N f b) (c : ℂ) :
    Gd M N (c • f) (‖c‖ * b) := by
  simpa using Gd_smul_add k1b k1d h (derivBounded_zero k1b k1d h.1) c
theorem derivBounded_sum (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) {m : ℕ} {M : List CharacterEntry} {N : ℕ} {f0 : GL (Fin m) 𝕜 → ℂ} (h0 : f0 ∈ NormalisedPrincipalSeries M) {ι : Type} (s : Finset ι)
    (f : ι → GL (Fin m) 𝕜 → ℂ) (b : ι → ℝ) (h : ∀ i ∈ s, Gd M N (f i) (b i)) : Gd M N (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using derivBounded_zero k1b k1d h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact derivBounded_add k1b k1d (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem ind (k1b : LieDerivativeRules) (k1c : ChainRuleAlongCurve) (k1d : InducedSpaceStability) (k2 : St_k2) (k3 : SmoothNormPolynomialGrowth) (cell : St_cell) (cel0 : CellSectionExtensionality) (L : List CharacterEntry) (R : ℝ) (N : ℕ) :
    ∀ β : (Fin n → 𝕜) → ℂ, IsSmoothCompactlySupported β → ∃ C : ℝ, 0 ≤ C ∧ ∀ M, IsNearExponentList (n + 1) L R M → ∀ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M, ∀ B, PBk N φ B → PBk N (TT M φ β) (C * B) := by
  induction N with
  | zero =>
    intro β hβ
    obtain ⟨C, C0, hC⟩ := base k2 k3 L R hβ
    refine ⟨C, C0, fun M hM φ hφ B hB w hw x hx => ?_⟩
    have : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)
    subst this
    exact hC M hM φ hφ B hB x hx
  | succ N ih =>
    intro β hβ
    choose! Cf hC0 hC using ih
    let Xp : Fin (n + 1) × Fin (n + 1) × Bool → Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := fun p => single p.1 p.2.1 (if p.2.2 then RCLike.I else 1)
    let K : Fin (n + 1) × Fin (n + 1) × Bool → ℝ := fun p => ∑ q, Cf (bq (Xp p) β q) + Cf (b0 (Xp p) β) + (‖(L.getD n 0).2‖ + R) * Cf (b1 (Xp p) β) +
      ‖((L.getD n 0).1 : ℂ)‖ * Cf (b2 (Xp p) β)
    have R0 : ∀ M, IsNearExponentList (n + 1) L R M → ‖(M.getD n 0).2‖ ≤ ‖(L.getD n 0).2‖ + R := by
      intro M hM
      have := (hM n (Nat.lt_succ_self n)).2
      have t := norm_sub_norm_le (M.getD n 0).2 (L.getD n 0).2
      linarith
    by_cases hne : ∃ M, IsNearExponentList (n + 1) L R M
    swap
    · exact ⟨0, le_rfl, fun M hM => absurd ⟨M, hM⟩ hne⟩
    obtain ⟨M0, hM0⟩ := hne
    have R1 : 0 ≤ ‖(L.getD n 0).2‖ + R := (norm_nonneg _).trans (R0 M0 hM0)
    have K0 : ∀ p, 0 ≤ K p := fun p => by
      have a1 := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => hC0 _ (Bp_bq_of_Bp (Xp p) hβ q)
      have a2 := hC0 _ (Bp_b0_of_Bp (Xp p) hβ)
      have a3 := mul_nonneg R1 (hC0 _ (Bp_b1_of_Bp (Xp p) hβ))
      have a4 := mul_nonneg (norm_nonneg ((L.getD n 0).1 : ℂ)) (hC0 _ (Bp_b2_of_Bp (Xp p) hβ))
      simp only [K]; linarith
    refine ⟨Cf β + ∑ p, K p, add_nonneg (hC0 β hβ) (Finset.sum_nonneg fun p _ => K0 p), fun M hM φ hφ B hB w hw x hx => ?_⟩
    have B0 : 0 ≤ B := (norm_nonneg _).trans (hB [] (by simp) 1 (by simp [IsUnitaryGL]))
    have hBN : PBk N φ B := fun w hw => hB w (by omega)
    have hBq : ∀ q, PBk N (fld q φ) B := fun q w hw x hx => by
      rw [← wordDeriv_concat]; exact hB _ (by simp; omega) x hx
    have hq : ∀ q, fld q φ ∈ NormalisedPrincipalSeries M := fun q => (k1d 𝕜 n M φ φ hφ hφ).2.1 _
    rcases List.eq_nil_or_concat w with rfl | ⟨w', p, rfl⟩
    · refine (hC β hβ M hM φ hφ B hBN [] (by simp) x hx).trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => K0 p)) B0
    · have hw' : w'.length ≤ N := by simp at hw; omega
      rw [List.concat_eq_append, wordDeriv_concat]
      have st : fld p (TT M φ β) = _ := step k1b k1c k1d cell cel0 hφ hβ (Xp p)
      rw [st]
      have G := derivBounded_add k1b k1d (derivBounded_add k1b k1d (derivBounded_add k1b k1d
        (derivBounded_sum k1b k1d (N := N) (cell 𝕜 n M φ hφ β hβ).1 Finset.univ (fun q => TT M (fld q φ) (bq (Xp p) β q)) (fun q => Cf (bq (Xp p) β q) * B)
          fun q _ => ⟨(cell 𝕜 n M _ (hq q) _ (Bp_bq_of_Bp (Xp p) hβ q)).1, hC _ (Bp_bq_of_Bp (Xp p) hβ q) M hM _ (hq q) B (hBq q)⟩)
        ⟨(cell 𝕜 n M _ hφ _ (Bp_b0_of_Bp (Xp p) hβ)).1, hC _ (Bp_b0_of_Bp (Xp p) hβ) M hM _ hφ B hBN⟩)
        (derivBounded_smul k1b k1d ⟨(cell 𝕜 n M _ hφ _ (Bp_b1_of_Bp (Xp p) hβ)).1, hC _ (Bp_b1_of_Bp (Xp p) hβ) M hM _ hφ B hBN⟩ (M.getD n 0).2))
        (derivBounded_smul k1b k1d ⟨(cell 𝕜 n M _ hφ _ (Bp_b2_of_Bp (Xp p) hβ)).1, hC _ (Bp_b2_of_Bp (Xp p) hβ) M hM _ hφ B hBN⟩ ((M.getD n 0).1 : ℂ))
      refine (G.2 w' hw' x hx).trans ?_
      have s1 : K p ≤ ∑ p, K p := Finset.single_le_sum (fun p _ => K0 p) (Finset.mem_univ p)
      have s2 : K p * B ≤ (Cf β + ∑ p, K p) * B := mul_le_mul_of_nonneg_right (by linarith [hC0 β hβ]) B0
      refine le_trans ?_ s2
      rw [(hM n (Nat.lt_succ_self n)).1, ← Finset.sum_mul]
      have s3 : ‖(M.getD n 0).2‖ * (Cf (b1 (Xp p) β) * B) ≤ (‖(L.getD n 0).2‖ + R) * (Cf (b1 (Xp p) β) * B) :=
        mul_le_mul_of_nonneg_right (R0 M hM) (mul_nonneg (hC0 _ (Bp_b1_of_Bp (Xp p) hβ)) B0)
      simp only [K]
      nlinarith [s3]

theorem main : St_k1 → LieDerivativeRules → ChainRuleAlongCurve → InducedSpaceStability → St_k2 → SmoothNormPolynomialGrowth → St_cell → CellSectionExtensionality → CellSectionNormBound := by
  intro _ k1b k1c k1d k2 k3 cell cel0 𝕜 _ n L R N β hβ
  obtain ⟨C, -, hC⟩ := ind k1b k1c k1d k2 k3 cell cel0 L R N β hβ
  exact ⟨C, hC⟩

end GeneralLinearForms.Proofs₂.CellWordDerivatives
