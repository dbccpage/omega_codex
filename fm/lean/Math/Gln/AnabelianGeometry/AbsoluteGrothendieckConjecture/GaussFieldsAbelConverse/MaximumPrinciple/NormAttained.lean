import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.GaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.RootBounds

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

theorem exists_degLe_coeff {k : Type} [Field k] {g : ℕ} (Z : Polynomial (MvPolynomial (Fin g) k)) :
    ∃ d, ∀ j, DegLe d (Z.coeff j) := by
  refine ⟨(Finset.range (Z.natDegree + 1)).sup fun j => (Z.coeff j).totalDegree, fun j i => ?_⟩
  rcases le_or_gt j Z.natDegree with hj | hj
  · exact (MvPolynomial.degreeOf_le_totalDegree _ i).trans
      (Finset.le_sup (f := fun j => (Z.coeff j).totalDegree)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  · rw [coeff_eq_zero_of_natDegree_lt hj, MvPolynomial.degreeOf_zero]; exact Nat.zero_le _

theorem pointEvalNormNonincreasing_of_minpolyCoeffBounds (hM : MinpolyCoeffBounds) : PointEvalNormNonincreasing := by
  intro p _ CC _ _ _ _ _ S x F hP Z hZn
  haveI : IsAlgClosed S.C' := S.C'_algClosed
  obtain ⟨c, hc⟩ := hM p CC S x F hP
  obtain ⟨hFm, hFx, -⟩ := hP
  obtain ⟨d, hd⟩ := exists_degLe_coeff Z
  obtain ⟨χ, hWP, -, hdvd, hco, hc0⟩ := hc d Z hd hZn
  obtain ⟨η, hηi, hηn⟩ := exists_norm_eval_eq_gaussNorm S.C' (χ.coeff 0)
  set Fη := F.map (MvPolynomial.eval η)
  have hF1 : F.natDegree ≠ 0 := by
    intro h0
    rw [hFm.natDegree_eq_zero] at h0
    rw [h0, eval₂_one] at hFx; exact one_ne_zero hFx
  have hFηm : Fη.Monic := hFm.map _
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_root Fη (by
    rw [degree_eq_natDegree hFηm.ne_zero, hFm.natDegree_map]; exact_mod_cast hF1)
  have hroot : ∀ χ' Z' : Polynomial (MvPolynomial (Fin S.g) S.C'), F ∣ χ'.comp Z' →
      (χ'.map (MvPolynomial.eval η)).eval (Z'.eval₂ (MvPolynomial.eval η) ξ) = 0 := by
    rintro χ' Z' ⟨G, hG⟩
    rw [eval_map, ← eval₂_comp, hG, eval₂_mul]
    have : F.eval₂ (MvPolynomial.eval η) ξ = 0 := by rw [← eval_map]; exact hξ
    rw [this, zero_mul]
  have hgn : ∀ P : MvPolynomial (Fin S.g) S.C', mvPolynomialGaussNorm P = ‖ev S P‖ := fun P => (S.gauss P).symm
  have hcoef : ∀ (χ' : Polynomial (MvPolynomial (Fin S.g) S.C')) (r : ℝ), χ'.Monic →
      (∀ j, ‖ev S (χ'.coeff j)‖ ≤ r ^ (χ'.natDegree - j)) →
      ∀ j, ‖(χ'.map (MvPolynomial.eval η)).coeff j‖ ≤
        r ^ ((χ'.map (MvPolynomial.eval η)).natDegree - j) := by
    intro χ' r hm h j
    rw [coeff_map, hm.natDegree_map]
    exact (norm_eval_le_gaussNorm S.C' _ η hηi).trans ((hgn _).trans_le (h j))
  have hle : ∀ Z' : Polynomial (MvPolynomial (Fin S.g) S.C'), Z'.natDegree < F.natDegree →
      ‖((Z'.eval₂ (MvPolynomial.eval η) ξ : S.C') : CC)‖ ≤ ‖Z'.eval₂ (ev S) x‖ := by
    intro Z' hZ'
    obtain ⟨d', hd'⟩ := exists_degLe_coeff Z'
    obtain ⟨χ', hWP', -, hdvd', hco', -⟩ := hc d' Z' hd' hZ'
    exact norm_root_le_of_norm_coeff_le (χ'.map (MvPolynomial.eval η)) (hWP'.1.map _) (norm_nonneg _)
      (hcoef χ' _ hWP'.1 hco') _ (hroot χ' Z' hdvd')
  refine ⟨η, ξ, ?_, hle⟩
  have hχm : χ.Monic := hWP.1
  refine norm_root_eq_of_norm_coeff_zero_eq (χ.map (MvPolynomial.eval η)) (hχm.map _) (IsAlgClosed.splits _)
    (norm_nonneg _) (fun a ha => norm_root_le_of_norm_coeff_le _ (hχm.map _) (norm_nonneg _) (hcoef χ _ hχm hco) a
      ((mem_roots (hχm.map _).ne_zero).1 ha)) ?_ _ (hroot χ Z hdvd)
  rw [coeff_map, hχm.natDegree_map]
  change ‖((MvPolynomial.eval η (χ.coeff 0) : S.C') : CC)‖ = _
  rw [hηn, hgn, hc0]

end AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

end
