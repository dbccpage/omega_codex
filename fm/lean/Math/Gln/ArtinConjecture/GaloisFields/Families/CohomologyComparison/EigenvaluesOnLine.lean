import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.OperatorsOnLineDefs
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.SelectedVectorRoots
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.SelectedLineOperators
open ArtinGalois.Fam ArtinGalois.ParahoricJacquetModule
open LocalCorrespondence (lf)
open DworkFamily.St (Ql)

theorem cong_inv {p : ℕ} [Fact p.Prime] {a s : Ql p} (hs : ‖s‖ = 1) (hss : s * s = 1) (h : ‖a - s‖ < 1) :
    ‖a⁻¹ - s‖ < 1 := by
  have ha : ‖a‖ = 1 := by
    have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - s) (y := s) (by rw [hs]; exact h.ne)
    rw [sub_add_cancel, hs, max_eq_right h.le] at e
    exact e
  have ha0 : a ≠ 0 := fun e => by simp [e] at ha
  have e : a⁻¹ - s = -(a⁻¹ * s) * (a - s) := by
    have : -(a⁻¹ * s) * (a - s) = a⁻¹ * (s * s) - (a⁻¹ * a) * s := by ring
    rw [this, hss, inv_mul_cancel₀ ha0]; ring
  rw [e, norm_mul, norm_neg, norm_mul, norm_inv, ha, hs]
  simpa using h

theorem cast_triangular_pred_sub_mul (j b : ℕ) :
    ((j : ℝ) * ((j : ℝ) - 1) / 2 - j * b) = ((((j * (j - 1) / 2 : ℕ) : ℤ) - (j * b : ℕ) : ℤ) : ℝ) := by
  have h : ((j * (j - 1) / 2 : ℕ) : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_pred_self j).two_dvd (by norm_num)]
    rcases j with _ | j <;> simp
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, h, Nat.cast_mul]

theorem cast_triangular_succ (j : ℕ) : ((j : ℝ) * ((j : ℝ) + 1) / 2) = ((j * (j + 1) / 2 : ℕ) : ℝ) := by
  rw [Nat.cast_div (Nat.even_mul_succ_self j).two_dvd (by norm_num)]
  push_cast; rfl

set_option maxHeartbeats 800000 in
theorem eigenvalues_on_line_of_inputs (hC : CmpOpL) (hK : HeckeEigenlineAtAuxPlace) (h4 : L4) (h41 : InvertiblePartIsoJacquet) (h43 : TwoBlockEigenspaceLine) : ComplexAuxPlaceOperatorProperty := by
  intro B D c W0 C hOK hS n χ φ f hn hμ hF hE i w hw ar ε r hL e Φ U he hΦ hB
  have hp2 : B.p ≠ 2 := by have := B.h7; omega
  have hR : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w := ⟨D.q i n, by simp [Datum.AuxiliaryPlaceSet₂, hn], hw⟩
  obtain ⟨σ, χq, hg, hχ, hq, hC3, hroots, hline⟩ :=
    hK B D c W0 hOK.2 hOK.1 n χ f φ hn hμ hF hE i w hw hR ar ε r hL e Φ U he hΦ hB
  obtain ⟨πU, hπ, c0, hc⟩ := hC B D c W0 C hOK.2 hOK.1 hS n χ f φ hμ hF hE
  obtain ⟨c1, hc1⟩ := hline πU hπ
  obtain ⟨o, ho⟩ := hc (max c0 c1) (le_max_left _ _)
  have hl := hc1 (max c0 c1) (le_max_right _ _) o
  have hline1 := (h43 B.p hp2 B.iC ar ε r hL (lf w) B.b σ hg hq (ar (lf w) Φ) χq hχ Φ rfl).1 hC3
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ {v | v ∈ InvertiblePartEigenspace σ (B.b + 1) 1 (ar (lf w) Φ) χq ∧ ∃ cp cm : ℕ → ℂ,
      RootsCong B.iC ((lf w).q : ℝ) (B.b + 1) (fun j => ((j : ℝ) * (j - 1) / 2 - j * B.b)) cp 1 ∧
      RootsCong B.iC ((lf w).q : ℝ) B.b (fun j => ((j : ℝ) * (j + 1) / 2)) cm (-1) ∧
      (∀ j, 1 ≤ j → j ≤ B.b + 1 → GEv (hkJ σ (B.b + 1) χq (ArtinGalois.CyclicBaseChangeInputs.lp j (ar (lf w) Φ))) (cp j) v) ∧
      (∃ cz : ℂ, cz ≠ 0 ∧ GEv (centralBlockOperator σ (B.b + 1) (ar (lf w) Φ)) cz v ∧ ∀ j, 1 ≤ j → j ≤ B.b →
        GEv (hkJ σ (B.b + 1) χq (ArtinGalois.CyclicBaseChangeInputs.lp (B.b + 1) (ar (lf w) Φ) * ArtinGalois.CyclicBaseChangeInputs.lm (B.b + 1) j (ar (lf w) Φ)))
          (cz * cm j) v) ∧ cp 0 = 1 ∧ cm 0 = 1}, v ≠ 0 := by
    by_contra hh
    push_neg at hh
    rw [Submodule.span_eq_bot.2 hh, finrank_bot] at hline1
    exact absurd hline1 (by norm_num)
  have hb : 2 * B.b + 1 - (B.b + 1) = B.b := by omega
  have hv' : v ∈ ArtinGaloisProofs.f43.SelectedSpanningSet σ B.iC (B.b + 1) (ar (lf w) Φ) χq := by
    rw [selectedVector_set_eq]
    exact hv
  obtain ⟨cp, cm, α, β, h0, h0', hgp, hgz, hz, hgm, hα, hβ, hP, hM, hr⟩ :=
    selectedVector_eigenvalues_two_blocks hL h4 h41 hg Φ hχ hv0 hv'
  have t := hl hline1 v hv hv0 cp cm h0 h0' hgp hgz hgm
  have hop := t.1
  have hom := t.2
  obtain ⟨g, hg'⟩ : ∃ g : Fin D.N → ℂ, g = fun j => if PlaceLiesAbove w (D.qt i n) then (U j).ρ Φ 0 0 else ((U j).ρ Φ 0 0)⁻¹ :=
    ⟨_, rfl⟩
  rw [← hg'] at hroots
  have hU : ∀ j : Fin D.N, ‖B.iC.symm ((U j).ρ Φ 0 0) - (if j.val < B.b + 1 then 1 else -1)‖ < 1 := hB.2
  have hgood : ∀ j : Fin D.N, ‖B.iC.symm (g j) - (if j.val < B.b + 1 then 1 else -1)‖ < 1 := by
    intro j
    have h := hU j
    rw [hg']
    by_cases ho : PlaceLiesAbove w (D.qt i n)
    · simp only [ho, if_true]; exact h
    · simp only [ho, if_false, map_inv₀]
      split_ifs at h ⊢ with hj
      · exact cong_inv norm_one (by ring) h
      · exact cong_inv (by simp) (by ring) h
  have hα' : ∀ j : Fin D.N, B.iC.symm (g j) =
      if PlaceLiesAbove w (D.qt i n) then B.iC.symm ((U j).ρ Φ 0 0) else (B.iC.symm ((U j).ρ Φ 0 0))⁻¹ := by
    intro j; simp only [hg']; split_ifs <;> simp only [map_inv₀]
  have polarization_condition := split_polys hp2 B.iC g hgood hα hβ (hroots.symm.trans hr)
  refine ⟨fun pl j => if pl then B.iC.symm (cp j) else B.iC.symm (cp (B.b + 1) * cm j), ?_, ?_, ?_⟩
  · intro pl j hj
    cases pl
    · exact (ho ⟨w, hR⟩ j _).2 hj (hom j hj)
    · exact (ho ⟨w, hR⟩ j _).1 hj (hop j hj)
  · rw [← Finset.prod_congr rfl (fun j _ => show (1 : Polynomial (Ql B.p)) - Polynomial.C (B.iC.symm (g j)) * X = _
      by rw [hα']), ← polarization_condition.1]
    refine Finset.sum_congr rfl fun j hj => congrArg (monomial j) ?_
    have hj' : j ≤ B.b + 1 := by simp at hj; omega
    rw [← hP j hj', ArtinGaloisProofs.f43.eP, cast_triangular_pred_sub_mul, Real.rpow_intCast, Complex.ofReal_zpow, Complex.ofReal_natCast]
    simp only [map_mul, map_pow, map_neg, map_one, map_zpow₀, map_natCast, if_true]
    rfl
  · rw [← Finset.prod_congr rfl (fun j _ => show (1 : Polynomial (Ql B.p)) - Polynomial.C (B.iC.symm (g j)) * X = _
      by rw [hα']), ← polarization_condition.2]
    refine Finset.sum_congr rfl fun j hj => congrArg (monomial j) ?_
    have hj' : j ≤ B.b := by simp at hj; omega
    have hz' : B.iC.symm (cp (B.b + 1)) ≠ 0 := by simpa using hz
    rw [← hM j hj', ArtinGaloisProofs.f43.eM, cast_triangular_succ, Real.rpow_natCast, Complex.ofReal_pow, Complex.ofReal_natCast]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, if_true, Bool.false_eq_true, if_false,
      mul_div_cancel_left₀ _ hz']
    rfl

end ArtinGaloisProofs.SelectedLineOperators
end
