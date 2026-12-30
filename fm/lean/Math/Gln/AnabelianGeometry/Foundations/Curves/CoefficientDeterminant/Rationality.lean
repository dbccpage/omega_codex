import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.DeterminantMem
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.DivisorIndependence
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.CoefficientMap
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.PointAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem nInf_nonneg {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (N : ℕ) (V : C.CurvePlace₂) : 0 ≤ C.nInf N V := by
  simp only [Cv.nInf, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> positivity

theorem curveWithFormSecondStatement_of_rationalSpan (hJp : RationalSpanStatement) : CurveWithFormSecondStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Φ d L D hd hdeg hpt htinf
  have hc : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hinf : C.IsRationalPointOver L C.inf := infinityRationalBaseChange_of_coefficients laurentExpansion_Cf_holds p K k Ω hp hU C hC L
  have hdv := Cv.place_deg_eq_one_of_hasLaurentCoefficients hc Φ
  have hadd : ∀ A A' : C.Dv, (A + A').deg = A.deg + A'.deg := fun A A' =>
    (B.degHom Ω C.F).map_add A A'
  obtain ⟨E, hE⟩ : ∃ E : C.Dv, E = D.mapRange abs abs_zero + Φ.D₀.mapRange abs abs_zero +
      C.nInf C.g := ⟨_, rfl⟩
  have hEV : ∀ V, E V = |D V| + |Φ.D₀ V| + C.nInf C.g V := by
    intro V; rw [hE]; simp
  have h2E : ∀ V, (2 • E) V = 2 * E V := by intro V; simp
  have hD : D ≤ 2 • E := by
    intro V
    rw [h2E, hEV]
    linarith [le_abs_self (D V), abs_nonneg (Φ.D₀ V), abs_nonneg (D V), nInf_nonneg C C.g V]
  have hD₀ : Φ.D₀ ≤ 2 • E := by
    intro V
    rw [h2E, hEV]
    linarith [le_abs_self (Φ.D₀ V), abs_nonneg (Φ.D₀ V), abs_nonneg (D V), nInf_nonneg C C.g V]
  have hEdeg : (C.g : ℤ) ≤ E.deg := by
    have h1 : 0 ≤ B.HDiv.deg (D.mapRange abs abs_zero : C.Dv) :=
      Cv.deg_nonneg_of_nonneg_of_place_deg_one hdv (fun V => by simp)
    have h2 : 0 ≤ B.HDiv.deg (Φ.D₀.mapRange abs abs_zero : C.Dv) :=
      Cv.deg_nonneg_of_nonneg_of_place_deg_one hdv (fun V => by simp)
    have h3 : (C.nInf C.g).deg = C.g := by
      have := (B.degHom Ω C.F).map_zsmul (C.g : ℤ) (Finsupp.single C.inf 1 : C.Dv)
      change B.HDiv.deg ((C.g : ℤ) • Finsupp.single C.inf 1) = _ at this
      rw [Cv.nInf, this, smul_eq_mul]
      change (C.g : ℤ) * B.HDiv.deg (Finsupp.single C.inf 1 : C.Dv) = _
      rw [Cv.deg_single_one_of_place_deg_one₂ hdv, mul_one]
    rw [hE, hadd, hadd, h3]
    linarith
  have hall : ∀ V : C.CurvePlace₂, (2 • E) V ≠ 0 ∨ D V ≠ 0 ∨ Φ.D₀ V ≠ 0 → C.IsRationalPointOver L V ∧ Φ.t V ∈ C.FunctionSubfieldOver L := by
    intro V hV
    by_cases hVi : V = C.inf
    · subst hVi; exact ⟨hinf, htinf⟩
    have hn0 : C.nInf C.g V = 0 := by
      simp [Cv.nInf, Ne.symm hVi]
    have hDV : D V ≠ 0 ∨ Φ.D₀ V ≠ 0 := by
      rcases hV with h | h
      · rw [h2E, hEV, hn0] at h
        by_contra hh
        push Not at hh
        apply h
        rw [hh.1, hh.2]; simp
      · exact h
    apply hpt V
    rcases hDV with h | h
    · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h)
    · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.2 h)
  have hsupp : ∀ V ∈ (2 • E).support, C.IsRationalPointOver L V := fun V hV =>
    (hall V (Or.inl (Finsupp.mem_support_iff.1 hV))).1
  have hJ := hJp p K k Ω hp hU C hC L (2 • E) hsupp
  obtain ⟨⟨E', n, f0, e, e₀, me, me₀, hD', hD₀'⟩, hXE⟩ := Cv.exists_determinantComparisonData hC hc Φ hdeg E hD hD₀
  simp only at hXE
  subst hXE
  have : FiniteDimensional Ω (B.LSp (2 • E')) := (hC.2.1.1 _).1
  have hn : Module.finrank Ω (B.LSp (2 • E')) = n := by
    rw [Module.finrank_eq_card_basis f0, Fintype.card_fin]
  obtain ⟨f, hf⟩ := Cv.exists_basis_mem_of_span_inter hJ.1 hn
  have hTh := hd D E' n f e e₀ me me₀ hdeg hD hD₀ hEdeg
  let Y : Cv.DeterminantComparisonData Φ D := ⟨E', n, f, e, e₀, me, me₀, hD, hD₀⟩
  have hne : Y.dt₀ ≠ 0 := Cv.determinantComparisonData_base_det_ne_zero hC hc Y
  have hrow : ∀ (A : C.Dv) (x : C.I A (2 • E')), (A = D ∨ A = Φ.D₀) →
      C.IsRationalPointOver L x.1.1 ∧ Φ.t x.1.1 ∈ C.FunctionSubfieldOver L := by
    intro A x hA
    apply hall
    by_cases h0 : (2 • E') x.1.1 = 0
    · have hlt : A x.1.1 < 0 := lt_of_lt_of_le x.2.1 (h0 ▸ x.2.2)
      rcases hA with rfl | rfl
      · exact Or.inr (Or.inl hlt.ne)
      · exact Or.inr (Or.inr hlt.ne)
    · exact Or.inl h0
  have hent : ∀ (A : C.Dv) (ee : Fin n ≃ C.I A (2 • E')), (A = D ∨ A = Φ.D₀) →
      (Φ.mat (fun i => (ee i).1) fun j => (f j : C.F)).det ∈ L := by
    intro A ee hA
    apply Cv.det_mem_intermediateField_of_entries_mem
    intro i j
    obtain ⟨hP, ht⟩ := hrow A (ee i) hA
    exact hJ.2.1 _ _ _ _ hP ht (Φ.ht _) (hf j)
  have hdD : d D = Y.dt / Y.dt₀ := by
    rw [eq_div_iff hne]
    exact hTh.symm
  rw [hdD]
  exact div_mem (hent D e (Or.inl rfl)) (hent Φ.D₀ e₀ (Or.inr rfl))

end PadicSections.G.ThetaVarieties
