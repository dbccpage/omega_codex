import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostConstantPolynomial.Basic

set_option autoImplicit false

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

structure discScaleHypotheses (μ0 : ℝ) (r : ℕ) (Γ : Finset CC) (x l : CC) (lam e : ℝ) : Prop where
  hCP : PolynomialExistsApproxUnique CC μ0 r
  hEd : EdgePolynomialExists CC μ0 r
  hExt : ExtensionStatement CC μ0 r
  hSym : SymAuxiliaryStatement CC μ0 r
  e_pos : 0 < e
  e_lt : e < 1
  lam_pos : 0 < lam
  lam_ge : μ0 ≤ lam
  lam_lt : lam < ‖l‖
  le_e : μ0 / ‖l‖ ≤ e
  sep : IsSeparatedPointSet Γ lam
  xΓ : x ∈ Γ

variable {Γ : Finset CC} {x l : CC} {lam e : ℝ}

theorem exists_charPoly_of_discScale (C : discScaleHypotheses μ0 r Γ x l lam e) (y : Point CC μ0 r) : ∃ P, y.IsGrowthSpaceCharPoly x lam l P :=
  (C.hCP y x l lam C.lam_ge C.lam_lt).1

theorem charPoly_coeff_unique_of_discScale (C : discScaleHypotheses μ0 r Γ x l lam e) (y : Point CC μ0 r) {P P' : Polynomial y.Ψ}
    (h : y.IsGrowthSpaceCharPoly x lam l P) (h' : y.IsGrowthSpaceCharPoly x lam l P') :
    P.natDegree = P'.natDegree ∧ ∀ k, ‖P.coeff k - P'.coeff k‖ ≤ e :=
  let u := (C.hCP y x l lam C.lam_ge C.lam_lt).2.2 P P' h h'
  ⟨u.1, fun k => (u.2 k).trans C.le_e⟩

theorem charPoly_monic_natDegree_le_integral (C : discScaleHypotheses μ0 r Γ x l lam e) (y : Point CC μ0 r) {P : Polynomial y.Ψ}
    (h : y.IsGrowthSpaceCharPoly x lam l P) : P.Monic ∧ P.natDegree ≤ r ∧ ∀ k, ‖P.coeff k‖ ≤ 1 :=
  let u := (C.hCP y x l lam C.lam_ge C.lam_lt).2.1 P h
  ⟨u.1, u.2.1, u.2.2.1⟩

theorem con_all (C : discScaleHypotheses μ0 r Γ x l lam e) (y : Point CC μ0 r) {P : Polynomial y.Ψ}
    (hP : y.IsGrowthSpaceCharPoly x lam l P) (j : ℕ) (c : CC) (η : ℝ) (he : e ≤ η)
    (h : ‖P.coeff j - algebraMap CC y.Ψ c‖ ≤ η) :
    ∀ P', y.IsGrowthSpaceCharPoly x lam l P' → ‖P'.coeff j - algebraMap CC y.Ψ c‖ ≤ η := fun P' hP' =>
  con_tri _ _ _ η (((charPoly_coeff_unique_of_discScale C y hP' hP).2 j).trans he) h

theorem con_edge_deg (C : discScaleHypotheses μ0 r Γ x l lam e) {y y' : Point CC μ0 r} (E : Edge y) (t : Tgt E y')
    (hA : y.Acts Γ lam) {P : Polynomial y.Ψ} {P' : Polynomial y'.Ψ} (h : y.IsGrowthSpaceCharPoly x lam l P)
    (h' : y'.IsGrowthSpaceCharPoly x lam l P') : P.natDegree = P'.natDegree := by
  obtain ⟨Q, hQm, -, hQ, hQt⟩ := C.hEd y E Γ x l lam C.lam_pos C.lam_ge C.lam_lt C.sep C.xΓ hA
  rw [(charPoly_coeff_unique_of_discScale C y h hQ).1, (charPoly_coeff_unique_of_discScale C y' h' (hQt y' t)).1, hQm.natDegree_map,
    hQm.natDegree_map]

theorem con_edge_val (C : discScaleHypotheses μ0 r Γ x l lam e) {y y' : Point CC μ0 r} (E : Edge y) (t : Tgt E y')
    (hA : y.Acts Γ lam) (j : ℕ) (c : CC) (η : ℝ) (he : e ≤ η)
    (hb : ∀ P, y.IsGrowthSpaceCharPoly x lam l P → ‖P.coeff j - algebraMap CC y.Ψ c‖ ≤ η) :
    ∀ P, y'.IsGrowthSpaceCharPoly x lam l P → ‖P.coeff j - algebraMap CC y'.Ψ c‖ ≤ η := by
  obtain ⟨Q, hQm, -, hQ, hQt⟩ := C.hEd y E Γ x l lam C.lam_pos C.lam_ge C.lam_lt C.sep C.xΓ hA
  refine con_all C y' (hQt y' t) j c η he ?_
  have h3 := hb _ hQ
  rw [coeff_map, ← E.embeddingAlgebraMap, ← map_sub] at h3
  rw [coeff_map, ← t.phi_algebraMap₂, ← map_sub]
  exact (t.φ_le _).trans h3

end
end AbsoluteGrothendieck.DifferentialModuleFamily
