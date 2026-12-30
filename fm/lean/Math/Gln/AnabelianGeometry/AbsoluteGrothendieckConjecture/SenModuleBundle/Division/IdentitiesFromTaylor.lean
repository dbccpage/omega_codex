import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Division.TaylorTorsionPointDivisibility

namespace AbsoluteGrothendieck.SenModuleBundle.Div

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S}

theorem X_zero_ne_zero : (X 0 : S.PS) ≠ 0 := by
  intro h
  have h1 := congrArg (coeff (Finsupp.single (0 : Fin S.g) 1)) h
  simp at h1

theorem first_quotient_of_taylor_normalForm {Y : leafFunctionData S L} (D : senModuleData S L Y) : firstQuotientOfTaylor D := by
  intro hT hInj hJ hW
  have hMr : ∀ r ∈ admissibleNormRadii Cp p, ∀ i j, ((1 - D.T) * D.T) i j ∈ tateAlgebraEqualRadius Cp S.g r := by
    intro r hr i j
    have h1 := matrix_map_subtype_entry_mem _ ((1 - matrixLiftToSubring _ D.T (D.T_mem r hr)) * matrixLiftToSubring _ D.T (D.T_mem r hr)) i j
    rw [← RingHom.mapMatrix_apply, map_mul, map_sub, map_one] at h1
    simpa only [RingHom.mapMatrix_apply, matrixLiftToSubring_map] using h1
  have hdiv : ∀ i j, ∃ q : S.PS, (∀ r ∈ admissibleNormRadii Cp p, q ∈ tateAlgebraEqualRadius Cp S.g r) ∧
      ((1 - D.T) * D.T) i j = Y.sF * q := by
    intro i j
    refine divisibilityViaTaylor_holds Y hW hInj _ (fun r hr => hMr r hr i j) ⟨D.n1, D.n1_le, fun n hn χ hχ => ?_⟩
    have hn0 : L.n0 ≤ n := D.n1_le.trans hn
    have hr := Y.rho_mem n
    let Tl := matrixLiftToSubring _ D.T (D.T_mem _ hr)
    let φ := taylorRestrictionRingHom Y hT n hn0 χ hχ
    have hM : (1 - D.T) * D.T = ((1 - Tl) * Tl).map (tateAlgebraEqualRadius Cp S.g (Y.rho n)).subtype := by
      rw [← RingHom.mapMatrix_apply, map_mul, map_sub, map_one]
      simp only [RingHom.mapMatrix_apply, Tl, matrixLiftToSubring_map]
    have hphi : taylorExpansionAtChar S χ (Y.jt n (((1 - D.T) * D.T) i j)) = ((1 - Tl.map φ) * Tl.map φ) i j := by
      rw [hM]
      show (((1 - Tl) * Tl).map φ) i j = _
      rw [← RingHom.mapMatrix_apply, map_mul, map_sub, map_one]
      simp only [RingHom.mapMatrix_apply]
    have hTl : Tl.map φ = D.T.map (fun f => taylorExpansionAtChar S χ (Y.jt n f)) := by
      refine Matrix.ext fun a b => ?_
      rfl
    obtain ⟨g, hg, Q, hgJ⟩ := D.J n hn χ hχ
    obtain ⟨Cl, C'l, hI, -⟩ := hJ D.R _ g Q hg hgJ
    unfold senQuadraticRelation at hI
    rw [hphi, hTl, hI]
    exact ⟨Cl i j, by simp [Matrix.smul_apply]⟩
  choose q hq hqe using hdiv
  refine ⟨Matrix.of q, fun r hr i j => hq i j r hr, ?_⟩
  unfold senQuadraticRelation
  refine Matrix.ext fun i j => ?_
  rw [hqe i j]
  simp [Matrix.smul_apply]

theorem secondQuotientOfTaylor_holds {Y : leafFunctionData S L} (D : senModuleData S L Y) : secondQuotientOfTaylor D := by
  intro hT hInj hJ hW C hC hI
  unfold senQuadraticRelation at hI
  have hdsT : ∀ r ∈ admissibleNormRadii Cp p, ∀ i j, D.T.map Y.ds i j ∈ tateAlgebraEqualRadius Cp S.g r :=
    fun r hr i j => ds_mem_tateAlgebraEqualRadius hr (D.T_mem r hr i j)
  have hMr : ∀ r ∈ admissibleNormRadii Cp p, ∀ i j,
      ((1 - D.T) * (D.T.map Y.ds - C)) i j ∈ tateAlgebraEqualRadius Cp S.g r := by
    intro r hr i j
    have h1 := matrix_map_subtype_entry_mem _ ((1 - matrixLiftToSubring _ D.T (D.T_mem r hr)) *
      (matrixLiftToSubring _ _ (hdsT r hr) - matrixLiftToSubring _ C (hC r hr))) i j
    rw [← RingHom.mapMatrix_apply, map_mul, map_sub, map_sub, map_one] at h1
    simpa only [RingHom.mapMatrix_apply, matrixLiftToSubring_map] using h1
  have hdiv : ∀ i j, ∃ q : S.PS, (∀ r ∈ admissibleNormRadii Cp p, q ∈ tateAlgebraEqualRadius Cp S.g r) ∧
      ((1 - D.T) * (D.T.map Y.ds - C)) i j = Y.sF * q := by
    intro i j
    refine divisibilityViaTaylor_holds Y hW hInj _ (fun r hr => hMr r hr i j) ⟨D.n1, D.n1_le, fun n hn χ hχ => ?_⟩
    have hn0 : L.n0 ≤ n := D.n1_le.trans hn
    have hr := Y.rho_mem n
    have hp : ((p : Cp) ^ n) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    let Rn := tateAlgebraEqualRadius Cp S.g (Y.rho n)
    let Tl := matrixLiftToSubring Rn D.T (D.T_mem _ hr)
    let Dl := matrixLiftToSubring Rn _ (hdsT _ hr)
    let Cl := matrixLiftToSubring Rn C (hC _ hr)
    let sl : Rn := ⟨Y.sF, Y.leafCoord_mem _ hr⟩
    let φ := taylorRestrictionRingHom Y hT n hn0 χ hχ
    have hIl : (1 - Tl) * Tl = sl • Cl := by
      have h1 : ((1 - Tl) * Tl).map Rn.subtype = (sl • Cl).map Rn.subtype := by
        rw [← RingHom.mapMatrix_apply, map_mul, map_sub, map_one]
        simp only [RingHom.mapMatrix_apply, Tl, matrixLiftToSubring_map]
        rw [hI]
        refine Matrix.ext fun a b => ?_
        rfl
      exact Matrix.map_injective (f := ⇑Rn.subtype) Subtype.val_injective h1
    have hφI : (1 - Tl.map φ) * Tl.map φ = φ sl • Cl.map φ := by
      have h1 := congrArg φ.mapMatrix hIl
      rw [map_mul, map_sub, map_one] at h1
      simp only [RingHom.mapMatrix_apply] at h1
      rw [h1]
      refine Matrix.ext fun a b => ?_
      simp [Matrix.smul_apply]
    have hφs : φ sl = MvPowerSeries.C (((p : Cp) ^ n)⁻¹) * X 0 := by
      show taylorExpansionAtChar S χ (Y.jt n Y.sF) = _
      rw [Y.levelRestriction_leafCoord n hn0, tay_mono0 Y hT χ hχ]
    have hφD : Dl.map φ = (MvPowerSeries.C ((p : Cp) ^ n) : S.PS) • (Tl.map φ).map (pderiv (R := Cp) 0) := by
      refine Matrix.ext fun a b => ?_
      show taylorExpansionAtChar S χ (Y.jt n (Y.ds (D.T a b))) =
        MvPowerSeries.C ((p : Cp) ^ n) * pderiv (R := Cp) 0 (taylorExpansionAtChar S χ (Y.jt n (D.T a b)))
      rw [Y.levelRestriction_leafDeriv n hn0 _ (D.T_mem _ hr a b), (hT χ hχ).2.2.2]
    obtain ⟨g, hg, Q, hgJ⟩ := D.J n hn χ hχ
    have hTl : Tl.map φ = D.T.map (fun f => taylorExpansionAtChar S χ (Y.jt n f)) := by
      refine Matrix.ext fun a b => ?_
      rfl
    rw [← hTl] at hgJ
    obtain ⟨Cl', C'l, hLocalDoublingIntegral, hIIloc⟩ := hJ D.R _ g Q hg hgJ
    unfold senQuadraticRelation at hLocalDoublingIntegral
    unfold senDerivativeRelation at hIIloc
    have hCl : Cl' = (MvPowerSeries.C (((p : Cp) ^ n)⁻¹) : S.PS) • Cl.map φ := by
      have h1 : (X 0 : S.PS) • Cl' = (X 0 : S.PS) • ((MvPowerSeries.C (((p : Cp) ^ n)⁻¹) : S.PS) • Cl.map φ) := by
        rw [← hLocalDoublingIntegral, hφI, hφs, smul_smul, mul_comm]
      refine Matrix.ext fun a b => ?_
      have h2 := congrFun (congrFun h1 a) b
      simp only [Matrix.smul_apply, smul_eq_mul] at h2
      exact mul_left_cancel₀ X_zero_ne_zero h2
    have hM : (1 - D.T) * (D.T.map Y.ds - C) = ((1 - Tl) * (Dl - Cl)).map Rn.subtype := by
      rw [← RingHom.mapMatrix_apply, map_mul, map_sub, map_sub, map_one]
      simp only [RingHom.mapMatrix_apply, Tl, Dl, Cl, matrixLiftToSubring_map]
    have hφM : taylorExpansionAtChar S χ (Y.jt n (((1 - D.T) * (D.T.map Y.ds - C)) i j)) =
        ((MvPowerSeries.C ((p : Cp) ^ n) : S.PS) • ((X 0 : S.PS) • C'l)) i j := by
      rw [hM]
      show (((1 - Tl) * (Dl - Cl)).map φ) i j = _
      rw [← RingHom.mapMatrix_apply, map_mul, map_sub, map_sub, map_one]
      simp only [RingHom.mapMatrix_apply]
      rw [hφD, ← hIIloc, hCl, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
        smul_sub, smul_smul, ← map_mul, mul_inv_cancel₀ hp, map_one, one_smul]
    rw [hφM]
    exact ⟨MvPowerSeries.C ((p : Cp) ^ n) * C'l i j, by simp only [Matrix.smul_apply, smul_eq_mul]; ring⟩
  choose q hq hqe using hdiv
  refine ⟨Matrix.of q, fun r hr i j => hq i j r hr, ?_⟩
  unfold senDerivativeRelation
  refine Matrix.ext fun i j => ?_
  rw [hqe i j]
  simp [Matrix.smul_apply]

end

end AbsoluteGrothendieck.SenModuleBundle.Div
