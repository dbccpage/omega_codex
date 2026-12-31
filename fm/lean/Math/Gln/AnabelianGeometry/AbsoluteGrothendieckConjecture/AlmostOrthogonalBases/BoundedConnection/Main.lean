import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.SecondComponent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.BoundedConnection.IdempotentAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection

namespace AbsoluteGrothendieck.UniformSenBounds.Core.ConnectionBoundedness

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.SenModuleBundle.IdempotentImage AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

theorem connection_bounded_on_leaf_bundle : connectionUniformlyBounded := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hW L Y D Cm Cm' N eqv hRe C0 hC0
  obtain ⟨K, nb, hK⟩ := normLeFirstCoordinates_holds p Cp G S hW L Y D Cm Cm' N eqv hRe
  have he := hRe.2.2.1
  have hnaeq := hRe.2.2.2.1
  set β := AbsoluteGrothendieck.SenModuleBundle.Bd.connectionBoundBeta D with hβ
  set M := max (max C0 β) 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hC0M : C0 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hβM : β ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨max K 0 * M, max nb D.n1, ?_⟩
  intro n hn naA hna v hv
  have hnb : nb ≤ n := le_of_max_le_left hn
  have hn1 : D.n1 ≤ n := le_of_max_le_right hn
  have hn0 : L.n0 ≤ n := D.n1_le.trans hn1
  have hr := Y.rho_mem n
  have hEm : ∀ i j, N.B.e (Y.rho n) i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := N.B.e_mem _ hr
  have hEE : N.B.e (Y.rho n) * N.B.e (Y.rho n) = N.B.e (Y.rho n) := N.B.e_idem _ hr
  have hcol : ∀ k, (fun a => N.B.e (Y.rho n) a k) ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n) := by
    intro k
    refine ⟨fun a => hEm a k, ?_⟩
    funext a
    have h := congrFun (congrFun hEE a) k
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  have hc : ∀ k, (fun a => Y.jt n (N.B.e (Y.rho n) a k)) ∈ subbundleTowerSections N n (N.B.e (Y.rho n)) := by
    intro k
    refine ⟨fun a => Y.levelRestriction_mem₂ n hn0 _ (hEm a k), ?_⟩
    rw [map_jt_mulVec n hn0 _ _ hEm (fun a => hEm a k), (hcol k).2]
  have hvj : ∀ j, v j = ∑ k, v k * Y.jt n (N.B.e (Y.rho n) j k) := by
    intro j
    conv_lhs => rw [← hv.2]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hvdec : v = ∑ k, v k • (fun a => Y.jt n (N.B.e (Y.rho n) a k)) := by
    funext j
    rw [hvj j]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hnav : naA v = ∑ k, (Y.dA n (v k) • (fun a => Y.jt n (N.B.e (Y.rho n) a k)) +
      v k • (fun a => Y.jt n (N.B.na (fun b => N.B.e (Y.rho n) b k) a))) := by
    conv_lhs => rw [hvdec]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hna.2.1 (v k) (hv.1 k) _ (hc k), hna.2.2 _ (hcol k)]
  have hsub : N.B.e (Y.rho n) = (senBlockIdempotent Y.sF D.T Cm).submatrix eqv eqv := he _ hr
  have hI : senQuadraticRelation Y.sF D.T Cm := by
    apply hypI_of_idem
    have h := hEE
    rw [hsub, Matrix.submatrix_mul_equiv] at h
    have h2 := congrArg (fun M => Matrix.submatrix M eqv.symm eqv.symm) h
    simpa [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h2
  have hs : Y.sF ≠ 0 := by
    intro h
    have h1 := Y.leafDeriv_leafCoord
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have : IsDomain (MvPowerSeries (Fin S.g) Cp) := NoZeroDivisors.to_isDomain _
  have hsecTop : ∀ w ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n), ∀ i : Fin D.R,
      N.B.na w (eqv.symm (Fin.castAdd D.R i)) =
        Y.ds (w (eqv.symm (Fin.castAdd D.R i))) - w (eqv.symm (Fin.natAdd D.R i)) := by
    intro w hw i
    have hfix : (senBlockIdempotent Y.sF D.T Cm).mulVec (w ∘ eqv.symm) = w ∘ eqv.symm := by
      have h := hw.2
      rw [hsub, Matrix.submatrix_mulVec_equiv] at h
      funext j
      have h2 := congrFun h (eqv.symm j)
      simpa using h2
    have ht := top_connection_of_fixed (C' := Cm') Y.ds hs Y.leafDeriv_leafCoord hI hfix
    have ht2 := congrFun ht i
    rw [hnaeq _ hr w hw]
    simpa [firstHalfCoords, lastHalfCoords] using ht2
  have hjt : ∀ k (i : Fin D.R),
      Y.jt n (N.B.na (fun b => N.B.e (Y.rho n) b k) (eqv.symm (Fin.castAdd D.R i))) =
        Y.dA n (Y.jt n (N.B.e (Y.rho n) (eqv.symm (Fin.castAdd D.R i)) k)) -
          Y.jt n (N.B.e (Y.rho n) (eqv.symm (Fin.natAdd D.R i)) k) := by
    intro k i
    have ha := (N.B.connectionMem _ hr _ (hcol k)).1 (eqv.symm (Fin.castAdd D.R i))
    have hb := hEm (eqv.symm (Fin.natAdd D.R i)) k
    have h1 := Y.jt_add n hn0 _ ha _ hb
    have h2 : N.B.na (fun b => N.B.e (Y.rho n) b k) (eqv.symm (Fin.castAdd D.R i)) +
        N.B.e (Y.rho n) (eqv.symm (Fin.natAdd D.R i)) k =
          Y.ds (N.B.e (Y.rho n) (eqv.symm (Fin.castAdd D.R i)) k) := by
      rw [hsecTop _ (hcol k) i]
      ring
    rw [h2, Y.levelRestriction_leafDeriv n hn0 _ (hEm _ k)] at h1
    exact eq_sub_of_add_eq h1.symm
  have hfst : ∀ i : Fin D.R, naA v (eqv.symm (Fin.castAdd D.R i)) =
      Y.dA n (v (eqv.symm (Fin.castAdd D.R i))) - v (eqv.symm (Fin.natAdd D.R i)) := by
    intro i
    rw [hnav, hvj (eqv.symm (Fin.castAdd D.R i)), hvj (eqv.symm (Fin.natAdd D.R i)), map_sum]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hjt, dA_mul_leibniz]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  set F := vectorSpectralNorm S (firstCoordinates (S := S) eqv v) with hF
  have hF0 : 0 ≤ F := Real.iSup_nonneg fun _ => snorm_nonneg S _
  have hleF : ∀ i : Fin D.R, S.snorm (v (eqv.symm (Fin.castAdd D.R i))) ≤ F := fun i =>
    le_ciSup (f := fun i => S.snorm (v (eqv.symm (Fin.castAdd D.R i)))) (Finite.bddAbove_range _) i
  have hFv : F ≤ vectorSpectralNorm S v :=
    Real.iSup_le (fun i => le_ciSup (f := fun j => S.snorm (v j)) (Finite.bddAbove_range _) _)
      (Real.iSup_nonneg fun _ => snorm_nonneg S _)
  have hfstle : vectorSpectralNorm S (firstCoordinates (S := S) eqv (naA v)) ≤ M * F := by
    refine Real.iSup_le (fun i => ?_) (mul_nonneg hM0 hF0)
    show S.snorm (naA v (eqv.symm (Fin.castAdd D.R i))) ≤ M * F
    rw [hfst i]
    have hx := hv.1 (eqv.symm (Fin.castAdd D.R i))
    have hy := hv.1 (eqv.symm (Fin.natAdd D.R i))
    refine (AbsoluteGrothendieck.SenModuleBundle.Bd.snorm_sub S (dA_mem_A n n hx) hy).trans (max_le ?_ ?_)
    · refine (hC0 n hn0 _ hx).trans ?_
      calc C0 * S.snorm (v (eqv.symm (Fin.castAdd D.R i)))
          ≤ M * S.snorm (v (eqv.symm (Fin.castAdd D.R i))) :=
            mul_le_mul_of_nonneg_right hC0M (snorm_nonneg S _)
        _ ≤ M * F := mul_le_mul_of_nonneg_left (hleF i) hM0
    · refine (snorm_natAdd_le_mul_firstCoordinates S hW D hRe hn1 hv i).trans ?_
      exact mul_le_mul_of_nonneg_right hβM hF0
  have hnaN := hna.1 v hv
  have hA0 : 0 ≤ vectorSpectralNorm S (firstCoordinates (S := S) eqv (naA v)) :=
    Real.iSup_nonneg fun _ => snorm_nonneg S _
  calc vectorSpectralNorm S (naA v) ≤ K * vectorSpectralNorm S (firstCoordinates (S := S) eqv (naA v)) := hK n hnb _ hnaN
    _ ≤ max K 0 * vectorSpectralNorm S (firstCoordinates (S := S) eqv (naA v)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hA0
    _ ≤ max K 0 * (M * F) := mul_le_mul_of_nonneg_left hfstle (le_max_right _ _)
    _ ≤ max K 0 * (M * vectorSpectralNorm S v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFv hM0) (le_max_right _ _)
    _ = max K 0 * M * vectorSpectralNorm S v := by ring

end AbsoluteGrothendieck.UniformSenBounds.Core.ConnectionBoundedness
