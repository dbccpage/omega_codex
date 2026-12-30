import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.RadiusChange.Splitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Coefficients.Combination

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

theorem charpolyCongrSmallerRadius_thm : charpolyCongrSmallerRadius := by
  intro C' _ _ g r r' hr' hrr n m _ _ d κ X X' Y hX'D hYD hYe hYU hε he1 he2 Ups hU hU' b A hst
    b' A' hst' k
  classical
  have hYeX : Y.e.map Subtype.val = X.e.map Subtype.val := Matrix.ext fun i j => hYe i j
  have hinj : ∀ M N : Matrix (Fin n) (Fin n) (polyradiusTateAlgebra C' g (fun _ : Fin g => r')),
      M.map Subtype.val = N.map Subtype.val → M = N :=
    fun M N h => Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
  have hmapmul : ∀ M N : Matrix (Fin n) (Fin n) (polyradiusTateAlgebra C' g (fun _ : Fin g => r')),
      (M * N).map Subtype.val = M.map Subtype.val * N.map Subtype.val :=
    fun M N => Matrix.map_mul (f := (polyradiusTateAlgebra C' g (fun _ : Fin g => r')).subtype)
  have hYX' : Y.e * X'.e = X'.e := hinj _ _ (by rw [hmapmul, hYeX]; exact he1)
  have hX'Y : X'.e * Y.e = Y.e := hinj _ _ (by rw [hmapmul, hYeX]; exact he2)
  have hK1 : Y.eK * X'.eK = X'.eK := by
    simp only [gaussPointOperatorData.eK]
    rw [← Matrix.map_mul, hYX']
  have hK2 : X'.eK * Y.eK = Y.eK := by
    simp only [gaussPointOperatorData.eK]
    rw [← Matrix.map_mul, hX'Y]
  have hV : X'.V = Y.V := by
    ext v
    rw [gaussPointOperatorData.mem_V, gaussPointOperatorData.mem_V]
    constructor
    · intro h
      calc Y.eK.mulVec v = Y.eK.mulVec (X'.eK.mulVec v) := by rw [h]
        _ = (Y.eK * X'.eK).mulVec v := Matrix.mulVec_mulVec _ _ _
        _ = v := by rw [hK1, h]
    · intro h
      calc X'.eK.mulVec v = X'.eK.mulVec (Y.eK.mulVec v) := by rw [h]
        _ = (X'.eK * Y.eK).mulVec v := Matrix.mulVec_mulVec _ _ _
        _ = v := by rw [hK2, h]
  have hD : X'.D = Y.D := AddMonoidHom.ext fun f => Subtype.ext (by rw [hX'D, hYD])
  have hδ : X'.δ = Y.δ := by
    have key : ∀ (D1 D2 : polyradiusTateAlgebra C' g (fun _ : Fin g => r') →+ polyradiusTateAlgebra C' g (fun _ : Fin g => r'))
        (h1 : ∀ a c, D1 (a * c) = D1 a * c + a * D1 c) (h2 : ∀ a c, D2 (a * c) = D2 a * c + a * D2 c),
        D1 = D2 → gaussFieldDerivation D1 h1 = gaussFieldDerivation D2 h2 := by
      rintro D1 D2 h1 h2 rfl
      rfl
    exact key _ _ _ _ hD
  have hcolX' : ∀ j, X'.e.mulVec (Y.col j) = Y.col j := by
    intro j
    funext l
    have := congrFun (congrFun hX'Y l) j
    simpa [Matrix.mulVec, dotProduct, gaussPointOperatorData.col, Matrix.mul_apply] using this
  have hUcol : ∀ j, X'.U (Y.col j) = Y.U (Y.col j) := by
    intro j
    funext i
    apply Subtype.ext
    have h1 := congrFun (hU' (Y.col j)) i
    have h2 := congrFun (hU (X.col j)) i
    have h3 : (X'.e.map Subtype.val).mulVec (fun l => (Y.col j l : MvPowerSeries (Fin g) C')) =
        fun l => (Y.col j l : MvPowerSeries (Fin g) C') := by
      funext l
      have := RingHom.map_mulVec (polyradiusTateAlgebra C' g (fun _ : Fin g => r')).subtype X'.e (Y.col j) l
      rw [hcolX' j] at this
      exact this.symm
    have h4 : (X.e.map Subtype.val).mulVec (fun l => (X.col j l : MvPowerSeries (Fin g) C')) =
        fun l => (X.col j l : MvPowerSeries (Fin g) C') := by
      funext l
      have := RingHom.map_mulVec (polyradiusTateAlgebra C' g (fun _ : Fin g => r)).subtype X.e (X.col j) l
      rw [X.col_mem j] at this
      exact this.symm
    have h5 : (fun l => (Y.col j l : MvPowerSeries (Fin g) C')) =
        fun l => (X.col j l : MvPowerSeries (Fin g) C') := funext fun l => hYe l j
    rw [h1, h3, h5, ← h4, ← h2]
    exact (hYU j i).symm
  have hUtcol : ∀ j, X'.GaussFieldExtendedOperator (Y.ι (Y.col j)) = Y.GaussFieldExtendedOperator (Y.ι (Y.col j)) := by
    intro j
    have e1 : Y.ι (Y.col j) = X'.ι (Y.col j) := rfl
    rw [Y.Ut_iota_eq_iota_U (Y.col_mem j), e1, X'.Ut_iota_eq_iota_U (hcolX' j), hUcol j]
    rfl
  have hUt : ∀ v ∈ Y.V, X'.GaussFieldExtendedOperator v = Y.GaussFieldExtendedOperator v := by
    intro v hv
    have hcolV : ∀ j, Y.ι (Y.col j) ∈ X'.V := fun j => hV ▸ Y.ι_mem (Y.col_mem j)
    rw [Y.sum_col_of_mem hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [X'.Ut_smul_leibniz _ (hcolV j), Y.Ut_smul_leibniz _ (Y.ι_mem (Y.col_mem j)), hδ, hUtcol j]
  have hbV : ∀ j, b j ∈ Y.V := fun j => hV ▸ (hst.2.1 ▸ Submodule.subset_span ⟨j, rfl⟩)
  have hstY : Y.IsStable b A :=
    ⟨hst.1, by rw [hst.2.1, hV], fun j => by rw [← hUt (b j) (hbV j)]; exact hst.2.2 j⟩
  rw [hε]
  exact norm_sub_le_of_indep Y hstY hst' k

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
