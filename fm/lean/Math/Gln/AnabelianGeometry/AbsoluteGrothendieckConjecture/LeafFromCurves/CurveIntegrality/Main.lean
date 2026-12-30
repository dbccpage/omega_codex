import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveIntegrality.IntegralCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveIntegrality.RestrictionToLines

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.UltrametricPolydiscs AbsoluteGrothendieck.SenFunctionGaussPoints.U AbsoluteGrothendieck.SenFunctionGaussPoints.U.S1 AbsoluteGrothendieck.SenFunctionGaussPoints.U.Ty AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries

noncomputable section

theorem cl_line_int {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
    {τ : Type} {y : τ → K} (hy : ∀ t, ‖y t‖ ≤ 1) (t : τ) :
    cl_line y t ∈ integralSeriesSubring (K := K) Unit := by
  refine (hasIntegralCoeffs_iff_mem_integralSeriesSubring _).mp fun m => ?_
  rw [cl_line, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs
  · simpa using hy t
  · simp

theorem subst_combinationCoordinate {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
    {h g : ℕ} (b : Fin g → Fin h → K) {σ τ : Type} {a : σ → MvPowerSeries τ K}
    (ha : MvPowerSeries.HasSubst a) (w : Fin g → MvPowerSeries σ K) (l : Fin h) :
    MvPowerSeries.subst a (combinationCoordinate b w l) = combinationCoordinate b (fun j => MvPowerSeries.subst a (w j)) l := by
  rw [combinationCoordinate, combinationCoordinate, ← MvPowerSeries.coe_substAlgHom ha, map_sum]
  simp only [map_smul]

theorem curveOfCoeffVectors_holds (p : ℕ) [Fact p.Prime] : CurveOfCoeffVectors p := by
  intro hcut K _ _ _ _ _ zp h g b hzp hb
  have hp : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast zp, hzp, Padic.norm_p]
  obtain ⟨c, hli, hsp, hos, hc, hB⟩ := hcut K h g b hp hb
  have hmem : ∀ i n, c i n ∈ Submodule.span K (Set.range b) := by
    intro i n
    obtain ⟨o, -, ho⟩ := hos i n
    rw [← hsp, ho]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  choose β hβ using fun i n => (Submodule.mem_span_range_iff_exists_fun K).mp (hmem i n)
  have hinj : ∀ w w' : Fin g → K, ∑ j, w j • b j = ∑ j, w' j • b j → w = w' := by
    intro w w' e
    funext j
    refine sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hb (fun j => w j - w' j) ?_ j)
    simp only [sub_smul, Finset.sum_sub_distrib, e, sub_self]
  have hco1 : ∀ i j : Fin g, MvPowerSeries.coeff (Finsupp.single j 1) (cl_l p β i) = β j 0 i := by
    intro i j
    rw [cl_l, cl_coeff_L_single _ _ one_ne_zero, coeff_one_logSeries]
  refine ⟨cl_l p β, ⟨fun j => cl_const_l p β j, ?_⟩, ?_, ?_,
    fun a => cl_four p zp hzp b c β hβ hc a, ?_⟩
  · have e : (Matrix.of fun i j : Fin g => MvPowerSeries.coeff (Finsupp.single j 1) (cl_l p β i)) =
        (Matrix.of fun j i : Fin g => β j 0 i).transpose := by
      ext i j
      simp [hco1]
    rw [e, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_rows_iff_isUnit]
    show LinearIndependent K fun j i : Fin g => β j 0 i
    rw [Fintype.linearIndependent_iff]
    intro a ha
    refine Fintype.linearIndependent_iff.mp hli a ?_
    have h0 : ∀ i, ∑ j, a j * β j 0 i = 0 := fun i => by
      have := congrFun ha i
      simpa [Finset.sum_apply] using this
    calc ∑ j, a j • c j 0 = ∑ j, a j • ∑ i, β j 0 i • b i := by simp only [hβ]
      _ = ∑ i, (∑ j, a j * β j 0 i) • b i := by
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
      _ = 0 := by simp [h0]
  · intro j I hI
    rw [cl_l, cl_coeff_L]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h1
    · rw [coeff_logSeries, if_neg]
      intro hm
      exact hI i _ (h1.trans (congrArg (Finsupp.single i) hm))
    · rfl
  · intro i n
    obtain ⟨o, ho, hoeq⟩ := hos i n
    refine ⟨o, ho, fun j => ?_⟩
    have hpn : ((p : K) ^ n) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hb' : β i n = ∑ k, o k • β k 0 := by
      refine hinj _ _ ?_
      rw [hβ, hoeq]
      simp only [← hβ, Finset.smul_sum, smul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_smul]
      rw [Finset.sum_comm]
    simp only [hco1]
    rw [cl_l, cl_coeff_L_single _ _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), coeff_prime_pow_logSeries,
      mul_div_cancel₀ _ hpn, hb']
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · intro τ _ z hz hI k
    classical
    have hcur : ∀ l, HasIntegralCoeffs₃ (formalExp (combinationCoordinate b (fun j => MvPowerSeries.subst z (cl_l p β j)) l)) := by
      intro l
      have := hI (Pi.single l 1)
      rw [cl_subst_ex p zp b (fun j => cl_const_subst_l p hz β j), cl_alpha_single, PadicInt.coe_one,
        map_one, one_smul] at this
      exact this
    have hint : ∀ z' : Fin g → PowerSeries K, (∀ k, PowerSeries.constantCoeff (z' k) = 0) →
        (∀ k, HasIntegralCoeffs₄ (z' k)) →
        ∀ l, HasIntegralCoeffs₄ (ex1 (-combinationCoordinate b (fun j => MvPowerSeries.subst z' (cl_l p β j)) l)) := by
      intro z' hz' hz'i l
      have := combinationCoordinate_int p zp hzp b c β hβ hc (τ := Unit) hz' (fun k => (hasIntegralCoeffs_iff_mem_integralSeriesSubring _).mp (hz'i k))
        (-1) l
      rw [PadicInt.coe_neg, PadicInt.coe_one, map_neg, map_one, neg_one_smul] at this
      exact (hasIntegralCoeffs_iff_mem_integralSeriesSubring _).mpr this
    refine cl_int_of_lines (z k) fun y hy => ?_
    have hs : MvPowerSeries.HasSubst (cl_line y) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero (cl_line_const y)
    have hzy : ∀ k, PowerSeries.constantCoeff (MvPowerSeries.subst (cl_line y) (z k)) = 0 :=
      fun k => MvPowerSeries.constantCoeff_subst_eq_zero hs (cl_line_const y) (hz k)
    refine cl_one p b β (fun k => c k 0) hli (fun k => (hβ k 0).symm)
      (fun j => by rw [hsp]; exact Submodule.subset_span ⟨j, rfl⟩) hB hint hzy (fun l => ?_) k
    have e : combinationCoordinate b (fun j => MvPowerSeries.subst (fun k => MvPowerSeries.subst (cl_line y) (z k))
        (cl_l p β j)) l =
        MvPowerSeries.subst (cl_line y) (combinationCoordinate b (fun j => MvPowerSeries.subst z (cl_l p β j)) l) := by
      rw [subst_combinationCoordinate b hs]
      congr 1
      funext j
      rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero hz) hs]
    rw [e]
    show HasIntegralCoeffs₄ (formalExp _)
    rw [← subst_formalExp hs (constantCoeff_combinationCoordinate b (fun j => cl_const_subst_l p hz β j) l)]
    exact (hasIntegralCoeffs_iff_mem_integralSeriesSubring _).mpr (subst_int hs (fun t => cl_line_int hy t) (hcur l))

end

end AbsoluteGrothendieck.TiltCurvesLeaf
