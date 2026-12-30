import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlgebraLatticeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PolynomialLatticeBasis.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PolynomialLatticeBasis.GaussNormRational
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LatticeLemma.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LatticeLemma.TatePolynomials
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LatticeLemma.TateUnits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LatticeLemma.IntegralMatrices

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Lat

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Polynomial Matrix

noncomputable section

section Extend

variable {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁]
  {F' : Type} [NormedField F'] (ι : tateAlgebraEqualRadius F₁ 1 1 →+* F')
  (hι : ∀ f : tateAlgebraEqualRadius F₁ 1 1,
      ‖ι f‖ = polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁))

include hι in
theorem norm_comp_polyToTate (p : F₁[X]) : ‖ι.comp polyToTate p‖ = (AbsoluteGrothendieck.abGaussP p : ℝ) := by
  rw [RingHom.comp_apply, hι, polyToTate_coe, gauss_ps]

include hι in
theorem nonZeroDivisors_le_comap_comp_polyToTate :
    nonZeroDivisors F₁[X] ≤ (nonZeroDivisors F').comap (ι.comp polyToTate) := by
  intro p hp
  rw [Submonoid.mem_comap]
  apply mem_nonZeroDivisors_of_ne_zero
  intro h0
  have := norm_comp_polyToTate ι hι p
  rw [h0, norm_zero, eq_comm, NNReal.coe_eq_zero, AbsoluteGrothendieck.gaussP_eq_zero_iff] at this
  exact nonZeroDivisors.ne_zero hp this

def ratFuncExtension : RatFunc F₁ →+* F' :=
  RatFunc.liftRingHom (ι.comp polyToTate) (nonZeroDivisors_le_comap_comp_polyToTate ι hι)

theorem ratFuncExtension_algebraMap (p : F₁[X]) :
    ratFuncExtension ι hι (algebraMap F₁[X] (RatFunc F₁) p) = ι (polyToTate p) :=
  RatFunc.liftRingHom_algebraMap _ _ p

theorem norm_ratFuncExtension (f : RatFunc F₁) : ‖ratFuncExtension ι hι f‖ = (AbsoluteGrothendieck.abGaussR f : ℝ) := by
  rw [ratFuncExtension, RatFunc.liftRingHom_apply, norm_div, norm_comp_polyToTate ι hι,
    norm_comp_polyToTate ι hι, AbsoluteGrothendieck.abGaussR, NNReal.coe_div]

end Extend

theorem tateLatticeLemma_thm : tateLatticeLemma := by
  intro F₁ _ _ _ F' _ _ _ ι hι hdense m g hg
  set ψ := ratFuncExtension ι hι with hψ
  have hd : ∀ (y : F') (ε : ℝ), 0 < ε → ∃ f : RatFunc F₁, ‖ψ f - y‖ < ε := by
    intro y ε hε
    obtain ⟨a, b, ⟨pa, ha⟩, ⟨pb, hb⟩, hb0, hlt⟩ := hdense y ε hε
    set qa := MvPolynomial.aeval (fun _ => (Polynomial.X : F₁[X])) pa
    set qb := MvPolynomial.aeval (fun _ => (Polynomial.X : F₁[X])) pb
    have hqa : polyToTate qa = a := Subtype.ext (by rw [polyToTate_coe, polyToOneVarSeries_aeval_X_eq_coe, ha])
    have hqb : polyToTate qb = b := Subtype.ext (by rw [polyToTate_coe, polyToOneVarSeries_aeval_X_eq_coe, hb])
    refine ⟨algebraMap F₁[X] (RatFunc F₁) qa / algebraMap F₁[X] (RatFunc F₁) qb, ?_⟩
    rw [map_div₀, hψ, ratFuncExtension_algebraMap, ratFuncExtension_algebraMap, hqa, hqb, norm_sub_rev]
    exact hlt
  have hB := inverseEntryBound_pos g
  have hex : ∀ i j, ∃ f : RatFunc F₁, ‖ψ f - g i j‖ < 1 / inverseEntryBound g :=
    fun i j => hd (g i j) _ (by positivity)
  choose g₀ hg₀ using hex
  set g1 : Matrix (Fin m) (Fin m) F' := (Matrix.of g₀).map ψ with hg1
  obtain ⟨hE, hM⟩ := norm_inv_mul_sub_one_entry_lt_one_of_close g g1 hg (fun i j => hg₀ i j)
  set M := g⁻¹ * g1 with hMdef
  have hMdet : ‖M.det‖ = 1 := norm_det_eq_one_of_norm_sub_one_lt_one₂ M hM hE
  have hgM : g * M = g1 := by
    rw [hMdef, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.2 hg),
      Matrix.one_mul]
  have hg1det : g1.det ≠ 0 := by
    rw [← hgM, Matrix.det_mul]
    refine mul_ne_zero hg ?_
    intro h; rw [h, norm_zero] at hMdet; exact zero_ne_one hMdet
  have hψdet : ψ (Matrix.of g₀).det = g1.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hdet0 : (Matrix.of g₀).det ≠ 0 := by
    intro h; rw [h, map_zero] at hψdet; exact hg1det hψdet.symm
  obtain ⟨e, h1, h2, c, hc, h, hh, hedet⟩ := AbsoluteGrothendieck.polynomialLatticeBasis_holds F₁ m (Matrix.of g₀) hdet0
  set N := (Matrix.of g₀)⁻¹ * e.map (algebraMap F₁[X] (RatFunc F₁)) with hN
  have hinv : ((Matrix.of g₀)⁻¹).map ψ = g1⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [hg1, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet0),
      Matrix.map_one _ (map_zero ψ) (map_one ψ)]
  have hek : (e.map (algebraMap F₁[X] (RatFunc F₁))).map ψ = e.map (ι.comp polyToTate) := by
    rw [Matrix.map_map]
    congr 1
    funext p
    exact ratFuncExtension_algebraMap ι hι p
  have hNψ : N.map ψ = g1⁻¹ * e.map (ι.comp polyToTate) := by
    rw [hN, Matrix.map_mul, hinv, hek]
  have hNle : ∀ i j, ‖(N.map ψ) i j‖ ≤ 1 := by
    intro i j
    rw [Matrix.map_apply, norm_ratFuncExtension ι hι]
    exact_mod_cast h1 i j
  have hNdet : ‖(N.map ψ).det‖ = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, norm_ratFuncExtension ι hι, h2, NNReal.coe_one]
  refine ⟨e.map polyToTate, ?_, ?_⟩
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hedet, map_mul]
    refine IsUnit.mul (isUnit_polyToTate_C c hc) (isUnit_near_one _ ?_)
    rw [add_sub_cancel_left]
    exact_mod_cast hh
  · have hprod : g⁻¹ * (e.map polyToTate).map ι = M * N.map ψ := by
      rw [hNψ, Matrix.map_map, hMdef, Matrix.mul_assoc, ← Matrix.mul_assoc g1,
        Matrix.mul_nonsing_inv g1 (isUnit_iff_ne_zero.2 hg1det), Matrix.one_mul]
      rfl
    rw [hprod]
    refine ⟨norm_matrix_mul_entry_le_one M _ hM hNle, ?_⟩
    rw [Matrix.det_mul, norm_mul, hMdet, hNdet, one_mul]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Lat
