import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.FirstRow.FibrewiseDensity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.FirstRowChangeOfVariables₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

section abs
variable {A X U Y Z : Type} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y] [MeasurableSpace Z]
  (a : Measure A) (x : Measure X) (u : Measure U) (y : Measure Y) [SFinite a] [SFinite x] [SFinite u] [SFinite y]

theorem comb [AddGroup A] [MeasurableAdd₂ A] [a.IsAddRightInvariant] {ζ : Measure Z} {B : (A × Y) × (U × X) → Z} (hB : MeasurePreserving B ((a.prod y).prod (u.prod x)) ζ)
    (d : X → ℝ≥0∞) (hd : Measurable d) (T : X → U → U) (hT : Measurable fun p : X × U => T p.1 p.2) (h : ∀ᵐ c ∂x, ∀ g : U → ℝ≥0∞, Measurable g → ∫⁻ w, g w ∂u = d c * ∫⁻ w, g (T c w) ∂u)
    (φ : U → Y → A) (hφ : Measurable fun p : U × Y => φ p.1 p.2) :
    Measurable (fun p : (A × X) × (U × Y) => B ((p.1.1 + φ p.2.1 p.2.2, p.2.2), (T p.1.2 p.2.1, p.1.2))) ∧
    (((a.prod x).prod (u.prod y)).withDensity (fun p => d p.1.2)).map (fun p => B ((p.1.1 + φ p.2.1 p.2.2, p.2.2), (T p.1.2 p.2.1, p.1.2))) = ζ := by
  have hΦ : Measurable (fun p : (A × X) × (U × Y) => B ((p.1.1 + φ p.2.1 p.2.2, p.2.2), (T p.1.2 p.2.1, p.1.2))) := by
    refine hB.measurable.comp (Measurable.prodMk (Measurable.prodMk ?_ ?_) (Measurable.prodMk ?_ ?_))
    · exact (measurable_fst.comp measurable_fst).add (hφ.comp measurable_snd)
    · exact measurable_snd.comp measurable_snd
    · exact hT.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
    · exact measurable_snd.comp measurable_fst
  refine ⟨hΦ, Measure.ext_of_lintegral _ fun g hg => ?_⟩
  have hD : Measurable fun p : (A × X) × (U × Y) => d p.1.2 := hd.comp (measurable_snd.comp measurable_fst)
  have hgΦ : Measurable fun p : (A × X) × (U × Y) => g (B ((p.1.1 + φ p.2.1 p.2.2, p.2.2), (T p.1.2 p.2.1, p.1.2))) := hg.comp hΦ
  rw [lintegral_map hg hΦ, lintegral_withDensity_eq_lintegral_mul _ hD hgΦ]
  have r2 := measurePreserving_prod_regroup a x u y
  have r1 := measurePreserving_prod_reorder a x u y
  have sh := shear a x u y φ hφ
  have g1 : Measurable fun p : X × (U × (Y × A)) => g (B ((p.2.2.2, p.2.2.1), (p.2.1, p.1))) := (hg.comp hB.measurable).comp r2.measurable
  have g2 : Measurable fun p : X × (U × (Y × A)) => d p.1 * g (B ((p.2.2.2, p.2.2.1), (T p.1 p.2.1, p.1))) :=
    (hd.comp measurable_fst).mul (g1.comp (measurable_fst.prodMk ((hT.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))))
  have E1 := (hB.lintegral_comp hg).symm
  have E2 := (r2.lintegral_comp (f := fun q => g (B q)) (hg.comp hB.measurable)).symm
  have E3 := scal x u (y.prod a) d hd T hT h _ g1
  have E4 := (sh.lintegral_comp g2).symm
  have E5 := (r1.lintegral_comp (g2.comp sh.measurable)).symm
  exact (E1.trans (E2.trans (E3.trans (E4.trans E5)))).symm

end abs
end GeneralLinearForms.Proofs₂.FirstRowChangeOfVariables₂
