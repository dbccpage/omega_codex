import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FirstRowBlockMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.FirstRowChangeOfVariables₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

section abs
variable {A X U Y : Type} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y]
  (a : Measure A) (x : Measure X) (u : Measure U) (y : Measure Y) [SFinite a] [SFinite x] [SFinite u] [SFinite y]

theorem measurePreserving_prod_reorder : MeasurePreserving (fun p : (A × X) × (U × Y) => (p.1.2, (p.2.1, (p.2.2, p.1.1)))) ((a.prod x).prod (u.prod y)) (x.prod (u.prod (y.prod a))) := by
  have s1 : MeasurePreserving (Prod.map Prod.swap id) ((a.prod x).prod (u.prod y)) ((x.prod a).prod (u.prod y)) := Measure.measurePreserving_swap.prod (MeasurePreserving.id _)
  have s2 := measurePreserving_prodAssoc x a (u.prod y)
  have s3 : MeasurePreserving (Prod.map id Prod.swap) (x.prod (a.prod (u.prod y))) (x.prod ((u.prod y).prod a)) := (MeasurePreserving.id x).prod Measure.measurePreserving_swap
  have s4 : MeasurePreserving (Prod.map id MeasurableEquiv.prodAssoc) (x.prod ((u.prod y).prod a)) (x.prod (u.prod (y.prod a))) := (MeasurePreserving.id x).prod (measurePreserving_prodAssoc u y a)
  exact s4.comp (s3.comp (s2.comp s1))

theorem measurePreserving_prod_regroup : MeasurePreserving (fun p : X × (U × (Y × A)) => ((p.2.2.2, p.2.2.1), (p.2.1, p.1))) (x.prod (u.prod (y.prod a))) ((a.prod y).prod (u.prod x)) := by
  have s1 : MeasurePreserving (Prod.map id (Prod.map id Prod.swap)) (x.prod (u.prod (y.prod a))) (x.prod (u.prod (a.prod y))) :=
    (MeasurePreserving.id x).prod ((MeasurePreserving.id u).prod Measure.measurePreserving_swap)
  have s2 : MeasurePreserving (Prod.map id Prod.swap) (x.prod (u.prod (a.prod y))) (x.prod ((a.prod y).prod u)) := (MeasurePreserving.id x).prod Measure.measurePreserving_swap
  have s3 : MeasurePreserving Prod.swap (x.prod ((a.prod y).prod u)) (((a.prod y).prod u).prod x) := Measure.measurePreserving_swap
  have s4 := measurePreserving_prodAssoc (a.prod y) u x
  exact s4.comp (s3.comp (s2.comp s1))

theorem shear [AddGroup A] [MeasurableAdd₂ A] [a.IsAddRightInvariant] (φ : U → Y → A) (hφ : Measurable fun p : U × Y => φ p.1 p.2) :
    MeasurePreserving (fun p : X × (U × (Y × A)) => (p.1, (p.2.1, (p.2.2.1, p.2.2.2 + φ p.2.1 p.2.2.1)))) (x.prod (u.prod (y.prod a))) (x.prod (u.prod (y.prod a))) := by
  have i1 : ∀ c : U, MeasurePreserving (fun p : Y × A => (p.1, p.2 + φ c p.1)) (y.prod a) (y.prod a) := fun c =>
    (MeasurePreserving.id y).skew_product (g := fun r t => t + φ c r) (by
      have : Measurable fun r : Y => φ c r := hφ.comp (measurable_const.prodMk measurable_id)
      exact measurable_snd.add (this.comp measurable_fst)) (Filter.Eventually.of_forall fun r => (measurePreserving_add_right a _).map_eq)
  have i2 : MeasurePreserving (fun p : U × (Y × A) => (p.1, (p.2.1, p.2.2 + φ p.1 p.2.1))) (u.prod (y.prod a)) (u.prod (y.prod a)) :=
    (MeasurePreserving.id u).skew_product (g := fun c (p : Y × A) => (p.1, p.2 + φ c p.1)) (by
      refine (measurable_fst.comp measurable_snd).prodMk ((measurable_snd.comp measurable_snd).add ?_)
      exact hφ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) (Filter.Eventually.of_forall fun c => (i1 c).map_eq)
  exact (MeasurePreserving.id x).prod i2

theorem scal (d : X → ℝ≥0∞) (hd : Measurable d) (T : X → U → U) (hT : Measurable fun p : X × U => T p.1 p.2) (h : ∀ᵐ c ∂x, ∀ g : U → ℝ≥0∞, Measurable g → ∫⁻ w, g w ∂u = d c * ∫⁻ w, g (T c w) ∂u)
    (G : X × (U × Y) → ℝ≥0∞) (hG : Measurable G) : ∫⁻ p, G p ∂(x.prod (u.prod y)) = ∫⁻ p, d p.1 * G (p.1, (T p.1 p.2.1, p.2.2)) ∂(x.prod (u.prod y)) := by
  have m1 : Measurable fun p : X × (U × Y) => G (p.1, (T p.1 p.2.1, p.2.2)) :=
    hG.comp (measurable_fst.prodMk ((hT.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)))
  have m0 : Measurable fun p : X × (U × Y) => d p.1 * G (p.1, (T p.1 p.2.1, p.2.2)) := (hd.comp measurable_fst).mul m1
  rw [lintegral_prod _ hG.aemeasurable, lintegral_prod _ m0.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with c hc
  have m2 : Measurable fun q : U × Y => G (c, q) := hG.comp (measurable_const.prodMk measurable_id)
  have m3 : Measurable fun q : U × Y => G (c, (T c q.1, q.2)) := m1.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ m2.aemeasurable, lintegral_const_mul _ m3, lintegral_prod _ m3.aemeasurable]
  exact hc (fun w => ∫⁻ z, G (c, (w, z)) ∂y) m2.lintegral_prod_right'

end abs
end GeneralLinearForms.Proofs₂.FirstRowChangeOfVariables₂
