import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnFourierInversion.Splitting
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5x_four
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF SymplecticTransfer LocalHarmonicAnalysis.WeilRepresentationPresentation AdelicSymplecticBasics

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QS G)

abbrev μv (m : ℕ) : Measure (Fin m → Q.x.K) := Measure.pi fun _ => Q.D.dx

theorem shear_int {r : ℕ} (β : Fin r → Q.x.K) (f : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ) (hf : Continuous f) :
    ∫ p, f p ∂((μv Q r).prod (μv Q r)) = ((‖(2 : Q.x.K) * Q.dv‖ ^ r : ℝ) : ℂ) *
      ∫ p, f (p.1, fun i => p.1 i + β i + 2 * Q.dv * p.2 i) ∂((μv Q r).prod (μv Q r)) := by
  set t := (2 : Q.x.K) * Q.dv
  have t0 : t ≠ 0 := ArtinGaloisProofs.a5x_xs2.tw_ne Q
  let D : GL (Fin r) Q.x.K := dg fun _ => Units.mk0 t t0
  have hD : ‖D.val.det‖ = ‖t‖ ^ r := by simp [D, diagonalGL_val, det_diagonal]
  have hmap : (μv Q r).map (· ᵥ* D.val) = ENNReal.ofReal (‖t‖ ^ r)⁻¹ • μv Q r := by
    rw [vec_map_vecMul, hD]
  have hv : ∀ u : Fin r → Q.x.K, u ᵥ* D.val = fun i => t * u i := fun u => by
    funext i; simp [D, diagonalGL_val, vecMul_diagonal, mul_comm]
  set cc := ENNReal.ofReal (‖t‖ ^ r)⁻¹
  have hg : ∀ z : Fin r → Q.x.K, (μv Q r).map (fun u => fun i => z i + β i + t * u i) = cc • μv Q r := fun z => by
    have e : (fun u : Fin r → Q.x.K => fun i => z i + β i + t * u i) = (fun v => (z + β) + v) ∘ (· ᵥ* D.val) := by
      funext u i; simp [hv]
    have m1 : Measurable (fun x : Fin r → Q.x.K => x ᵥ* D.val) :=
      (continuous_id.matrix_vecMul continuous_const).measurable
    rw [e, ← Measure.map_map (measurable_const_add (z + β)) m1, hmap, Measure.map_smul (hf := (measurable_const_add (z + β)).aemeasurable),
      map_add_left_eq_self]
  have hmp : MeasurePreserving (fun p : (Fin r → Q.x.K) × (Fin r → Q.x.K) => (p.1, fun i => p.1 i + β i + t * p.2 i))
      ((μv Q r).prod (μv Q r)) ((μv Q r).prod (cc • μv Q r)) :=
    (MeasurePreserving.id _).skew_product (g := fun (z u : Fin r → Q.x.K) => fun i => z i + β i + t * u i)
      (by fun_prop) (ae_of_all _ hg)
  rw [Measure.prod_smul_right] at hmp
  have := integral_map (μ := (μv Q r).prod (μv Q r)) hmp.measurable.aemeasurable (f := f) hf.aestronglyMeasurable
  rw [hmp.map_eq, integral_smul_measure] at this
  rw [← this, ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg (norm_nonneg _) _)), Complex.real_smul]
  have tp : (‖t‖ ^ r : ℝ) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 t0)
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ tp, Complex.ofReal_one, one_mul]

theorem split_int {a b r : ℕ} (h : a + b = r) (f : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ) (hf : Continuous f) :
    ∫ p, f p ∂((μv Q r).prod (μv Q r)) =
      ∫ q, f (q.2.1, spl Q h (q.1, q.2.2)) ∂((μv Q a).prod ((μv Q r).prod (μv Q b))) := by
  have m1 := (measurePreserving_prodAssoc (μv Q a) (μv Q r) (μv Q b)).symm
  have m2 := (Measure.measurePreserving_swap (μ := μv Q a) (ν := μv Q r)).prod (MeasurePreserving.id (μv Q b))
  have m3 := measurePreserving_prodAssoc (μv Q r) (μv Q a) (μv Q b)
  have m4 := (MeasurePreserving.id (μv Q r)).prod (spl_mp Q h)
  have hmp := m4.comp (m3.comp (m2.comp m1))
  have := integral_map (μ := (μv Q a).prod ((μv Q r).prod (μv Q b))) hmp.measurable.aemeasurable (f := f)
    hf.aestronglyMeasurable
  rw [hmp.map_eq] at this
  exact this

end ArtinGaloisProofs.a5x_four
