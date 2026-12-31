import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.WeightedConvergence
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitUnfoldingIwasawa
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS

variable {x : LocalCorrespondence.LF}

def IwasawaIndex (x : LocalCorrespondence.LF) (r : ℕ) := (Fin r → ℤ) × RamanujanSelberg.KO x.v r

instance (r : ℕ) : MeasurableSpace (IwasawaIndex x r) := inferInstanceAs (MeasurableSpace ((Fin r → ℤ) × RamanujanSelberg.KO x.v r))

def IwasawaMatrix (D : LocalCorrespondence.Ms x) {r : ℕ} (i : IwasawaIndex x r) : Matrix (Fin r) (Fin r) x.K :=
  diagonal (fun j => (D.ϖ ^ i.1 j).val) * i.2.1.val

def dl {r : ℕ} (i : IwasawaIndex x r) : ℂ := ∏ j : Fin r, (x.q : ℂ) ^ ((((r : ℕ) : ℤ) - 1 - 2 * j.val) * i.1 j)

def νI (D : LocalCorrespondence.Ms x) (r : ℕ) : Measure (IwasawaIndex x r) := Measure.count.prod (D.dk r)

instance sFiniteIwasawaMeasure (D : LocalCorrespondence.Ms x) (r : ℕ) [SFinite (D.dk r)] : SFinite (νI D r) :=
  inferInstanceAs (SFinite (Measure.count.prod (D.dk r) : Measure ((Fin r → ℤ) × RamanujanSelberg.KO x.v r)))

theorem det_Am_ne (D : LocalCorrespondence.Ms x) {r : ℕ} (i : IwasawaIndex x r) : (IwasawaMatrix D i).det ≠ 0 := by
  unfold IwasawaMatrix
  rw [det_mul, det_diagonal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => Units.ne_zero _) ?_
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit i.2.1) |>.ne_zero

theorem unipotentQuotientIntegral_eq_integral_iwasawa (D : LocalCorrespondence.Ms x) {r : ℕ} [SFinite (D.dk r)] (f : x.G r → ℂ)
    (h : Integrable (fun i => dl i * ev f (IwasawaMatrix D i)) (νI D r)) :
    iwasawaIntegral₂ D f = ∫ i, dl i * ev f (IwasawaMatrix D i) ∂νI D r := by
  have h' : Integrable (fun i : (Fin r → ℤ) × RamanujanSelberg.KO x.v r => dl i * ev f (IwasawaMatrix D i))
      (Measure.count.prod (D.dk r)) := h
  show iwasawaIntegral₂ D f = ∫ i : (Fin r → ℤ) × RamanujanSelberg.KO x.v r, dl i * ev f (IwasawaMatrix D i) ∂(Measure.count.prod (D.dk r))
  rw [integral_prod _ h', integral_countable h'.integral_prod_left]
  unfold iwasawaIntegral₂
  refine tsum_congr fun μ => ?_
  rw [show (Measure.count.real {μ} : ℝ) = 1 by simp [Measure.real], one_smul]
  simp only [dl, IwasawaMatrix]
  rw [integral_const_mul]

end ArtinGaloisProofs.SplitUnfoldingIwasawa
