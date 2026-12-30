import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfolding.Scaling
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitUnfoldingIwasawa
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS
attribute [local instance 2000] LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

abbrev VectorPair₂ (Q : QS G) (r : ℕ) := (Fin r → Q.x.K) × (Fin r → Q.x.K)
def dz (Q : QS G) (r : ℕ) : Measure (VectorPair₂ Q r) := (Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)
instance sFiniteUnfoldingMeasure (Q : QS G) (r : ℕ) : SFinite (dz Q r) := by
  have := Q.D.haar
  unfold dz
  infer_instance

def ψz (Q : QS G) (r' : ℕ) (z : VectorPair₂ Q (r' + 1)) : ℂ := (Q.D.ψ (z.2 (Fin.last r') - z.1 (Fin.last r')) : ℂ)
def trZ (Q : QS G) (n r' : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (z : VectorPair₂ Q (r' + 1)) :
    Matrix (Fin n) (Fin n) Q.x.K → ℂ :=
  Q.twoSidedTranslate (Q.nUp n (r' + 1) (r' + 1) z.1) (Q.nUp n (r' + 1) (r' + 1) z.2) Φ
def TranslatedOrbitalIntegral (Q : QS G) (n r' : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (z : VectorPair₂ Q (r' + 1))
    (a₁ a₂ : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K) : ℂ :=
  ∫ p, Q.SplitOrbitalIntegrand n (r' + 1) (trZ Q n r' Φ z) a₁ a₂ p ∂Q.SplitOrbitalMeasure n (r' + 1)
def ee {K : Type} [NormedField K] {r : ℕ} (a₁ a₂ : Matrix (Fin r) (Fin r) K) : ℝ := ‖a₁.det‖ * ‖a₂.det‖
def ρc (n r : ℕ) : ℂ := ((n : ℂ) - r - 1) / 2

def UnfoldedIwasawaIntegrand (Q : QS G) (n r' : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G (r' + 1) → ℂ) (s : ℂ)
    (w : VectorPair₂ Q (r' + 1) × (IwasawaIndex Q.x (r' + 1) × IwasawaIndex Q.x (r' + 1))) : ℂ :=
  ψz Q r' w.1 * (dl w.2.1 * (dl w.2.2 * (TranslatedOrbitalIntegral Q n r' Φ w.1 (IwasawaMatrix Q.D w.2.1) (IwasawaMatrix Q.D w.2.2) * ev W₁ (IwasawaMatrix Q.D w.2.1) *
    ev W₂ (IwasawaMatrix Q.D w.2.2) * ((ee (IwasawaMatrix Q.D w.2.1) (IwasawaMatrix Q.D w.2.2) : ℝ) : ℂ) ^ (s - ρc n (r' + 1)))))

def μR (Q : QS G) (r : ℕ) : Measure (VectorPair₂ Q r × (IwasawaIndex Q.x r × IwasawaIndex Q.x r)) := (dz Q r).prod ((νI Q.D r).prod (νI Q.D r))

abbrev BB (Q : QS G) (r : ℕ) := QL.Tri r → Q.x.K
def β (Q : QS G) (r : ℕ) : Measure (BB Q r) := Measure.pi fun _ => Q.D.dx
abbrev Ω (Q : QS G) (r : ℕ) := (IwasawaIndex Q.x r × BB Q r) × (IwasawaIndex Q.x r × BB Q r)
def μΩ (Q : QS G) (r : ℕ) : Measure (Ω Q r) := ((νI Q.D r).prod (β Q r)).prod ((νI Q.D r).prod (β Q r))

def SplitUnfoldingIntegrand₂ (Q : QS G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ) (P : ℝ → Prop)
    (w : Ω Q r) : ℂ :=
  dl w.1.1 * (dl w.2.1 * ev (fun c₁ : Q.x.G r => ev (fun c₂ : Q.x.G r =>
    if P (‖c₁.val.det‖ * ‖c₂.val.det‖) then
      Q.SplitSliceIntegral n r Φ c₁ c₂ * W₁ c₁ * W₂ c₂ * ((‖c₁.val.det‖ * ‖c₂.val.det‖ : ℝ) : ℂ) ^ s else 0)
    (Q.uT w.2.2 * IwasawaMatrix Q.D w.2.1)) (Q.uT w.1.2 * IwasawaMatrix Q.D w.1.1))


def UnfoldingAbsoluteIntegral (Q : QS G) (m r' : ℕ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (W₁ W₂ : Q.x.G (r' + 1) → ℂ) (s : ℂ) :
    ENNReal :=
  ∫⁻ z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K), ∑' μ₁ : Fin (r' + 1) → ℤ, ∑' μ₂ : Fin (r' + 1) → ℤ,
        ∫⁻ k₁ : RamanujanSelberg.KO Q.x.v (r' + 1), ∫⁻ k₂ : RamanujanSelberg.KO Q.x.v (r' + 1),
          (‖(∏ i : Fin (r' + 1), ((Q.x.q : ℂ)) ^ ((((r' + 1 : ℕ) : ℤ) - 1 - 2 * i.val) * μ₁ i)) * ∏ i : Fin (r' + 1), ((Q.x.q : ℂ)) ^ ((((r' + 1 : ℕ) : ℤ) - 1 - 2 * i.val) * μ₂ i)‖₊ : ENNReal) *
          (∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1)
            (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val) (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val) p‖₊ : ENNReal)
            ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1)) *
          (‖LocalCorrespondence.ev W₁ (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val)‖₊ : ENNReal) * (‖LocalCorrespondence.ev W₂ (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val)‖₊ : ENNReal) *
          ENNReal.ofReal ((‖(diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val).det‖ * ‖(diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val).det‖) ^ (s.re - ((m + 1 : ℝ) - (r' + 1) - 1) / 2))
          ∂Q.D.dk (r' + 1) ∂Q.D.dk (r' + 1)
        ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))

def d2 (G : Glob F k) : kˣ := Units.mk0 (2 * G.δ) (mul_ne_zero two_ne_zero G.δne)

def cc (G : Glob F k) (m r' : ℕ) : Fin 3 → kˣ := ![d2 G ^ ((r' + 1) * (m - r' - 1)), d2 G ^ (r' + 1), -d2 G]

end ArtinGaloisProofs.SplitUnfoldingIwasawa
