import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnFourierInversion.SchwartzBruhatWeight
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5x_four
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF SymplecticTransfer LocalHarmonicAnalysis.WeilRepresentationPresentation AdelicSymplecticBasics

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QS G)

theorem psi_add (x y : Q.x.K) : (Q.D.ψ (x + y) : ℂ) = Q.D.ψ x * Q.D.ψ y := by
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]

theorem psi_conj (x : Q.x.K) : conj (Q.D.ψ x : ℂ) = Q.D.ψ (-x) := by
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem point {a b r : ℕ} (h : a + b = r) (ha : 0 < a) {c0 : ℤ} (hC : Cond (v := Q.w) Q.D.ψ c0)
    {η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ} (hη1 : IsLocallyConstant η) (hη2 : HasCompactSupport η)
    (M₁ A₂ : GL (Fin r) Q.x.K) (ξ ζ₁ ζ₂ : Fin r → Q.x.K) (c : Fin a → Q.x.K) :
    (∫ y, η (y.1 ᵥ* (cMat Q r c * M₁.val), y.2 ᵥ* A₂.val) *
        (Q.D.ψ (-(∑ i, y.1 i * (cMat Q r c *ᵥ (ζ₁ - cHat Q r c)) i) + ∑ i, y.2 i * (ζ₂ - cHat Q r c) i) : ℂ)
        ∂((μv Q r).prod (μv Q r))) *
      (Q.D.ψ (-(∑ i, ξ i * cHat Q r c i)) : ℂ) * conj (Q.D.ψ (c ⟨a - 1, by omega⟩) : ℂ) =
    ((‖(2 : Q.x.K) * Q.dv‖ ^ r : ℝ) : ℂ) *
      ∫ s, (∫ e, g0 Q h η M₁.val A₂.val ζ₁ ζ₂ (fun i => -ξ i - (if i.val + 1 = a then 2 * Q.dv else 0)) (s, e)
        ∂((μv Q r).prod (μv Q b))) * (Q.D.ψ (-(s ⬝ᵥ c)) : ℂ) ∂μv Q a := by
  set ch := cHat Q r c
  set β : Fin r → Q.x.K := fun i => -ξ i - (if i.val + 1 = a then 2 * Q.dv else 0) with hβ
  set ca := c ⟨a - 1, by omega⟩
  have dP : (cMat Q r c).det ≠ 0 := by rw [det_cMat]; exact one_ne_zero
  let P : GL (Fin r) Q.x.K := Matrix.GeneralLinearGroup.mkOfDetNeZero (cMat Q r c) dP
  have hPv : P.val = cMat Q r c := rfl
  have hP : ‖P.val.det‖ = 1 := by rw [hPv, det_cMat, norm_one]
  have mp1 : MeasurePreserving (· ᵥ* P.val) (μv Q r) (μv Q r) :=
    ⟨(continuous_id.matrix_vecMul continuous_const).measurable, by rw [vec_map_vecMul, hP]; simp⟩
  have mp2 := mp1.prod (MeasurePreserving.id (μv Q r))
  let F1 : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ := fun p =>
    η (p.1 ᵥ* M₁.val, p.2 ᵥ* A₂.val) * (Q.D.ψ (-(p.1 ⬝ᵥ (ζ₁ - ch)) + p.2 ⬝ᵥ (ζ₂ - ch)) : ℂ)
  have hF1c : Continuous F1 := (h0_lc Q hC hη1 M₁.val A₂.val (ζ₁ - ch) (ζ₂ - ch)).continuous
  have s1 : (∫ y, η (y.1 ᵥ* (cMat Q r c * M₁.val), y.2 ᵥ* A₂.val) *
        (Q.D.ψ (-(∑ i, y.1 i * (cMat Q r c *ᵥ (ζ₁ - ch)) i) + ∑ i, y.2 i * (ζ₂ - ch) i) : ℂ)
        ∂((μv Q r).prod (μv Q r))) = ∫ p, F1 p ∂((μv Q r).prod (μv Q r)) := by
    have := integral_map (μ := (μv Q r).prod (μv Q r)) mp2.measurable.aemeasurable (f := F1) hF1c.aestronglyMeasurable
    rw [mp2.map_eq] at this
    rw [this]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show _ = η ((y.1 ᵥ* cMat Q r c) ᵥ* M₁.val, y.2 ᵥ* A₂.val) *
      (Q.D.ψ (-((y.1 ᵥ* cMat Q r c) ⬝ᵥ (ζ₁ - ch)) + y.2 ⬝ᵥ (ζ₂ - ch)) : ℂ)
    rw [vecMul_vecMul, ← dotProduct_mulVec]
    rfl
  rw [s1, ← integral_mul_const, ← integral_mul_const]
  let F2 : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ := fun p =>
    h0 Q η M₁.val A₂.val ζ₁ ζ₂ p * (Q.D.ψ ((fun i => p.1 i - p.2 i - ξ i) ⬝ᵥ ch - ca) : ℂ)
  have hF2 : IsLocallyConstant F2 := (h0_lc Q hC hη1 M₁.val A₂.val ζ₁ ζ₂).mul (hC.lc.comp_continuous
    (((continuous_pi fun i => (((continuous_apply i).comp continuous_fst).sub
      ((continuous_apply i).comp continuous_snd)).sub continuous_const).dotProduct continuous_const).sub
      continuous_const))
  have s2 : ∀ p, F1 p * (Q.D.ψ (-(∑ i, ξ i * ch i)) : ℂ) * conj (Q.D.ψ ca : ℂ) = F2 p := by
    intro p
    simp only [F1, F2, h0, psi_conj]
    simp only [mul_assoc, ← psi_add]
    congr 3
    have e1 : (fun i => p.1 i - p.2 i - ξ i) = p.1 - p.2 - ξ := rfl
    have e2 : (∑ i, ξ i * ch i) = ξ ⬝ᵥ ch := rfl
    rw [e1, e2]
    simp only [dotProduct_sub, sub_dotProduct]
    ring
  rw [integral_congr_ae (ae_of_all _ s2), shear_int Q β F2 hF2.continuous]
  have hF3 : Continuous (fun p : (Fin r → Q.x.K) × (Fin r → Q.x.K) =>
      F2 (p.1, fun i => p.1 i + β i + 2 * Q.dv * p.2 i)) :=
    hF2.continuous.comp (continuous_fst.prodMk (continuous_pi fun i =>
      (((continuous_apply i).comp continuous_fst).add continuous_const).add
        (continuous_const.mul ((continuous_apply i).comp continuous_snd))))
  rw [split_int Q h _ hF3]
  congr 1
  have s5 : ∀ q : (Fin a → Q.x.K) × ((Fin r → Q.x.K) × (Fin b → Q.x.K)),
      F2 (q.2.1, fun i => q.2.1 i + β i + 2 * Q.dv * spl Q h (q.1, q.2.2) i) =
        g0 Q h η M₁.val A₂.val ζ₁ ζ₂ β q * (Q.D.ψ (-(q.1 ⬝ᵥ c)) : ℂ) := by
    intro q
    simp only [F2]
    congr 2
    have e3 : (fun i => q.2.1 i - (q.2.1 i + β i + 2 * Q.dv * spl Q h (q.1, q.2.2) i) - ξ i) =
        (fun i : Fin r => (if i.val + 1 = a then 2 * Q.dv else 0) - 2 * Q.dv * spl Q h (q.1, q.2.2) i) := by
      funext i; simp only [hβ]; ring
    rw [e3, dot_key Q h rfl ha c (q.1, q.2.2)]
    congr 1
    show ca - q.1 ⬝ᵥ c - ca = _
    ring
  rw [integral_congr_ae (ae_of_all _ s5)]
  have hint : Integrable (fun q : (Fin a → Q.x.K) × ((Fin r → Q.x.K) × (Fin b → Q.x.K)) =>
      g0 Q h η M₁.val A₂.val ζ₁ ζ₂ β q * (Q.D.ψ (-(q.1 ⬝ᵥ c)) : ℂ)) ((μv Q a).prod ((μv Q r).prod (μv Q b))) := by
    have i1 : ∀ m, SFinite (μv Q m) := fun _ => inferInstance
    have i2 : ∀ m, IsFiniteMeasureOnCompacts (μv Q m) := fun _ => inferInstance
    have i3 : IsFiniteMeasureOnCompacts ((μv Q r).prod (μv Q b)) := inferInstance
    have i4 : IsFiniteMeasureOnCompacts ((μv Q a).prod ((μv Q r).prod (μv Q b))) := inferInstance
    refine Continuous.integrable_of_hasCompactSupport ?_ (g0_cs Q h hη2 M₁ A₂ ζ₁ ζ₂ β).mul_right
    exact (g0_lc Q hC h hη1 M₁.val A₂.val ζ₁ ζ₂ β).continuous.mul
      (hC.lc.comp_continuous (continuous_fst.dotProduct continuous_const).neg).continuous
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  exact integral_mul_const _ _

end ArtinGaloisProofs.a5x_four
