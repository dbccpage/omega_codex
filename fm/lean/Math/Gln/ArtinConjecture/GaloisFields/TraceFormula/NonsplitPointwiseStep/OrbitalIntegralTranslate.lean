import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitPointwiseStep.StabiliserAtPoint
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PointwiseOrbitStep
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

theorem stab_left {n r j L : ℕ} (hl : j + r = n + L) (h2r : 2 * r ≤ n) (hjn : j < n) (hLr : L < r)
    (hrj : r + 1 < j) (y cc : Fin L → Q.y.K) (Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (M : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.OrbitalIntegralAtTranslatedPoint n r j L y Ψ (Q.ul n (Q.lastColumnUnipotent₂ r L cc) * M) =
      ∫ p : Q.SectionCoordinates n r (j - 1), Ψ (Q.act (Q.LowerTranslatedPoint n r j L y) (Q.nCol n r j (Q.zc r L cc) *
        ((1 + (Q.δv * Q.e.f (∑ i, y i * cc i)) • Eij Q n j) * (Q.uP n r (j - 1) p * M)))) *
        conj (Q.inertSuperdiagonalCharacter (Q.uP n r (j - 1) p)) ∂Q.muJ n r (j - 1) := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  have hrj' : r < j - 1 := by omega
  have hjn' : j - 1 < n := by omega
  have hpt : ∀ X yd yk z, Q.act (Q.LowerTranslatedPoint n r j L y) (Q.stabiliserQuotientSection n r (j - 1) X yd yk z * (Q.ul n (Q.lastColumnUnipotent₂ r L cc) * M)) =
      Q.act (Q.LowerTranslatedPoint n r j L y) (Q.nCol n r j (Q.zc r L cc) *
        ((1 + (Q.δv * Q.e.f (∑ i, y i * cc i)) • Eij Q n j) * (Q.stabiliserQuotientSection n r (j - 1) X yd yk (zt Q hLr cc z) * M))) := by
    intro X yd yk z
    rw [← act_translatedPoint_eq_act_columnUnipotent_mul Q hl h2r hjn hLr (by omega) y cc,
      ← act_translatedPoint_one_add_low_mul Q hLr (by omega) y cc X ((1 + Q.δv • StepSuperdiagonalColumnMatrix Q n L cc) * (Q.stabiliserQuotientSection n r (j - 1) X yd yk (zt Q hLr cc z) * M))]
    congr 1
    rw [show Q.lastColumnUnipotent₂ r L cc = uR Q r L cc from rfl, upperLeft_eq_one_add_smul_stepSuperdiagonalColumn Q hLr cc]
    unfold QL.stabiliserQuotientSection
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (Q.uJ n r (j - 1) X yd yk (fun _ => 0)), conj_z Q hLr hrj' hjn' cc z,
      ← Matrix.mul_assoc (Q.uJ n r (j - 1) X yd yk (fun _ => 0)), conj_low Q hLr X yd yk cc]
    simp only [Matrix.mul_assoc]
  have : SigmaFinite (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.Dx.dx) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : TYk n r (j - 1) => Q.Dx.dx) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : TYd n r (j - 1) => Q.Dy.dx) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin (j - 1 - r) × Fin r => Q.Dy.dx) := inferInstance
  have : SFinite ((Measure.pi fun _ : TYk n r (j - 1) => Q.Dx.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.Dx.dx)) := inferInstance
  have : SFinite ((Measure.pi fun _ : TYd n r (j - 1) => Q.Dy.dx).prod ((Measure.pi fun _ : TYk n r (j - 1) => Q.Dx.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.Dx.dx))) := inferInstance
  let T := (MeasurableEquiv.refl (Fin (j - 1 - r) × Fin r → Q.y.K)).prodCongr
    ((MeasurableEquiv.refl (TYd n r (j - 1) → Q.y.K)).prodCongr
      ((MeasurableEquiv.refl (TYk n r (j - 1) → Q.x.K)).prodCongr (ztE Q (q := n - (j - 1) - 1) hLr cc)))
  have hT : MeasurePreserving T (Q.muJ n r (j - 1)) (Q.muJ n r (j - 1)) :=
    (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod (measurePreserving_columnShear₃ Q hLr cc)))
  unfold QL.OrbitalIntegralAtTranslatedPoint
  conv_rhs => rw [← hT.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  obtain ⟨X, yd, yk, z⟩ := p
  show Ψ (Q.act (Q.LowerTranslatedPoint n r j L y) (Q.stabiliserQuotientSection n r (j - 1) X yd yk z * (Q.ul n (Q.lastColumnUnipotent₂ r L cc) * M))) *
      conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection n r (j - 1) X yd yk z)) =
    Ψ (Q.act (Q.LowerTranslatedPoint n r j L y) (Q.nCol n r j (Q.zc r L cc) *
        ((1 + (Q.δv * Q.e.f (∑ i, y i * cc i)) • Eij Q n j) * (Q.stabiliserQuotientSection n r (j - 1) X yd yk (zt Q hLr cc z) * M)))) *
      conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection n r (j - 1) X yd yk (zt Q hLr cc z)))
  rw [hpt, character_stabiliserQuotientSection_indep Q hrj' X yd yk (zt Q hLr cc z) z]

end ArtinGaloisProofs.PointwiseOrbitStep
