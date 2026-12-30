import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitPointwiseStep.ElementaryShear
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

def LeftColSt : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G) (j l : ℕ), r' + 1 < j →
  j < m + 1 → j + (r' + 1) = m + 1 + (l + 1) → ∀ (y cc : Fin (l + 1) → Q.y.K)
  (Ψ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K),
    ∫ p : Q.SectionCoordinates (m + 1) (r' + 1) (j - 1), Ψ (Q.act (Q.LowerTranslatedPoint (m + 1) (r' + 1) j (l + 1) y)
        (Q.nCol (m + 1) (r' + 1) j (Q.zc (r' + 1) (l + 1) cc) * (Q.uP (m + 1) (r' + 1) (j - 1) p * M))) *
      conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) (j - 1) p)) ∂Q.muJ (m + 1) (r' + 1) (j - 1) =
    Q.OrbitalIntegralAtTranslatedPoint (m + 1) (r' + 1) j (l + 1) y Ψ M

theorem stab_of_leftCol (h : LeftColSt (F := F) (k := k)) : StabYSt (F := F) (k := k) := by
  intro G m r' hr Q j l hj1 hj2 hl y cc Ψ M
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  have hj1' : r' + 1 + 1 < j := by omega
  rw [stab_left Q hl (by omega) hj2 (by omega) hj1' y cc Ψ M, ← h G m r' hr Q j l hj1 hj2 hl y cc Ψ M]
  set s := Q.δv * Q.e.f (∑ i, y i * cc i)
  have hψ : (Q.Dy.ψ (∑ i, y i * cc i) : ℂ) = Q.Dx.ψ s := by rw [Q.psiF]; rfl
  rw [hψ, ← integral_const_mul]
  have : SigmaFinite (Measure.pi fun _ : Fin (r' + 1) × Fin (m + 1 - (j - 1) - 1) => Q.Dx.dx) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : TYk (m + 1) (r' + 1) (j - 1) => Q.Dx.dx) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : TYd (m + 1) (r' + 1) (j - 1) => Q.Dy.dx) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin (j - 1 - (r' + 1)) × Fin (r' + 1) => Q.Dy.dx) := inferInstance
  have : SFinite ((Measure.pi fun _ : TYk (m + 1) (r' + 1) (j - 1) => Q.Dx.dx).prod
    (Measure.pi fun _ : Fin (r' + 1) × Fin (m + 1 - (j - 1) - 1) => Q.Dx.dx)) := inferInstance
  have : SFinite ((Measure.pi fun _ : TYd (m + 1) (r' + 1) (j - 1) => Q.Dy.dx).prod
    ((Measure.pi fun _ : TYk (m + 1) (r' + 1) (j - 1) => Q.Dx.dx).prod
    (Measure.pi fun _ : Fin (r' + 1) × Fin (m + 1 - (j - 1) - 1) => Q.Dx.dx))) := inferInstance
  let T := (MeasurableEquiv.refl (Fin (j - 1 - (r' + 1)) × Fin (r' + 1) → Q.y.K)).prodCongr
    ((MeasurableEquiv.refl (TYd (m + 1) (r' + 1) (j - 1) → Q.y.K)).prodCongr
      ((rowShearEquiv Q (n := m + 1) (r := r' + 1) (j := j) s).prodCongr
        (MeasurableEquiv.refl (Fin (r' + 1) × Fin (m + 1 - (j - 1) - 1) → Q.x.K))))
  have hT : MeasurePreserving T (Q.muJ (m + 1) (r' + 1) (j - 1)) (Q.muJ (m + 1) (r' + 1) (j - 1)) :=
    (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod ((measurePreserving_elementaryShear Q s).prod (MeasurePreserving.id _)))
  conv_rhs => rw [← hT.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  obtain ⟨X, yd, yk, z⟩ := p
  show Ψ (Q.act (Q.LowerTranslatedPoint (m + 1) (r' + 1) j (l + 1) y) (Q.nCol (m + 1) (r' + 1) j (Q.zc (r' + 1) (l + 1) cc) *
      ((1 + s • Eij Q (m + 1) j) * (Q.stabiliserQuotientSection (m + 1) (r' + 1) (j - 1) X yd yk z * M)))) *
      conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection (m + 1) (r' + 1) (j - 1) X yd yk z)) =
    (Q.Dx.ψ s : ℂ) * (Ψ (Q.act (Q.LowerTranslatedPoint (m + 1) (r' + 1) j (l + 1) y) (Q.nCol (m + 1) (r' + 1) j (Q.zc (r' + 1) (l + 1) cc) *
      (Q.stabiliserQuotientSection (m + 1) (r' + 1) (j - 1) X yd (ykS Q s yk) z * M))) *
      conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection (m + 1) (r' + 1) (j - 1) X yd (ykS Q s yk) z)))
  have hmat : (1 + s • Eij Q (m + 1) j) * (Q.stabiliserQuotientSection (m + 1) (r' + 1) (j - 1) X yd yk z * M) =
      Q.stabiliserQuotientSection (m + 1) (r' + 1) (j - 1) X yd (ykS Q s yk) z * M := by
    unfold QL.stabiliserQuotientSection
    rw [← one_add_smul_matrixUnit_mul_section Q hj1' hj2 (by omega) hr s, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hmat, character_section_elementaryShear Q hj1' hj2 (by omega) hr s, map_mul (starRingEnd ℂ)]
  have hc : (Q.Dx.ψ s : ℂ) * conj (Q.Dx.ψ s : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  calc _ = Ψ (Q.act (Q.LowerTranslatedPoint (m + 1) (r' + 1) j (l + 1) y) (Q.nCol (m + 1) (r' + 1) j (Q.zc (r' + 1) (l + 1) cc) *
      (Q.stabiliserQuotientSection (m + 1) (r' + 1) (j - 1) X yd (ykS Q s yk) z * M))) *
      conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection (m + 1) (r' + 1) (j - 1) X yd yk z)) * ((Q.Dx.ψ s : ℂ) * conj (Q.Dx.ψ s : ℂ)) := by
        rw [hc, mul_one]
    _ = _ := by ring

end ArtinGaloisProofs.PointwiseOrbitStep
