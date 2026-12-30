import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitPointwiseStep.ColumnCommutation
import Gln.ForMathlib.Compatibility.MemLp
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

section
variable {r q L : ℕ}

theorem columnShear_neg_columnShear (hLr : L < r) (cc : Fin L → Q.y.K) (z : Fin r × Fin q → Q.x.K) :
    zt Q hLr (-cc) (zt Q hLr cc z) = z := by
  funext p
  simp only [zt, Pi.neg_apply, map_neg, lt_self_iff_false, dif_neg, not_false_eq_true, sub_zero]
  split_ifs <;> ring

theorem measurable_columnShear₂ (hLr : L < r) (cc : Fin L → Q.y.K) : Measurable (zt Q (q := q) hLr cc) := by
  refine CompatibilityTheory.measurable_pi_lambda _ fun p => ?_
  simp only [zt]
  split_ifs
  · exact (measurable_pi_apply p).sub ((measurable_pi_apply _).const_mul _)
  · simpa using measurable_pi_apply p

def ztE (hLr : L < r) (cc : Fin L → Q.y.K) : (Fin r × Fin q → Q.x.K) ≃ᵐ (Fin r × Fin q → Q.x.K) where
  toFun := zt Q hLr cc
  invFun := zt Q hLr (-cc)
  left_inv z := columnShear_neg_columnShear Q hLr cc z
  right_inv z := by simpa using columnShear_neg_columnShear Q hLr (-cc) z
  measurable_toFun := measurable_columnShear₂ Q hLr cc
  measurable_invFun := measurable_columnShear₂ Q hLr (-cc)

theorem measurePreserving_columnShear₃ (hLr : L < r) (cc : Fin L → Q.y.K) :
    MeasurePreserving (zt Q (q := q) hLr cc) (Measure.pi fun _ => Q.Dx.dx) (Measure.pi fun _ => Q.Dx.dx) := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  let P : Fin r × Fin q → Prop := fun i => L ≤ i.1.val
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin r × Fin q => Q.x.K) P
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin r × Fin q => Q.Dx.dx) P
  let t : (∀ i : Subtype P, Q.x.K) → (∀ i : {i // ¬ P i}, Q.x.K) := fun a i =>
    -(Q.δv * Q.e.f (cc ⟨i.1.1.val, by have := i.2; simp only [P, not_le] at this; exact this⟩) *
      a ⟨(⟨L, hLr⟩, i.1.2), le_refl L⟩)
  have htm : Measurable t := by
    refine CompatibilityTheory.measurable_pi_lambda _ fun i => ?_
    exact ((measurable_pi_apply _).const_mul _).neg
  have hsk : MeasurePreserving (fun w : (∀ i : Subtype P, Q.x.K) × (∀ i : {i // ¬ P i}, Q.x.K) => (id w.1, t w.1 + w.2))
      ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx))
      ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx)) := by
    have hgm : Measurable (Function.uncurry fun (a : ∀ i : Subtype P, Q.x.K) (b : ∀ i : {i // ¬ P i}, Q.x.K) =>
        t a + b) := (htm.comp measurable_fst).add measurable_snd
    exact MeasurePreserving.skew_product (μc := Measure.pi fun _ : {i // ¬ P i} => Q.Dx.dx)
      (μd := Measure.pi fun _ : {i // ¬ P i} => Q.Dx.dx) (MeasurePreserving.id (Measure.pi fun _ : Subtype P => Q.Dx.dx))
      hgm (Filter.Eventually.of_forall fun a =>
        (measurePreserving_add_left (Measure.pi fun _ : {i // ¬ P i} => Q.Dx.dx) (t a)).map_eq)
  have hc := (he.symm e).comp (hsk.comp he)
  convert hc using 1
  funext z p
  simp only [Function.comp_apply, e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, id,
    MeasurableEquiv.piEquivPiSubtypeProd_apply, zt, t, Pi.add_apply, P]
  by_cases h : L ≤ p.1.val
  · simp only [h, dif_pos]
    rw [dif_neg (by omega), sub_zero]
  · simp only [h, dif_neg, not_false_eq_true]
    rw [dif_pos (by omega)]
    ring

end


theorem colMove {n r j L : ℕ} (hl : j + r = n + L) (h2r : 2 * r ≤ n) (hjn : j < n) (hLr : L < r) (hrj : r < j)
    (cc : Fin L → Q.y.K) (Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (M : Matrix (Fin n) (Fin n) Q.x.K) :
    Iin Q n r j Ψ (Q.ul n (uR Q r L cc) * M) =
      ∫ p : (Fin (j - r) × Fin r → Q.y.K) × ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))),
        Ψ (Q.act (Q.sX n r (Q.eJ n r j)) (Q.nCol n r j (zc Q r L cc) * (Q.stabiliserQuotientSection n r j p.1 p.2.1 p.2.2.1 p.2.2.2 * M))) *
          conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection n r j p.1 p.2.1 p.2.2.1 p.2.2.2))
        ∂((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
          ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx)))) := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  have hpt : ∀ X yd yk z, Q.act (Q.sX n r (Q.eJ n r j)) (Q.stabiliserQuotientSection n r j X yd yk z * (Q.ul n (uR Q r L cc) * M)) =
      Q.act (Q.sX n r (Q.eJ n r j)) (Q.nCol n r j (zc Q r L cc) * (Q.stabiliserQuotientSection n r j X yd yk (zt Q hLr cc z) * M)) := by
    intro X yd yk z
    rw [← stab_col Q hl h2r hjn hLr hrj.le cc, upperLeft_eq_one_add_smul_stepSuperdiagonalColumn Q hLr cc,
      ← stab_low Q hLr X cc ((1 + Q.δv • StepSuperdiagonalColumnMatrix Q n L cc) * (Q.stabiliserQuotientSection n r j X yd yk (zt Q hLr cc z) * M))]
    congr 1
    unfold QL.stabiliserQuotientSection
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (Q.uJ n r j X yd yk (fun _ => 0)), conj_z Q hLr hrj hjn cc z,
      ← Matrix.mul_assoc (Q.uJ n r j X yd yk (fun _ => 0)), conj_low Q hLr X yd yk cc]
    simp only [Matrix.mul_assoc]
  have : SigmaFinite (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.Dx.dx) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : TYk n r j => Q.Dx.dx) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : TYd n r j => Q.Dy.dx) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin (j - r) × Fin r => Q.Dy.dx) := inferInstance
  have : SFinite ((Measure.pi fun _ : TYk n r j => Q.Dx.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.Dx.dx)) := inferInstance
  have : SFinite ((Measure.pi fun _ : TYd n r j => Q.Dy.dx).prod ((Measure.pi fun _ : TYk n r j => Q.Dx.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.Dx.dx))) := inferInstance
  let T := (MeasurableEquiv.refl (Fin (j - r) × Fin r → Q.y.K)).prodCongr
    ((MeasurableEquiv.refl (TYd n r j → Q.y.K)).prodCongr
      ((MeasurableEquiv.refl (TYk n r j → Q.x.K)).prodCongr (ztE Q (q := n - j - 1) hLr cc)))
  have hT : MeasurePreserving T ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
          ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx))))
      ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
          ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx)))) :=
    (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod (measurePreserving_columnShear₃ Q hLr cc)))
  unfold Iin
  conv_rhs => rw [← hT.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  obtain ⟨X, yd, yk, z⟩ := p
  dsimp only
  show _ = Ψ (Q.act (Q.sX n r (Q.eJ n r j)) (Q.nCol n r j (zc Q r L cc) *
      (Q.stabiliserQuotientSection n r j X yd yk (zt Q hLr cc z) * M))) * conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection n r j X yd yk (zt Q hLr cc z)))
  rw [hpt, character_stabiliserQuotientSection_indep Q hrj X yd yk (zt Q hLr cc z) z]

end ArtinGaloisProofs.PointwiseOrbitStep
