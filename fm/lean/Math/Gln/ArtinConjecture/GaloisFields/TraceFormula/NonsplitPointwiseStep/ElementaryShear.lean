import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitPointwiseStep.OrbitalIntegralTranslate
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
variable {n r j : ℕ}

def ykS (s : Q.x.K) (yk : TYk n r (j - 1) → Q.x.K) : TYk n r (j - 1) → Q.x.K := fun q =>
  yk q + if q.1.1.val + r + 1 = j then s * (if q.1.2.val + r = j then 1 else
    if h : j - r < n - r ∧ j < q.1.2.val + r ∧ (j - 1) - r ≤ j - r ∧ n - 2 * r + ((j - 1) + r - n) ≤ q.1.2.val then
      yk ⟨(⟨j - r, h.1⟩, q.1.2), by simp only [Fin.lt_def]; omega, h.2.2.1, h.2.2.2⟩ else 0) else 0

theorem elementaryShear_neg_elementaryShear (s : Q.x.K) (yk : TYk n r (j - 1) → Q.x.K) : ykS Q (-s) (ykS Q s yk) = yk := by
  funext q
  simp only [ykS]
  split_ifs <;> first | (exfalso; omega) | ring

theorem matrixUnit_mul_section_apply (hrj : r + 1 < j) (hjn : j < n) (X : Fin (j - 1 - r) × Fin r → Q.y.K) (yd : TYd n r (j - 1) → Q.y.K)
    (yk : TYk n r (j - 1) → Q.x.K) (a c : Fin n) :
    (Eij Q n j * Q.uJ n r (j - 1) X yd yk (fun _ => 0)) a c = if a.val + 1 = j then Q.uJ n r (j - 1) X yd yk (fun _ => 0) ⟨j, hjn⟩ c else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j, hjn⟩]
  · simp only [Eij, of_apply, and_true]
    split_ifs <;> simp
  · intro t _ ht
    have : t.val ≠ j := fun h => ht (Fin.ext h)
    simp only [Eij, of_apply]
    rw [if_neg (by omega), zero_mul]
  · simp

theorem one_add_smul_matrixUnit_mul_section (hrj : r + 1 < j) (hjn : j < n) (hL : n < j + r) (h2r : 2 * r < n) (s : Q.x.K) (X : Fin (j - 1 - r) × Fin r → Q.y.K)
    (yd : TYd n r (j - 1) → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K) :
    (1 + s • Eij Q n j) * Q.uJ n r (j - 1) X yd yk (fun _ => 0) = Q.uJ n r (j - 1) X yd (ykS Q s yk) (fun _ => 0) := by
  refine Matrix.ext fun a c => ?_
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    matrixUnit_mul_section_apply Q hrj hjn]
  simp only [QL.uJ, ykS, of_apply]
  split_ifs <;> (try simp only [Fin.ext_iff] at *) <;> first | (exfalso; omega) | (simp only [mul_one, mul_zero, add_zero, zero_add]; done) | rfl | skip

theorem upperRightUnipotent_zero : Q.nZ n r (j - 1) 0 = 1 := by
  refine Matrix.ext fun a b => ?_
  simp only [QL.nZ, of_apply, Pi.zero_apply, Matrix.one_apply]
  split_ifs <;> rfl

theorem character_section_elementaryShear (hrj : r + 1 < j) (hjn : j < n) (hL : n < j + r) (h2r : 2 * r < n) (s : Q.x.K)
    (X : Fin (j - 1 - r) × Fin r → Q.y.K) (yd : TYd n r (j - 1) → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K)
    (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection n r (j - 1) X yd (ykS Q s yk) z) = Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection n r (j - 1) X yd yk z) * (Q.Dx.ψ s : ℂ) := by
  have hrj' : r < j - 1 := by omega
  rw [character_stabiliserQuotientSection_indep Q hrj' X yd (ykS Q s yk) z 0, character_stabiliserQuotientSection_indep Q hrj' X yd yk z 0]
  unfold QL.stabiliserQuotientSection
  rw [upperRightUnipotent_zero, Matrix.mul_one, Matrix.mul_one, ← one_add_smul_matrixUnit_mul_section Q hrj hjn hL h2r s]
  unfold QL.inertSuperdiagonalCharacter
  set A := Q.uJ n r (j - 1) X yd yk (fun _ => 0)
  have hsplit : ∀ i c : Fin n, (if i.val + 1 = c.val then ((1 + s • Eij Q n j) * A) i c else 0) =
      (if i.val + 1 = c.val then A i c else 0) + s * (if i.val + 1 = c.val then (Eij Q n j * A) i c else 0) := by
    intro i c
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hone : (∑ i : Fin n, ∑ c : Fin n, if i.val + 1 = c.val then (Eij Q n j * A) i c else 0) = 1 := by
    rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n)]
    · rw [Finset.sum_eq_single (⟨j, hjn⟩ : Fin n)]
      · simp only [A, matrixUnit_mul_section_apply Q hrj hjn]
        rw [if_pos (by omega), if_pos (by omega)]
        simp [QL.uJ]
      · intro c _ hc
        rw [if_neg]
        intro h
        exact hc (Fin.ext (by simp only [Fin.val_mk] at h ⊢; omega))
      · simp
    · intro i _ hi
      have : i.val ≠ j - 1 := fun h => hi (Fin.ext h)
      refine Finset.sum_eq_zero fun c _ => ?_
      simp only [A, matrixUnit_mul_section_apply Q hrj hjn]
      split_ifs <;> first | (exfalso; omega) | rfl
    · simp
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hone, mul_one]
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]

theorem measurable_elementaryShear (s : Q.x.K) : Measurable (ykS Q (n := n) (r := r) (j := j) s) := by
  refine CompatibilityTheory.measurable_pi_lambda _ fun q => ?_
  simp only [ykS]
  refine (measurable_pi_apply q).add ?_
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply _).const_mul _
  · exact measurable_const
  · exact measurable_const

def rowShearEquiv (s : Q.x.K) : (TYk n r (j - 1) → Q.x.K) ≃ᵐ (TYk n r (j - 1) → Q.x.K) where
  toFun := ykS Q s
  invFun := ykS Q (-s)
  left_inv yk := elementaryShear_neg_elementaryShear Q s yk
  right_inv yk := by simpa using elementaryShear_neg_elementaryShear Q (-s) yk
  measurable_toFun := measurable_elementaryShear Q s
  measurable_invFun := measurable_elementaryShear Q (-s)

theorem measurePreserving_elementaryShear (s : Q.x.K) :
    MeasurePreserving (ykS Q (n := n) (r := r) (j := j) s) (Measure.pi fun _ => Q.Dx.dx) (Measure.pi fun _ => Q.Dx.dx) := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  let P : TYk n r (j - 1) → Prop := fun q => ¬ (q.1.1.val + r + 1 = j)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : TYk n r (j - 1) => Q.x.K) P
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : TYk n r (j - 1) => Q.Dx.dx) P
  let t : (∀ i : Subtype P, Q.x.K) → (∀ i : {i // ¬ P i}, Q.x.K) := fun a i =>
    s * (if i.1.1.2.val + r = j then 1 else
      if h : j - r < n - r ∧ j < i.1.1.2.val + r ∧ (j - 1) - r ≤ j - r ∧ n - 2 * r + ((j - 1) + r - n) ≤ i.1.1.2.val then
        a ⟨⟨(⟨j - r, h.1⟩, i.1.1.2), by simp only [Fin.lt_def]; omega, h.2.2.1, h.2.2.2⟩,
          by simp only [P]; omega⟩ else 0)
  have htm : Measurable t := by
    refine CompatibilityTheory.measurable_pi_lambda _ fun i => ?_
    refine Measurable.const_mul ?_ _
    split_ifs
    · exact measurable_const
    · exact measurable_pi_apply _
    · exact measurable_const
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
  funext yk q
  simp only [Function.comp_apply, e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, id,
    MeasurableEquiv.piEquivPiSubtypeProd_apply, ykS, t, Pi.add_apply, P]
  by_cases h : q.1.1.val + r + 1 = j
  · simp only [h, not_true_eq_false, dif_neg, not_false_eq_true, if_true]
    ring
  · simp only [h, if_false, add_zero, dif_pos, not_false_eq_true]

end
end ArtinGaloisProofs.PointwiseOrbitStep
