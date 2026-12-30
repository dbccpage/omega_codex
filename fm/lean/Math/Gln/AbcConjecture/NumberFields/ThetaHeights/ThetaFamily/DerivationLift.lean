module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.HirotaSpan
public import Gln.AbcConjecture.NumberFields.Preliminaries.Projective.VectorFields

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃ AbcNumberFields.Projective

section Lift

variable {M : ℕ}

variable {B : Type} [CommRing B] [Algebra B (TotalField g)]

def logFamilyDerivative (a₀ : Characteristic g M) (j : Fin g) : TotalField g :=
  familyDerivation j (familyCoordinate M a₀) / familyCoordinate M a₀

def liftHorizontal (a₀ : Characteristic g M) (t : BaseIndex g) : Derivation ℂ (TotalField g) (TotalField g) :=
  t.elim (totalHorizontal none) fun p => totalHorizontal (some p) - fieldTwoPiI g •
    (logFamilyDerivative a₀ p.1.1 • familyDerivation p.1.2 + logFamilyDerivative a₀ p.1.2 • familyDerivation p.1.1)

theorem liftHorizontal_baseElement (a₀ : Characteristic g M) (t : BaseIndex g) (F : BaseRing g) :
    liftHorizontal a₀ t (baseElement g F) =
      baseElement g (smoothRing.derivation (baseOpen g) (Pi.single t 1) F) := by
  cases t with
  | none => exact totalHorizontal_baseElement none F
  | some p =>
    simp only [liftHorizontal, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply, Derivation.add_apply,
      familyDerivation_baseElement, smul_zero, add_zero, sub_zero, totalHorizontal_baseElement]

private theorem derivation_div (D : Derivation ℂ (TotalField g) (TotalField g)) (u : TotalField g)
    {w : TotalField g} (hw : w ≠ 0) : D (u / w) = (w * D u - u * D w) / w ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hw), mul_comm, sq_mul_map_div D u hw]

theorem liftHorizontal_div (a₀ a : Characteristic g M) (t : BaseIndex g) :
    liftHorizontal a₀ t (familyCoordinate M a / familyCoordinate M a₀) =
      ((familyMoment 0 M a₀ ^ 2)⁻¹ • ((fieldScale g)⁻¹ • hirotaVector M a a₀) -
        (familyMoment 0 M a / familyMoment 0 M a₀ / familyMoment 0 M a₀ ^ 2) •
          ((fieldScale g)⁻¹ • hirotaVector M a₀ a₀)) t := by
  have hw := familyMoment_ne_zero a₀
  have hκ := fieldScale_ne_zero (g := g)
  simp only [familyCoordinate_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  cases t with
  | none =>
    simp only [liftHorizontal, hirotaVector, Option.elim_none]
    rw [derivation_div _ _ hw, totalHorizontal_none_familyMoment, totalHorizontal_none_familyMoment]
    field_simp
    ring
  | some p =>
    have h1 : ∀ j (e : Characteristic g M), familyDerivation j (familyMoment 0 M e) = familyMoment {j} M e :=
      fun j e => familyDerivation_familyMoment j 0 e
    have h2 : ∀ e : Characteristic g M, totalHorizontal (some p) (familyMoment 0 M e) =
        fieldTwoPiI g * familyMoment {p.1.1, p.1.2} M e := fun e => totalHorizontal_some_familyMoment p 0 e
    simp only [liftHorizontal, hirotaVector, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply,
      Derivation.add_apply, smul_eq_mul, logFamilyDerivative, familyCoordinate_eq]
    rw [derivation_div _ _ hw, derivation_div _ _ hw, derivation_div _ _ hw, h1, h1, h1, h1, h2, h2, hirotaForm,
      hirotaForm]
    field_simp
    ring

def liftScale (g : ℕ) : TotalField g :=
  baseElement g (((2 * Real.pi * I) ^ Fintype.card (SiegelIndex g))⁻¹ • baseScale g ^ (2 * g + 3))

def frameMatrix (f : Frame g M) : Matrix (BaseIndex g) (BaseIndex g) (TotalField g) :=
  Matrix.of fun s t => nullGradient M (f s) t

def framePairing (f : Frame g M) (i : BaseIndex g) (v : BaseIndex g → TotalField g) : TotalField g :=
  ∑ t, liftScale g * ((frameMatrix f).updateRow i (Pi.single t 1)).det * v t

theorem framePairing_eq (f : Frame g M) (i : BaseIndex g) (v : BaseIndex g → TotalField g) :
    framePairing f i v = liftScale g * ((frameMatrix f).updateRow i v).det := by
  have h : v = ∑ t, v t • (Pi.single t 1 : BaseIndex g → TotalField g) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h, ← Matrix.cramer_transpose_apply, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_transpose_apply,
    framePairing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem framePairing_add (f : Frame g M) (i : BaseIndex g) (v w : BaseIndex g → TotalField g) :
    framePairing f i (v + w) = framePairing f i v + framePairing f i w := by
  simp only [framePairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem framePairing_sub (f : Frame g M) (i : BaseIndex g) (v w : BaseIndex g → TotalField g) :
    framePairing f i (v - w) = framePairing f i v - framePairing f i w := by
  simp only [framePairing, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem framePairing_smul (f : Frame g M) (i : BaseIndex g) (u : TotalField g) (v : BaseIndex g → TotalField g) :
    framePairing f i (u • v) = u * framePairing f i v := by
  simp only [framePairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem framePairing_baseElement (f : Frame g M) (i : BaseIndex g) (F : BaseRing g) :
    framePairing f i (fun t => baseElement g (smoothRing.derivation (baseOpen g) (Pi.single t 1) F)) =
      baseElement g (modularJacobian (Function.update (fun s => thetaNull M (f s)) i F)) := by
  have hA : (Matrix.of fun s t : BaseIndex g => smoothRing.derivation (baseOpen g) (Pi.single t 1)
      (Function.update (fun s => thetaNull M (f s)) i F s)) =
      (Matrix.of fun s t : BaseIndex g => smoothRing.derivation (baseOpen g) (Pi.single t 1) (thetaNull M (f s))).updateRow
        i fun t => smoothRing.derivation (baseOpen g) (Pi.single t 1) F := by
    ext s t
    by_cases hs : s = i
    · subst hs
      simp
    · simp [hs]
  rw [framePairing_eq, modularJacobian, smoothRing.jacobian, hA, ← smul_mul_assoc, map_mul, AlgHom.map_det,
    AlgHom.mapMatrix_apply, Matrix.map_updateRow]
  rfl

theorem framePairing_nullGradient (f : Frame g M) (i : BaseIndex g) (e : Characteristic g M) :
    framePairing f i (nullGradient M e) = baseElement g (frameForm M (Function.update f i e)) := by
  have h : Function.update (fun s => thetaNull M (f s)) i (thetaNull M e) =
      fun s => thetaNull M (Function.update f i e s) := by
    funext s
    by_cases hs : s = i
    · subst hs
      simp
    · simp [hs]
  rw [frameForm, ← h, ← framePairing_baseElement]
  rfl

theorem framePairing_gradientSpan_mem (hW : ∀ f : Frame g M, baseElement g (frameForm M f) ∈
      (algebraMap B (TotalField g)).range) (f : Frame g M) (i : BaseIndex g) {a₀ : Characteristic g M}
    {v : BaseIndex g → TotalField g} (hv : v ∈ gradientSpan M B) :
    framePairing f i v ∈ chart B (familyCoordinate M) a₀ := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hW (Function.update f i e)
    rw [framePairing_nullGradient, ← hb]
    exact Subalgebra.algebraMap_mem _ b
  | zero =>
    simp [framePairing]
  | add x y _ _ hx hy =>
    rw [framePairing_add]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [← algebraMap_smul (TotalField g) b x, framePairing_smul]
    exact mul_mem (Subalgebra.algebraMap_mem _ b) hx

theorem framePairing_coordinateSpan_mem (hW : ∀ f : Frame g M, baseElement g (frameForm M f) ∈
      (algebraMap B (TotalField g)).range) (f : Frame g M) (i : BaseIndex g) {a₀ : Characteristic g M}
    {u : TotalField g} (hu : ∀ a b, u * familyMoment 0 M a * familyMoment 0 M b ∈ chart B (familyCoordinate M) a₀)
    {v : BaseIndex g → TotalField g} (hv : v ∈ coordinateSpan M B) :
    framePairing f i (u • v) ∈ chart B (familyCoordinate M) a₀ := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, w, hw, rfl⟩ := hx
    rw [smul_smul, framePairing_smul, ← mul_assoc]
    exact mul_mem (hu a b) (framePairing_gradientSpan_mem hW f i hw)
  | zero =>
    simp [framePairing]
  | add x y _ _ hx hy =>
    rw [smul_add, framePairing_add]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [smul_comm, ← algebraMap_smul (TotalField g) b, framePairing_smul]
    exact mul_mem (Subalgebra.algebraMap_mem _ b) hx

end Lift

theorem ThetaBase.exists_derivation_lift {M c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : ThetaBase g M c B)
    (hW : ∀ f : Frame g M, baseElement g (frameForm M f) ∈ (algebraMap B (TotalField g)).range)
    (f : Frame g M) (i : BaseIndex g) (a₀ : Characteristic g M) :
    ∃ E : Derivation ℂ (TotalField g) (TotalField g),
      (∀ F : BaseRing g, E (baseElement g F) =
        baseElement g (modularJacobian (Function.update (fun s => thetaNull M (f s)) i F))) ∧
      ∀ a, E (familyCoordinate M a / familyCoordinate M a₀) ∈ chart B (familyCoordinate M) a₀ := by
  let E : Derivation ℂ (TotalField g) (TotalField g) :=
    ∑ t, (liftScale g * ((frameMatrix f).updateRow i (Pi.single t 1)).det) • liftHorizontal a₀ t
  have hE : ∀ x, E x = framePairing f i fun t => liftHorizontal a₀ t x := by
    intro x
    rw [show E x = Derivation.coeFnAddMonoidHom E x from rfl, map_sum, Finset.sum_apply]
    rfl
  refine ⟨E, fun F => ?_, fun a => ?_⟩
  · rw [hE, ← framePairing_baseElement]
    simp only [liftHorizontal_baseElement]
  · have hw := familyMoment_ne_zero a₀
    have hmem : ∀ r, familyMoment 0 M r / familyMoment 0 M a₀ ∈ chart B (familyCoordinate M) a₀ :=
      fun r => div_mem_chart (familyCoordinate M) r a₀
    rw [hE]
    simp only [liftHorizontal_div]
    rw [show (fun t => ((familyMoment 0 M a₀ ^ 2)⁻¹ • ((fieldScale g)⁻¹ • hirotaVector M a a₀) -
        (familyMoment 0 M a / familyMoment 0 M a₀ / familyMoment 0 M a₀ ^ 2) •
          ((fieldScale g)⁻¹ • hirotaVector M a₀ a₀)) t) = _ from rfl, framePairing_sub]
    refine sub_mem (framePairing_coordinateSpan_mem hW f i (fun r q => ?_) (T.hirotaVector_mem hM h2 a a₀))
      (framePairing_coordinateSpan_mem hW f i (fun r q => ?_) (T.hirotaVector_mem hM h2 a₀ a₀))
    · rw [show (familyMoment 0 M a₀ ^ 2)⁻¹ * familyMoment 0 M r * familyMoment 0 M q =
          familyMoment 0 M r / familyMoment 0 M a₀ * (familyMoment 0 M q / familyMoment 0 M a₀) by
        field_simp]
      exact mul_mem (hmem r) (hmem q)
    · rw [show familyMoment 0 M a / familyMoment 0 M a₀ / familyMoment 0 M a₀ ^ 2 * familyMoment 0 M r *
          familyMoment 0 M q = familyMoment 0 M a / familyMoment 0 M a₀ *
            (familyMoment 0 M r / familyMoment 0 M a₀) * (familyMoment 0 M q / familyMoment 0 M a₀) by
        field_simp]
      exact mul_mem (mul_mem (hmem a) (hmem r)) (hmem q)

end AbcNumberFields.ThetaHeights
