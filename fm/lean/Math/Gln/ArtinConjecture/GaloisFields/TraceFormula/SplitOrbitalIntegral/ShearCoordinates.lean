import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegral.IntegrandComparison
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.HaarCoordinates.CayleyScaling
set_option autoImplicit false
open MeasureTheory Matrix ArtinGalois.EllipticWhittakerLocal
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitUnipotentCoordinates

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
variable (Q : QS G) (n r : ℕ)

def ext' {K : Type} [Zero K] (m : QL.InertMiddleCoordinates n r → K) : QL.Tri n → K := fun p =>
  if h : r ≤ p.1.1.val ∧ p.1.2.val < n - r then m ⟨p.1, p.2, h.1, h.2⟩ else 0

theorem splitLocalYElement_zero_eq_unitUpperTriangular (a : QL.InertMiddleCoordinates n r → Q.x.K) : Q.splitLocalYElement n r a 0 = QL.uT0 (ext' n r a) := by
  refine Matrix.ext fun i j => ?_
  simp only [QS.splitLocalYElement, QL.uT0, ext', Matrix.of_apply]
  split_ifs <;> first | rfl | simp | (exfalso; simp only [Fin.lt_def] at *; omega)

theorem neg_ext (m : QL.InertMiddleCoordinates n r → Q.x.K) : ext' n r (-m) = -(ext' n r m) := by
  funext p
  simp only [ext', Pi.neg_apply]
  split_ifs <;> simp

theorem Pinv_mul_yU1_eq_cm (m : QL.InertMiddleCoordinates n r → Q.x.K) :
    MiddleUnipotentInverse Q n r m * Q.splitLocalYElement n r m 0 = ArtinGaloisProofs.CayleyHaarScaling.cm (ext' n r m) := by
  rw [MiddleUnipotentInverse, splitLocalYElement_zero_eq_unitUpperTriangular, splitLocalYElement_zero_eq_unitUpperTriangular, neg_ext]

theorem y_at (a : QL.InertMiddleCoordinates n r → Q.x.K) (b : QL.OffBlockIndex n r → Q.x.K) (p : QL.OffBlockIndex n r) : Q.splitLocalYElement n r a b p.1.1 p.1.2 = b p := by
  obtain ⟨⟨i, j⟩, h1, h2, h3, h4⟩ := p
  simp only [QS.splitLocalYElement, Matrix.of_apply]
  rw [if_neg (ne_of_lt h1), dif_pos ⟨h1, h2, h3⟩, dif_neg h4]

theorem outer_dep (m : QL.InertMiddleCoordinates n r → Q.x.K) (f f' : QL.OffBlockIndex n r → Q.x.K) (p : QL.OffBlockIndex n r)
    (hf : ∀ q : QL.OffBlockIndex n r, p.1.1.val < q.1.1.val → f q = f' q) :
    (MiddleUnipotentInverse Q n r m * Q.splitLocalYElement n r 0 f) p.1.1 p.1.2 - f p = (MiddleUnipotentInverse Q n r m * Q.splitLocalYElement n r 0 f') p.1.1 p.1.2 - f' p := by
  simp only [Matrix.mul_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1.1), ← Finset.add_sum_erase _ _ (Finset.mem_univ p.1.1),
    y_at Q n r 0 f p, y_at Q n r 0 f' p, Pinv_apply_of_not_middle Q n r m _ _ (by omega), if_pos rfl, one_mul, one_mul,
    add_sub_cancel_left, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases h0 : MiddleUnipotentInverse Q n r m p.1.1 x = 0
  · rw [h0, zero_mul, zero_mul]
  · rcases eq_or_middle_of_Pinv_ne_zero Q n r m _ x h0 with h | h
    · exact absurd h (Finset.ne_of_mem_erase hx)
    · rw [y_f Q n r 0 f f' x p.1.2 (fun hh => hf _ h.2.1)]

abbrev SplitCoordinateIndex : Type := (QL.InertMiddleCoordinates n r ⊕ QL.OffBlockIndex n r) ⊕ QL.OffBlockIndex n r

def rk (q : SplitCoordinateIndex n r) : ℕ := match q with
  | .inl (.inl p) => p.1.2.val - p.1.1.val
  | .inl (.inr p) => n + (n - p.1.1.val)
  | .inr p => n + (n - p.1.1.val)

def mY {K : Type} (y : SplitCoordinateIndex n r → K) : QL.InertMiddleCoordinates n r → K := fun p => y (.inl (.inl p))
def firstShearCoordinates {K : Type} (y : SplitCoordinateIndex n r → K) : QL.OffBlockIndex n r → K := fun p => y (.inl (.inr p))
def secondShearCoordinates {K : Type} (y : SplitCoordinateIndex n r → K) : QL.OffBlockIndex n r → K := fun p => y (.inr p)

def fc (q : SplitCoordinateIndex n r) (y : SplitCoordinateIndex n r → Q.x.K) : Q.x.K := match q with
  | .inl (.inl p) => ArtinGaloisProofs.CayleyHaarScaling.cm (ext' n r (mY n r y)) p.1.1 p.1.2 / 2 - y (.inl (.inl p))
  | .inl (.inr p) => (MiddleUnipotentInverse Q n r (mY n r y) * Q.splitLocalYElement n r 0 (firstShearCoordinates n r y)) p.1.1 p.1.2 - y (.inl (.inr p))
  | .inr p => (MiddleUnipotentInverse Q n r (mY n r y) * Q.splitLocalYElement n r 0 (secondShearCoordinates n r y)) p.1.1 p.1.2 - y (.inr p)

theorem shear_eq_of_eq_on_lower_rank : ∀ q y y', (∀ q', rk n r q' < rk n r q → y q' = y' q') → fc Q n r q y = fc Q n r q y' := by
  intro q y y' hy
  rcases q with (p | p) | p
  · have e1 : ∀ z : SplitCoordinateIndex n r → Q.x.K, ext' n r (mY n r z) ⟨p.1, p.2.1⟩ = z (.inl (.inl p)) := fun z => by
      simp only [ext', mY]; rw [dif_pos p.2.2]
    have := ArtinGaloisProofs.CayleyHaarScaling.cm_shear (ext' n r (mY n r y)) (ext' n r (mY n r y')) ⟨p.1, p.2.1⟩ (fun q hq => by
      simp only [ext', mY]
      split_ifs with h
      · exact hy _ (by simp only [rk]; simp only [ArtinGaloisProofs.CayleyHaarScaling.gap] at hq; exact hq)
      · rfl)
    rw [e1, e1] at this
    simp only [fc]
    have h2 : (2 : Q.x.K) ≠ 0 := two_ne_zero
    field_simp
    linear_combination this
  · have hm : mY n r y = mY n r y' := funext fun q => hy _ (by
      have := q.1.2.isLt; have := p.1.1.isLt; simp only [rk]; omega)
    simp only [fc]
    rw [hm]
    exact outer_dep Q n r _ _ _ p (fun q hq => hy _ (by have := q.1.1.isLt; simp only [rk]; omega))
  · have hm : mY n r y = mY n r y' := funext fun q => hy _ (by
      have := q.1.2.isLt; have := p.1.1.isLt; simp only [rk]; omega)
    simp only [fc]
    rw [hm]
    exact outer_dep Q n r _ _ _ p (fun q hq => hy _ (by have := q.1.1.isLt; simp only [rk]; omega))

theorem y_cont {X : Type} [TopologicalSpace X] (a : X → QL.InertMiddleCoordinates n r → Q.x.K) (b : X → QL.OffBlockIndex n r → Q.x.K)
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x => Q.splitLocalYElement n r (a x) (b x) := by
  refine continuous_matrix fun i j => ?_
  simp only [QS.splitLocalYElement, Matrix.of_apply]
  split_ifs
  · exact continuous_const
  · exact (continuous_apply _).comp ha
  · exact (continuous_apply _).comp hb
  · exact continuous_const

theorem Pinv_eq_adjugate (m : QL.InertMiddleCoordinates n r → Q.x.K) : MiddleUnipotentInverse Q n r m = (Q.splitLocalYElement n r (-m) 0).adjugate := by
  rw [MiddleUnipotentInverse, Matrix.inv_def, det_y, Ring.inverse_one, one_smul]

theorem continuous_shearCoordinate (q : SplitCoordinateIndex n r) : Continuous (fc Q n r q) := by
  have cmY : Continuous (mY (K := Q.x.K) n r) := continuous_pi fun p => continuous_apply _
  have cf1 : Continuous (firstShearCoordinates (K := Q.x.K) n r) := continuous_pi fun p => continuous_apply _
  have cf2 : Continuous (secondShearCoordinates (K := Q.x.K) n r) := continuous_pi fun p => continuous_apply _
  have cPi : Continuous fun y : SplitCoordinateIndex n r → Q.x.K => MiddleUnipotentInverse Q n r (mY n r y) := by
    simp only [Pinv_eq_adjugate]
    exact (y_cont Q n r _ _ cmY.neg continuous_const).matrix_adjugate
  rcases q with (p | p) | p
  · have ce : Continuous fun y : SplitCoordinateIndex n r → Q.x.K => ext' n r (mY n r y) := continuous_pi fun q => by
      simp only [ext', mY]
      split_ifs
      · exact continuous_apply _
      · exact continuous_const
    exact ((ArtinGaloisProofs.CayleyHaarScaling.cm_cont p.1.1 p.1.2).comp ce).div_const 2 |>.sub (continuous_apply _)
  · exact ((cPi.matrix_mul (y_cont Q n r _ _ continuous_const cf1)).matrix_elem p.1.1 p.1.2).sub (continuous_apply _)
  · exact ((cPi.matrix_mul (y_cont Q n r _ _ continuous_const cf2)).matrix_elem p.1.1 p.1.2).sub (continuous_apply _)

def eF (y : SplitCoordinateIndex n r → Q.x.K) : SplitUnipotentCoordinates₂ Q n r := ((mY n r y, firstShearCoordinates n r y), secondShearCoordinates n r y)

def scF (z : SplitUnipotentCoordinates₂ Q n r) : SplitUnipotentCoordinates₂ Q n r := ((fun p => 2 * z.1.1 p, z.1.2), z.2)

theorem coordinateChange_eq_scaling_shear (y : SplitCoordinateIndex n r → Q.x.K) :
    Tm Q n r (eF Q n r y) = scF Q n r (eF Q n r (ArtinGaloisProofs.CayleyHaarScaling.sh (rk n r) (fc Q n r) (3 * n) y)) := by
  refine Prod.ext (Prod.ext (funext fun p => ?_) (funext fun p => ?_)) (funext fun p => ?_)
  · have : p.1.2.val - p.1.1.val < 3 * n := by have := p.1.2.isLt; omega
    simp only [Tm, eF, scF, mY, firstShearCoordinates, ArtinGaloisProofs.CayleyHaarScaling.sh, rk, fc, if_pos this, add_sub_cancel]
    refine (middleUnipotentInverse_mul_apply_middle Q n r _ _ _ _ _ p.2.2.1 p.2.2.2).trans ?_
    simp only [Pinv_mul_yU1_eq_cm]
    have h2 : (2 : Q.x.K) ≠ 0 := two_ne_zero
    field_simp
  · have : n + (n - p.1.1.val) < 3 * n := by have := p.1.1.isLt; omega
    simp only [Tm, eF, scF, mY, firstShearCoordinates, ArtinGaloisProofs.CayleyHaarScaling.sh, rk, fc, if_pos this, add_sub_cancel]
    exact middleUnipotentInverse_mul_apply_outer Q n r _ _ _ _ _ p.2.2.2.2
  · have : n + (n - p.1.1.val) < 3 * n := by have := p.1.1.isLt; omega
    simp only [Tm, eF, scF, mY, secondShearCoordinates, ArtinGaloisProofs.CayleyHaarScaling.sh, rk, fc, if_pos this, add_sub_cancel]
    exact middleUnipotentInverse_mul_apply_outer Q n r _ _ _ _ _ p.2.2.2.2

end ArtinGaloisProofs.SplitUnipotentCoordinates
