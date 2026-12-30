import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SupercuspidalFixedPlace
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {n : ℕ}

def nM (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) : Matrix (Fin n) (Fin n) x.K := of fun i j =>
  if h : i < j then b ⟨(i, j), h⟩ else 0
theorem det_one_add_strictUpper₂ (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) : (1 + nM b).det = 1 := by
  rw [det_of_isUpperTriangular (M := 1 + nM b) fun i j (h : j < i) => by
    simp [nM, one_apply_ne h.ne', not_lt.2 h.le]]
  exact Finset.prod_eq_one fun i _ => by simp [nM]
def uM (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) : x.G n := GeneralLinearGroup.mkOfDetNeZero (1 + nM b) (by simp [det_one_add_strictUpper₂])
theorem unipotentChart_val₂ (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) : (uM b).val = 1 + nM b := rfl
theorem uniT_uM (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) : UniT (uM b) := fun i j h => by
  rw [unipotentChart_val₂, Matrix.add_apply]; simp [nM, not_lt.2 h]
def co (M : Matrix (Fin n) (Fin n) x.K) : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K := fun p => M p.1.1 p.1.2
theorem coords_unipotentChart (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) : co (uM b).val = b := funext fun p => by
  simp [co, unipotentChart_val₂, nM, one_apply_ne p.2.ne, p.2]
theorem unipotentChart_coords {u : x.G n} (h : UniT u) : uM (co u.val) = u := Units.ext <| Matrix.ext fun i j => by
  rw [unipotentChart_val₂, Matrix.add_apply]
  rcases lt_or_ge i j with l | l
  · simp [nM, co, l, one_apply_ne l.ne]
  · simp [nM, not_lt.2 l, h i j l]

theorem continuous_unipotentChart : Continuous (uM (x := x) (n := n)) := by
  have hn : Continuous (nM (x := x) (n := n)) := continuous_matrix fun i j => by
    unfold nM; simp only [of_apply]; split_ifs <;> fun_prop
  refine Units.continuous_iff.2 ⟨continuous_const.add hn, ?_⟩
  have e : (fun b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K => ((uM b)⁻¹).val) = fun b => (1 + nM b).adjugate := funext fun b => by
    rw [GeneralLinearGroup.coe_inv, unipotentChart_val₂, Matrix.inv_def, det_one_add_strictUpper₂]; simp
  exact e ▸ (continuous_const.add hn).matrix_adjugate

def lT (u : x.G n) (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K := co (u.val * nM b)
theorem co_mul (u : x.G n) (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) : co (u * uM b).val = co u.val + lT u b := by
  funext p; simp [co, lT, unipotentChart_val₂, mul_add]
theorem uM_co_add_lT_eq_mul {u : x.G n} (h : UniT u) (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) : uM (co u.val + lT u b) = u * uM b := by
  rw [← co_mul, unipotentChart_coords (UniT.mul h (uniT_uM b))]

def unipotentChartLeftMulAddEquiv {u : x.G n} (h : UniT u) : (ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) ≃+ (ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) where
  toFun := lT u
  invFun := lT u⁻¹
  left_inv b := by
    have e := co_mul u⁻¹ (co u.val + lT u b)
    rw [uM_co_add_lT_eq_mul h, inv_mul_cancel_left, coords_unipotentChart] at e
    have a : ∀ c d, lT u⁻¹ (c + d) = lT u⁻¹ c + lT u⁻¹ d := fun c d => by
      funext p; simp [lT, co, show nM (c + d) = nM c + nM d from Matrix.ext fun i j => by
        by_cases l : i < j <;> simp [nM, l], mul_add]
    have z := co_mul u⁻¹ (co u.val)
    rw [unipotentChart_coords h, inv_mul_cancel] at z
    rw [a, ← add_assoc, ← z] at e
    rw [show co (1 : x.G n).val = 0 from funext fun p => by simp [co, one_apply_ne p.2.ne], zero_add] at e
    exact e.symm
  right_inv b := by
    have e := co_mul u (co (u⁻¹).val + lT u⁻¹ b)
    rw [uM_co_add_lT_eq_mul (UniT.inv h), mul_inv_cancel_left, coords_unipotentChart] at e
    have a : ∀ c d, lT u (c + d) = lT u c + lT u d := fun c d => by
      funext p; simp [lT, co, show nM (c + d) = nM c + nM d from Matrix.ext fun i j => by
        by_cases l : i < j <;> simp [nM, l], mul_add]
    have z := co_mul u (co (u⁻¹).val)
    rw [unipotentChart_coords (UniT.inv h), mul_inv_cancel] at z
    rw [a, ← add_assoc, ← z] at e
    rw [show co (1 : x.G n).val = 0 from funext fun p => by simp [co, one_apply_ne p.2.ne], zero_add] at e
    exact e.symm
  map_add' c d := by
    funext p; simp [lT, co, show nM (c + d) = nM c + nM d from Matrix.ext fun i j => by
        by_cases l : i < j <;> simp [nM, l], mul_add]
theorem continuous_leftTranslate (u : x.G n) : Continuous (lT u) := continuous_pi fun p => by
  unfold lT co nM
  simp only [Matrix.mul_apply, of_apply]
  refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
  split_ifs <;> fun_prop

def box (R : ℝ) : Set (ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) := {b | ∀ p, ‖b p‖ ≤ R ^ (p.1.2.val - p.1.1.val)}
theorem leftTranslate_mem_box {u : x.G n} (h : UniT u) {R : ℝ} (R1 : 1 ≤ R) (hu : ∀ i j, ‖u.val i j‖ ≤ R)
    {b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K} (hb : b ∈ box R) : lT u b ∈ box R := fun p => by
  obtain ⟨⟨i, j⟩, l⟩ := p
  have l' : i.val < j.val := l
  refine norm_sum_le_of_le_local _ _ (pow_nonneg (zero_le_one.trans R1) _) fun k _ => ?_
  show ‖u.val i k * nM b k j‖ ≤ _
  by_cases lk : k < j
  · have := hb ⟨(k, j), lk⟩
    rcases lt_trichotomy k i with a | rfl | a
    · rw [h i k a.le, one_apply_ne a.ne']; simpa using pow_nonneg (zero_le_one.trans R1) _
    · rw [h k k le_rfl, one_apply_eq, one_mul]; simpa [nM, lk] using this
    · rw [norm_mul]
      refine (mul_le_mul (hu i k) (show ‖nM b k j‖ ≤ R ^ (j.val - k.val) by simpa [nM, lk] using this)
        (norm_nonneg _) (zero_le_one.trans R1)).trans ?_
      rw [← pow_succ']
      have a' : i.val < k.val := a
      have lk' : k.val < j.val := lk
      exact pow_le_pow_right₀ R1 (show j.val - k.val + 1 ≤ j.val - i.val by omega)
  · simpa [nM, lk] using pow_nonneg (zero_le_one.trans R1) _

theorem map_leftTranslate_pi (D : LocalCorrespondence.Ms x) {u : x.G n} (h : UniT u) :
    (Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx).map (lT u) = Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx := by
  have := D.haar
  let μ : Measure (ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) := Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx
  let R : ℝ := 1 + ∑ i, ∑ j, (‖u.val i j‖ + ‖(u⁻¹).val i j‖)
  have R1 : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hR : ∀ i j, ‖u.val i j‖ + ‖(u⁻¹).val i j‖ ≤ R := fun i j => by
    have a := Finset.single_le_sum (f := fun j => ‖u.val i j‖ + ‖(u⁻¹).val i j‖) (fun _ _ => by positivity) (Finset.mem_univ j)
    have b := Finset.single_le_sum (f := fun i => ∑ j, (‖u.val i j‖ + ‖(u⁻¹).val i j‖)) (fun _ _ => by positivity) (Finset.mem_univ i)
    simp only [R] at *; linarith
  have p0 : ∀ p : ArtinGalois.EllipticWhittakerLocal.QL.Tri n, 0 < R ^ (p.1.2.val - p.1.1.val) := fun p => pow_pos (zero_lt_one.trans_le R1) _
  have bx : box (x := x) (n := n) R = Set.univ.pi fun p => Metric.closedBall 0 (R ^ (p.1.2.val - p.1.1.val)) := by
    ext b; simp [box]
  have c1 : IsCompact (box (x := x) (n := n) R) := bx ▸ isCompact_univ_pi fun p => isCompact_closedBall _ _
  have c2 : μ (box R) ≠ 0 := by
    rw [bx]
    simp only [μ, Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.2 fun p _ => (Metric.measure_closedBall_pos _ _ (p0 p)).ne'
  have := (unipotentChartLeftMulAddEquiv h).isAddHaarMeasure_map μ (continuous_leftTranslate u) (continuous_leftTranslate u⁻¹)
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, μ.map (lT u) = c • μ := ⟨_, isAddLeftInvariant_eq_smul (μ.map (unipotentChartLeftMulAddEquiv h)) μ⟩
  have pre : lT u ⁻¹' box R = box R := by
    ext b
    refine ⟨fun hb => ?_, fun hb => leftTranslate_mem_box h R1 (fun i j => le_of_add_le_of_nonneg_left (hR i j) (norm_nonneg _)) hb⟩
    have := leftTranslate_mem_box (UniT.inv h) R1 (fun i j => le_of_add_le_of_nonneg_right (hR i j) (norm_nonneg _)) hb
    rwa [show lT u⁻¹ (lT u b) = b from (unipotentChartLeftMulAddEquiv h).left_inv b] at this
  have e := congrArg (fun ν : Measure _ => ν (box R)) hc
  simp only [Measure.map_apply (continuous_leftTranslate u).measurable c1.measurableSet, pre, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul] at e
  have c_one : (c : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj c2 c1.measure_lt_top.ne).1 (by rw [one_mul]; exact e.symm)
  change μ.map (lT u) = μ
  rw [hc, ENNReal.coe_eq_one.1 c_one, one_smul]

theorem co_cont : Continuous fun u : UpperUnipotentGroup n x.v => co (x := x) u.1.val :=
  continuous_pi fun p => (continuous_apply p.1.2).comp ((continuous_apply p.1.1).comp
    ((Units.continuous_val (M := Matrix (Fin n) (Fin n) (Fv x.F x.v))).comp continuous_subtype_val))

theorem continuous_uM_subtype_NU : Continuous fun b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K => (⟨uM b, uniT_uM b⟩ : UpperUnipotentGroup n x.v) :=
  (continuous_unipotentChart (x := x) (n := n)).subtype_mk _

theorem haar_map {X H : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [MeasurableSpace H] [BorelSpace H] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] (e : X ≃ₜ H) [(μ.map e).IsMulLeftInvariant] : (μ.map e).IsHaarMeasure :=
  { toIsFiniteMeasureOnCompacts := IsFiniteMeasureOnCompacts.map μ e
    toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective }

theorem nu_eq (D : LocalCorrespondence.Ms x) (ν : Measure (UpperUnipotentGroup n x.v)) [ν.IsHaarMeasure] : ∃ c : ℝ≥0, c ≠ 0 ∧
    ν = c • (Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx).map fun b => (⟨uM b, uniT_uM b⟩ : UpperUnipotentGroup n x.v) := by
  have := D.haar
  let μ : Measure (ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) := Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx
  let e : (ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) ≃ₜ UpperUnipotentGroup n x.v :=
    { toFun := fun b => ⟨uM b, uniT_uM b⟩
      invFun := fun u => co u.1.val
      left_inv := coords_unipotentChart
      right_inv := fun u => Subtype.ext (unipotentChart_coords u.2)
      continuous_toFun := continuous_uM_subtype_NU
      continuous_invFun := co_cont }
  have := locallyCompactSpace_closed_subgroup (H := UpperUnipotentGroup n x.v) isClosed_unitriangularGroup
  have : SecondCountableTopology (GL (Fin n) (Fv x.F x.v)) := glSecondCountable
  have := secondCountable_subgroup (UpperUnipotentGroup n x.v)
  have hl : (μ.map e).IsMulLeftInvariant := ⟨fun u => by
    rw [Measure.map_map (measurable_const_mul u) e.continuous.measurable]
    have : ((fun z => u * z) ∘ e) = e ∘ (fun b => co u.1.val + b) ∘ lT u.1 :=
      funext fun b => Subtype.ext (uM_co_add_lT_eq_mul u.2 b).symm
    rw [this, ← Measure.map_map e.continuous.measurable
        ((measurable_const_add (co (x := x) u.1.val)).comp (continuous_leftTranslate (x := x) u.1).measurable),
      ← Measure.map_map (measurable_const_add _) (continuous_leftTranslate u.1).measurable, map_leftTranslate_pi D u.2, map_add_left_eq_self]⟩
  have := haar_map μ e
  exact haar_eq_smul ν (μ.map e)

end ArtinGaloisProofs.SupercuspidalFixedPlace
