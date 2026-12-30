import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.Slices

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {ι : Type} [Fintype ι]

def uu (x : Mx n 𝕜) : GL (Fin n) 𝕜 := if h : IsUnit (of x) then h.unit else 1
theorem matrix_unit_eq_unit (x : Mx n 𝕜) (h : IsUnit (of x)) : uu x = h.unit := dif_pos h
theorem extend_zero_eq_ite_isUnit (F : GL (Fin n) 𝕜 → ℂ) (x : Mx n 𝕜) : ex0 F x = if IsUnit (of x) then F (uu x) else 0 := by
  unfold ex0
  by_cases h : IsUnit (of x)
  · rw [dif_pos h, if_pos h, matrix_unit_eq_unit x h]
  · rw [dif_neg h, if_neg h]
theorem continuousOn_uu : ContinuousOn (uu : Mx n 𝕜 → GL (Fin n) 𝕜) {x | IsUnit (of x)} := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert GeneralLinearForms.GodementJacquet.ZetaIntegrability.cont_unit (K := 𝕜) (n := n) using 1
  funext y; exact matrix_unit_eq_unit y.1 y.2
theorem open_u : IsOpen {x : Mx n 𝕜 | IsUnit (of x)} := by
  have : {x : Mx n 𝕜 | IsUnit (of x)} = {x | (of x).det ≠ 0} := by
    ext x; simp only [Set.mem_ofPred_eq, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [this]
  exact isOpen_ne_fun GeneralLinearForms.GodementJacquet.ZetaIntegrability.cont_det continuous_const

def MM (m : (ι → GL (Fin n) 𝕜) → ℂ) (T : Finset ι) (X : ι → Mx n 𝕜) : ℂ :=
  if ∀ i, IsUnit (of (X i)) then m (fun i => if i ∈ T then (uu (X i))⁻¹ else uu (X i)) else 0

theorem measurable_MM [MeasurableSpace 𝕜] [BorelSpace 𝕜] (m : (ι → GL (Fin n) 𝕜) → ℂ) (hm : Continuous m) (T : Finset ι) :
    Measurable (MM m T) := by
  let U : Set (ι → Mx n 𝕜) := {X | ∀ i, IsUnit (of (X i))}
  have hU : IsOpen U := by
    have : U = ⋂ i, (fun X : ι → Mx n 𝕜 => X i) ⁻¹' {x | IsUnit (of x)} := by ext X; simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun i => open_u.preimage (continuous_apply i)
  have hc : ContinuousOn (fun X : ι → Mx n 𝕜 => m (fun i => if i ∈ T then (uu (X i))⁻¹ else uu (X i))) U := by
    refine hm.comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    have h1 : ContinuousOn (fun X : ι → Mx n 𝕜 => uu (X i)) U :=
      continuousOn_uu.comp (continuous_apply i).continuousOn fun X hX => hX i
    by_cases hi : i ∈ T
    · simp only [hi, if_true]; exact h1.inv
    · simp only [hi, if_false]; exact h1
  have := hc.measurable_piecewise (g := fun _ => (0 : ℂ)) continuousOn_const hU.measurableSet
  convert this using 1
  funext X
  by_cases hX : X ∈ U
  · rw [Set.piecewise_eq_of_mem _ _ _ hX]; exact if_pos hX
  · rw [Set.piecewise_eq_of_notMem _ _ _ hX]; exact if_neg hX

def PlaceByPlaceIntegrand (m : (ι → GL (Fin n) 𝕜) → ℂ) (aL aR : ι → Mx n 𝕜 → ℂ) (T : Finset ι) (X : ι → Mx n 𝕜) : ℂ :=
  (∏ i, (if i ∈ T then aR i else aL i) (X i)) * MM m T X

def gg (T : Finset ι) (i : ι) (X : ι → Mx n 𝕜) : ι → GL (Fin n) 𝕜 :=
  fun j => if j = i then 1 else if j ∈ T then (uu (X j))⁻¹ else uu (X j)

theorem MM_update_eq_ex0 (m : (ι → GL (Fin n) 𝕜) → ℂ) (T : Finset ι) (i : ι) (hi : i ∉ T) (X : ι → Mx n 𝕜)
    (hX : ∀ j, j ≠ i → IsUnit (of (X j))) (t : Mx n 𝕜) :
    MM m T (Function.update X i t) = ex0 (fun y => m (gg T i X * MonoidHom.mulSingle (fun _ : ι => GL (Fin n) 𝕜) i y)) t ∧
    MM m (insert i T) (Function.update X i t) = ex0 (fun y => m (gg T i X * MonoidHom.mulSingle (fun _ : ι => GL (Fin n) 𝕜) i y⁻¹)) t := by
  by_cases ht : IsUnit (of t)
  · have hall : ∀ j, IsUnit (of (Function.update X i t j)) := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa using ht
      · rw [Function.update_of_ne hj]; exact hX j hj
    constructor
    · rw [MM, if_pos hall, extend_zero_eq_ite_isUnit, if_pos ht]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp [gg, hi]
      · simp [gg, hj]
    · rw [MM, if_pos hall, extend_zero_eq_ite_isUnit, if_pos ht]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp [gg]
      · simp [gg, hj]
  · have hn : ¬ ∀ j, IsUnit (of (Function.update X i t j)) := fun h => ht (by simpa using h i)
    constructor <;> rw [MM, if_neg hn, extend_zero_eq_ite_isUnit, if_neg ht]

theorem MM_update_eq_zero (m : (ι → GL (Fin n) 𝕜) → ℂ) (T : Finset ι) (i : ι) (X : ι → Mx n 𝕜)
    (hX : ¬ ∀ j, j ≠ i → IsUnit (of (X j))) (t : Mx n 𝕜) : MM m T (Function.update X i t) = 0 := by
  rw [MM, if_neg]
  intro h
  exact hX fun j hj => by simpa [Function.update_of_ne hj] using h j

section
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ν : Measure (Mx n 𝕜)) [SigmaFinite ν] (m : (ι → GL (Fin n) 𝕜) → ℂ) (hm : Continuous m)
  (C : ℝ) (hC : ∀ x, ‖m x‖ ≤ C) (aL aR : ι → Mx n 𝕜 → ℂ) (hL : ∀ i, Integrable (aL i) ν) (hR : ∀ i, Integrable (aR i) ν)
include hm hC hL hR

theorem integrable_placeByPlaceIntegrand (T : Finset ι) : Integrable (PlaceByPlaceIntegrand m aL aR T) (Measure.pi fun _ => ν) := by
  have h1 : Integrable (fun X : ι → Mx n 𝕜 => ∏ i, (if i ∈ T then aR i else aL i) (X i)) (Measure.pi fun _ => ν) :=
    Integrable.fintype_prod fun i => by by_cases hi : i ∈ T <;> simp only [hi, if_true, if_false] <;> [exact hR i; exact hL i]
  refine (h1.norm.mul_const C).mono' (h1.aestronglyMeasurable.mul (measurable_MM m hm T).aestronglyMeasurable)
    (Eventually.of_forall fun X => ?_)
  unfold PlaceByPlaceIntegrand
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  unfold MM
  split_ifs
  · exact hC _
  · rw [norm_zero]; exact (norm_nonneg _).trans (hC 1)

theorem step (T : Finset ι) (i : ι) (hi : i ∉ T) (cL cR : ℂ)
    (hloc : ∀ g, cL * ∫ t, aL i t * ex0 (fun y => m (g * MonoidHom.mulSingle (fun _ : ι => GL (Fin n) 𝕜) i y)) t ∂ν =
      cR * ∫ t, aR i t * ex0 (fun y => m (g * MonoidHom.mulSingle (fun _ : ι => GL (Fin n) 𝕜) i y⁻¹)) t ∂ν) :
    cL * ∫ X, PlaceByPlaceIntegrand m aL aR T X ∂(Measure.pi fun _ => ν) = cR * ∫ X, PlaceByPlaceIntegrand m aL aR (insert i T) X ∂(Measure.pi fun _ => ν) := by
  have : Inhabited (Mx n 𝕜) := ⟨0⟩
  refine slice ν i _ _ (integrable_placeByPlaceIntegrand ν m hm C hC aL aR hL hR T) (integrable_placeByPlaceIntegrand ν m hm C hC aL aR hL hR _) cL cR fun X => ?_
  set κ := ∏ j ∈ Finset.univ.erase i, (if j ∈ T then aR j else aL j) (X j) with hκ
  have e1 : ∀ t, PlaceByPlaceIntegrand m aL aR T (Function.update X i t) = κ * (aL i t * MM m T (Function.update X i t)) := by
    intro t
    unfold PlaceByPlaceIntegrand
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have : ∏ j ∈ Finset.univ.erase i, (if j ∈ T then aR j else aL j) (Function.update X i t j) = κ :=
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this]
    simp only [Function.update_self, if_neg hi]
    ring
  have e2 : ∀ t, PlaceByPlaceIntegrand m aL aR (insert i T) (Function.update X i t) = κ * (aR i t * MM m (insert i T) (Function.update X i t)) := by
    intro t
    unfold PlaceByPlaceIntegrand
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have : ∏ j ∈ Finset.univ.erase i, (if j ∈ insert i T then aR j else aL j) (Function.update X i t j) = κ :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp only [Finset.mem_insert, Finset.ne_of_mem_erase hj, false_or]
    rw [this]
    simp only [Function.update_self, Finset.mem_insert_self, if_true]
    ring
  simp_rw [e1, e2, integral_const_mul]
  by_cases hX : ∀ j, j ≠ i → IsUnit (of (X j))
  · simp_rw [(MM_update_eq_ex0 m T i hi X hX _).1, (MM_update_eq_ex0 m T i hi X hX _).2]
    linear_combination κ * hloc (gg T i X)
  · simp_rw [MM_update_eq_zero m _ i X hX]
    simp

theorem turn (cL cR : ι → ℂ)
    (hloc : ∀ i g, cL i * ∫ t, aL i t * ex0 (fun y => m (g * MonoidHom.mulSingle (fun _ : ι => GL (Fin n) 𝕜) i y)) t ∂ν =
      cR i * ∫ t, aR i t * ex0 (fun y => m (g * MonoidHom.mulSingle (fun _ : ι => GL (Fin n) 𝕜) i y⁻¹)) t ∂ν) :
    (∏ i, cL i) * ∫ X, PlaceByPlaceIntegrand m aL aR ∅ X ∂(Measure.pi fun _ => ν) = (∏ i, cR i) * ∫ X, PlaceByPlaceIntegrand m aL aR Finset.univ X ∂(Measure.pi fun _ => ν) := by
  have : ∀ T : Finset ι, (∏ i ∈ T, cL i) * ∫ X, PlaceByPlaceIntegrand m aL aR ∅ X ∂(Measure.pi fun _ => ν) =
      (∏ i ∈ T, cR i) * ∫ X, PlaceByPlaceIntegrand m aL aR T X ∂(Measure.pi fun _ => ν) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have s := step ν m hm C hC aL aR hL hR T i hi (cL i) (cR i) (hloc i)
      linear_combination (cL i) * ih + (∏ i ∈ T, cR i) * s
  exact this Finset.univ
end

end GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation
