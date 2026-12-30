import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.IwasawaHaarMeasure
import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.CompanionMatrix
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.z6swap
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {n : ℕ}

instance locallyCompactSpace_unipotentGroup : LocallyCompactSpace (WhittakerFunctionals.UpperUnipotentGroup n x.v) := locallyCompactSpace_closed_subgroup isClosed_unitriangularGroup

abbrev nu (x : LocalCorrespondence.LF) (n : ℕ) : Measure (WhittakerFunctionals.UpperUnipotentGroup n x.v) := haarAny (WhittakerFunctionals.UpperUnipotentGroup n x.v)

instance nu_right : (nu x n).IsMulRightInvariant := haar_right_uni isClosed_unitriangularGroup (fun _ h => h) _

def UnipotentConjIntegralSet (x : LocalCorrespondence.LF) (n : ℕ) (a : Fin n → ℤ) : Set (WhittakerFunctionals.UpperUnipotentGroup n x.v) :=
  {u | (tμ n x.v a)⁻¹ * u.1 * tμ n x.v a ∈ IntegralGLSubgroup x.v (Fin n)}

theorem isOpen_Na (a : Fin n → ℤ) : IsOpen (UnipotentConjIntegralSet x n a) :=
  integralGLSubgroup_open.preimage (((continuous_const.mul continuous_subtype_val).mul continuous_const))

theorem one_mem_Na (a : Fin n → ℤ) : (1 : WhittakerFunctionals.UpperUnipotentGroup n x.v) ∈ UnipotentConjIntegralSet x n a := by
  show (tμ n x.v a)⁻¹ * 1 * tμ n x.v a ∈ IntegralGLSubgroup x.v (Fin n)
  rw [mul_one, inv_mul_cancel]; exact one_mem _

theorem isCompact_Na (a : Fin n → ℤ) : IsCompact (UnipotentConjIntegralSet x n a) := by
  have e : (Subtype.val : WhittakerFunctionals.UpperUnipotentGroup n x.v → GL (Fin n) x.K) ⁻¹'
      ((fun k => tμ n x.v a * k * (tμ n x.v a)⁻¹) '' (IntegralGLSubgroup x.v (Fin n) : Set (GL (Fin n) x.K))) = UnipotentConjIntegralSet x n a := by
    ext u
    simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe, UnipotentConjIntegralSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk, e⟩
      rw [← e]; convert hk using 1; group
    · intro h
      exact ⟨_, h, by group⟩
  rw [← e]
  exact (isClosed_unitriangularGroup (ι := Fin n) (A := x.K)).isClosedEmbedding_subtypeVal.isCompact_preimage
    (integralGLSubgroup_compact.image (by fun_prop))

theorem nu_Na_ne_zero (a : Fin n → ℤ) : nu x n (UnipotentConjIntegralSet x n a) ≠ 0 :=
  (isOpen_Na a).measure_ne_zero _ ⟨1, one_mem_Na a⟩

theorem nu_Na_ne_top (a : Fin n → ℤ) : nu x n (UnipotentConjIntegralSet x n a) ≠ ⊤ :=
  (isCompact_Na a).measure_lt_top.ne

def UniformizerIntegralCoset (x : LocalCorrespondence.LF) (n : ℕ) (a : Fin n → ℤ) : Set (GL (Fin n) x.K) := {g | (tμ n x.v a)⁻¹ * g ∈ IntegralGLSubgroup x.v (Fin n)}

theorem Sa_meas (a : Fin n → ℤ) : MeasurableSet (UniformizerIntegralCoset x n a) :=
  (integralGLSubgroup_open.preimage (continuous_const.mul continuous_id)).measurableSet

def chi (x : LocalCorrespondence.LF) (n : ℕ) (g : GL (Fin n) x.K) : ℝ≥0∞ :=
  ∑' a, (nu x n (UnipotentConjIntegralSet x n a))⁻¹ * (UniformizerIntegralCoset x n a).indicator 1 g

theorem chi_meas : Measurable (chi x n) :=
  Measurable.ennreal_tsum fun a => measurable_const.mul (measurable_one.indicator (Sa_meas a))

theorem chi_int (g : GL (Fin n) x.K) : ∫⁻ u, chi x n (u.1 * g) ∂nu x n = 1 := by
  obtain ⟨u0, b, k0, hk0, hu0, rfl⟩ := iwasawa_GL g
  have hm : ∀ a, Measurable fun u : WhittakerFunctionals.UpperUnipotentGroup n x.v => (UniformizerIntegralCoset x n a).indicator 1 (u.1 * (u0 * tμ n x.v b * k0)) :=
    fun a => ((measurable_one (β := GL (Fin n) x.K) (α := ℝ≥0∞)).indicator (Sa_meas a)).comp
      (continuous_subtype_val.mul continuous_const).measurable
  simp only [chi]
  rw [lintegral_tsum fun a => ((hm a).const_mul _).aemeasurable]
  simp only [lintegral_const_mul _ (hm _)]
  have key : ∀ a, ∫⁻ u : WhittakerFunctionals.UpperUnipotentGroup n x.v, (UniformizerIntegralCoset x n a).indicator 1 (u.1 * (u0 * tμ n x.v b * k0)) ∂nu x n =
      if a = b then nu x n (UnipotentConjIntegralSet x n a) else 0 := by
    intro a
    have e1 : (fun u : WhittakerFunctionals.UpperUnipotentGroup n x.v => (UniformizerIntegralCoset x n a).indicator (1 : GL (Fin n) x.K → ℝ≥0∞) (u.1 * (u0 * tμ n x.v b * k0))) =
        ((fun u : WhittakerFunctionals.UpperUnipotentGroup n x.v => u.1 * (u0 * tμ n x.v b * k0)) ⁻¹' UniformizerIntegralCoset x n a).indicator 1 := by
      funext u; exact (Set.indicator_comp_right (g := (1 : GL (Fin n) x.K → ℝ≥0∞)) (fun u : WhittakerFunctionals.UpperUnipotentGroup n x.v => u.1 * (u0 * tμ n x.v b * k0)) (x := u)).symm
    have hs : MeasurableSet ((fun u : WhittakerFunctionals.UpperUnipotentGroup n x.v => u.1 * (u0 * tμ n x.v b * k0)) ⁻¹' UniformizerIntegralCoset x n a) :=
      (Sa_meas a).preimage (measurable_subtype_coe.mul_const _)
    rw [e1, lintegral_indicator_one hs]
    split_ifs with hab
    · subst hab
      have e2 : ((fun u : WhittakerFunctionals.UpperUnipotentGroup n x.v => u.1 * (u0 * tμ n x.v a * k0)) ⁻¹' UniformizerIntegralCoset x n a) =
          (fun u : WhittakerFunctionals.UpperUnipotentGroup n x.v => u * ⟨u0, hu0⟩) ⁻¹' UnipotentConjIntegralSet x n a := by
        ext u
        simp only [Set.mem_preimage, UniformizerIntegralCoset, UnipotentConjIntegralSet, Set.mem_ofPred_eq, Subgroup.coe_mul]
        have : (tμ n x.v a)⁻¹ * (u.1 * (u0 * tμ n x.v a * k0)) = ((tμ n x.v a)⁻¹ * (u.1 * u0) * tμ n x.v a) * k0 := by
          group
        rw [this, Subgroup.mul_mem_cancel_right _ hk0]
      rw [e2, measure_preimage_mul_right]
    · rw [measure_eq_zero_iff_ae_notMem]
      refine Eventually.of_forall fun u hu => hab ?_
      simp only [Set.mem_preimage, UniformizerIntegralCoset, Set.mem_ofPred_eq] at hu
      have e3 : (u.1 * u0) * tμ n x.v b * k0 = 1 * tμ n x.v a * ((tμ n x.v a)⁻¹ * (u.1 * (u0 * tμ n x.v b * k0))) := by
        group
      exact (iwasawa_unique (UniT.mul u.2 hu0) UniT.one hk0 hu e3).symm
  simp only [key, mul_ite, mul_zero]
  rw [tsum_eq_single b fun a h => if_neg h, if_pos rfl, ENNReal.inv_mul_cancel (nu_Na_ne_zero b) (nu_Na_ne_top b)]

end ArtinGaloisProofs.z6swap
