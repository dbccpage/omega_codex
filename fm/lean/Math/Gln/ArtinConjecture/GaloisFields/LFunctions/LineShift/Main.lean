import Gln.ArtinConjecture.GaloisFields.LFunctions.LineShift.ResidueFormula
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourShiftStep
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

lemma ae_ne_const {ι : Type} [Fintype ι] (x : ι) (a : ℝ) : ∀ᵐ t ∂(volume : Measure (ι → ℝ)), t x ≠ a := by
  rw [ae_iff]
  have e : {t : ι → ℝ | ¬ t x ≠ a} = Set.univ.pi (Function.update (fun _ => (Set.univ : Set ℝ)) x {a}) := by
    ext t
    simp only [Set.mem_ofPred_eq, not_not, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h j
      by_cases hj : j = x
      · subst hj; simp [h]
      · simp [hj]
    · intro h
      have := h x
      simpa using this
  rw [e, volume_pi_pi]
  apply Finset.prod_eq_zero (Finset.mem_univ x)
  simp

lemma ae_ne_pair {ι : Type} [Fintype ι] (x y : ι) (hxy : x ≠ y) : ∀ᵐ t ∂(volume : Measure (ι → ℝ)), t x ≠ t y := by
  rw [ae_iff]
  let s : Submodule ℝ (ι → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) x -
    LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) y)
  have e : {t : ι → ℝ | ¬ t x ≠ t y} = (s : Set (ι → ℝ)) := by
    ext t
    simp [s, sub_eq_zero]
  rw [e]
  apply Measure.addHaar_submodule
  intro h
  have : (Pi.single x (1 : ℝ) : ι → ℝ) ∈ s := by rw [h]; trivial
  simp [s, hxy.symm] at this

lemma rng_meas {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (κ : Kind B) : MeasurableSet (rng W c i κ) := by
  cases κ with
  | inl π => exact measurableSet_Icc
  | inr p =>
    obtain ⟨π, π', z⟩ := p
    show MeasurableSet ({t : ℝ | |t| ≤ 3 * W.H c i} ∩ {t : ℝ | |t - z.im| ≤ 3 * W.H c i})
    exact (measurableSet_le continuous_abs.measurable measurable_const).inter
      (measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable measurable_const)

end ArtinGaloisProofs.ContourShiftStep

namespace ArtinGalois.ContourResidueClaims
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGaloisProofs.ContourShiftStep

theorem kLine_holds : OneVariableLineDifference := by
  intro B c W ⟨_, hAx, hT, hRR, hCE⟩
  have hS : ArtinGalois.A6.Symm := hT.2.2.2.2.1
  have hNu := hT.1.2.2.2.2.2.1
  obtain ⟨T1, hz⟩ := exists_partnerZeroData_of_large W c hAx hS hCE
  obtain ⟨T2, hn⟩ := num_exists W c hAx
  refine ⟨1, max T1 T2, one_pos, fun i hi M Φ b m π S mt bb hD => ?_⟩
  obtain ⟨hM, hPhi, hP, hR, hPM, _, hbM⟩ := hD
  obtain ⟨π0, z0, Z⟩ := hz i (le_trans (le_max_left _ _) hi) M hM (π bb.1) hbM
  have F : Fix W c i M π S mt bb π0 z0 := ⟨hAx, hn i (le_trans (le_max_right _ _) hi), hM, hPM, hP, hbM, Z⟩
  have hχ : Differentiable ℂ (W.χ c i) := (hNu B c W hAx i).2.1
  have hmeas : MeasurableSet (Box' W c i π bb) := MeasurableSet.univ_pi fun a => rng_meas W c i _
  have h1 : ∀ᵐ t ∂(volume : Measure (OtherUnmatchedIndex bb → ℝ)), ∀ x y : OtherUnmatchedIndex bb, x ≠ y → t x ≠ t y := by
    rw [ae_all_iff]; intro x; rw [ae_all_iff]; intro y
    by_cases hxy : x = y
    · exact Eventually.of_forall fun t h => absurd hxy h
    · filter_upwards [ae_ne_pair x y hxy] with t ht _ using ht
  have h2 : ∀ᵐ t ∂(volume : Measure (OtherUnmatchedIndex bb → ℝ)), ∀ x : OtherUnmatchedIndex bb,
      t x ≠ z0.im + 3 * W.H c i ∧ t x ≠ z0.im - 3 * W.H c i := by
    rw [ae_all_iff]; intro x
    filter_upwards [ae_ne_const x (z0.im + 3 * W.H c i), ae_ne_const x (z0.im - 3 * W.H c i)] with t ha hb
    exact ⟨ha, hb⟩
  filter_upwards [ae_restrict_mem hmeas, ae_restrict_of_ae h1, ae_restrict_of_ae h2] with t ht g1 g2
  have hext : ∀ x : Fr mt, ∀ hx : x ≠ bb, ArtinGalois.ContourResidueClaims.ext bb t x = t ⟨x, hx⟩ := fun x hx => by
    simp [ArtinGalois.ContourResidueClaims.ext, hx]
  refine line_t W c i π F Φ b hPhi hχ hR hRR t ht ?_ ?_
  · intro x hx x' hx' he
    have hxb := (e1 W c i F t ht x hx).1
    have hxb' := (e1 W c i F t ht x' hx').1
    rw [hext x hxb, hext x' hxb'] at he
    by_contra hne
    exact g1 ⟨x, hxb⟩ ⟨x', hxb'⟩ (fun h => hne (congrArg Subtype.val h)) he
  · intro x hx
    have hxb := (e1 W c i F t ht x hx).1
    rw [hext x hxb]
    obtain ⟨a1, a2⟩ := g2 ⟨x, hxb⟩
    constructor
    · intro h; apply a1; linarith
    · intro h; apply a2; linarith

end ArtinGalois.ContourResidueClaims
