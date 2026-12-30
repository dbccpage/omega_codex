import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitMeasureSplitting
open MeasureTheory

theorem fubini_integral_haar_prod_eq_const_mul {Z X Y : Type} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [MeasurableSpace Z] [BorelSpace Z]
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] [T2Space Y]
    (μ : Measure Z) [μ.IsAddHaarMeasure] (la : Measure X) [la.IsAddHaarMeasure] (ν : Measure Y) [ν.IsAddHaarMeasure]
    (e : Z ≃ₜ+ X × Y) :
    ∃ c : ℝ, ∀ (F : X → ℂ) (G : Y → ℂ),
      ∫ z, F (e z).1 * G (e z).2 ∂μ = c * ((∫ x, F x ∂la) * ∫ y, G y ∂ν) := by
  have h1 : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  obtain ⟨s, h2⟩ : ∃ s : NNReal, μ.map e = s • la.prod ν :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul (μ.map e) (la.prod ν)⟩
  refine ⟨(s : ℝ), fun F G => ?_⟩
  let em : Z ≃ᵐ X × Y := e.toHomeomorph.toMeasurableEquiv
  have hc : (em : Z → X × Y) = e := rfl
  have h3 := integral_map_equiv (μ := μ) em (fun p : X × Y => F p.1 * G p.2)
  rw [hc] at h3
  rw [← h3, h2, integral_smul_nnreal_measure, integral_prod_mul]
  simp [NNReal.smul_def]

def splitE {Z X : Type} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    (P : Z →+ X) (s : X →+ Z) (hP : Continuous P) (hs : Continuous s) (hPs : ∀ x, P (s x) = x) :
    Z ≃ₜ+ X × P.ker where
  toFun z := (P z, ⟨z - s (P z), by simp [AddMonoidHom.mem_ker, hPs]⟩)
  invFun p := s p.1 + p.2
  left_inv z := by simp
  right_inv p := by
    have h2 : P (p.2 : Z) = 0 := p.2.2
    ext
    · simp [hPs, h2]
    · simp [hPs, h2]
  map_add' a b := by
    ext
    · simp
    · show a + b - s (P (a + b)) = (a - s (P a)) + (b - s (P b))
      rw [map_add, map_add]; abel
  continuous_toFun := hP.prodMk ((continuous_id.sub (hs.comp hP)).subtype_mk _)
  continuous_invFun := (hs.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)

theorem fubini_integral_haar_split_of_section {Z X : Type} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [MeasurableSpace Z] [BorelSpace Z] [LocallyCompactSpace Z] [SecondCountableTopology Z] [T2Space Z]
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X]
    (μ : Measure Z) [μ.IsAddHaarMeasure] (la : Measure X) [la.IsAddHaarMeasure]
    (P : Z →+ X) (s : X →+ Z) (hP : Continuous P) (hs : Continuous s) (hPs : ∀ x, P (s x) = x) :
    ∃ R : (Z → ℂ) → ℂ, ∀ (F : X → ℂ) (G : Z → ℂ), (∀ z, G z = G (z - s (P z))) →
      ∫ z, F (P z) * G z ∂μ = (∫ x, F x ∂la) * R G := by
  have hcl : IsClosed (P.ker : Set Z) := by
    have : (P.ker : Set Z) = P ⁻¹' {0} := by ext; simp [AddMonoidHom.mem_ker]
    rw [this]; exact isClosed_singleton.preimage hP
  have : LocallyCompactSpace P.ker := hcl.locallyCompactSpace
  have : SecondCountableTopology P.ker := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : T2Space P.ker := inferInstanceAs (T2Space {z : Z // z ∈ P.ker})
  have : BorelSpace P.ker := inferInstanceAs (BorelSpace {z : Z // z ∈ P.ker})
  let e := splitE P s hP hs hPs
  obtain ⟨c, hc⟩ := fubini_integral_haar_prod_eq_const_mul μ la (Measure.addHaar : Measure P.ker) e
  refine ⟨fun G => (c : ℂ) * ∫ y, G (y : Z) ∂(Measure.addHaar : Measure P.ker), fun F G hG => ?_⟩
  have h1 : ∀ z, F (P z) * G z = F (e z).1 * (fun y : P.ker => G (y : Z)) (e z).2 := by
    intro z; rw [hG z]; rfl
  simp_rw [h1]
  rw [hc F (fun y : P.ker => G (y : Z))]; ring
end ArtinGaloisProofs.SplitOrbitMeasureSplitting
