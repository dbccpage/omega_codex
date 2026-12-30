import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.UpperBound

noncomputable section

open Classical

namespace PadicSections.G.GradedSectionSpaces

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree PadicSections.G.DegreeDimensionBounds PadicSections.G.DegreeUpperBoundProof

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

def ScaledSectionValueSpan (T : ThetaVarietyData K Ω) (N : ℕ) (Y : T.M) (c : Ω) : Submodule (k0 K k Ω) Ω :=
  Submodule.span (k0 K k Ω) {a | ∃ f ∈ T.Sec (k0 K k Ω) N 0, a = f Y * c}

theorem scaledSectionValues_eq (T : ThetaVarietyData K Ω) (N : ℕ) (Y : T.M) (c : Ω) :
    ScaledSectionValueSpan (k := k) T N Y c = (SectionValueSpan K k Ω T N Y).map (LinearMap.mulRight (k0 K k Ω) c) := by
  unfold ScaledSectionValueSpan SectionValueSpan
  rw [Submodule.map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨f Y, ⟨f, hf, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩

theorem finrank_scaledSectionValues (T : ThetaVarietyData K Ω) (N : ℕ) (Y : T.M) (c : Ω) (hc : c ≠ 0) :
    Module.finrank (k0 K k Ω) (ScaledSectionValueSpan (k := k) T N Y c) = Module.finrank (k0 K k Ω) (SectionValueSpan K k Ω T N Y) := by
  rw [scaledSectionValues_eq]
  have hinj : Function.Injective (LinearMap.mulRight (k0 K k Ω) c) := by
    intro a b hab
    simp only [LinearMap.mulRight_apply] at hab
    exact mul_right_cancel₀ hc hab
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

theorem scaledSectionValues_finite {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (N : ℕ) (hN : 2 ≤ N) (Y : T.M) (c : Ω) : Module.Finite (k0 K k Ω) (ScaledSectionValueSpan (k := k) T N Y c) := by
  have hC : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hF0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have := (hT.o13.choose_spec (k0 K k Ω) N 0 hC hF0 hN).1
  rw [scaledSectionValues_eq, sectionValues_eq_map_span]
  have := Module.Finite.map (Submodule.span (k0 K k Ω) (T.Sec (k0 K k Ω) N 0))
    (LinearMap.proj (R := k0 K k Ω) (φ := fun _ : T.M => Ω) Y)
  exact Module.Finite.map _ _

theorem scaledSectionValues_mul {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (N N' : ℕ) (hN : 2 ≤ N) (hN' : 2 ≤ N') (Y : T.M) (c c' : Ω) :
    ScaledSectionValueSpan (k := k) T N Y c * ScaledSectionValueSpan (k := k) T N' Y c' ≤ ScaledSectionValueSpan (k := k) T (N + N') Y (c * c') := by
  have hC : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hF0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  unfold ScaledSectionValueSpan
  rw [Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨f, hf, rfl⟩, _, ⟨f', hf', rfl⟩, rfl⟩
  refine ⟨f * f', ?_, ?_⟩
  · have := (Products₂.s0a p K k Ω hp hU h T hT (k0 K k Ω) hC).2.1 N N' 0 0 f f' hN hN' hF0 hF0 hf hf'
    rwa [add_zero] at this
  · simp only [Pi.mul_apply]; ring

end PadicSections.G.GradedSectionSpaces
