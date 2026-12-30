import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.FrameDefs

noncomputable section

open Classical

namespace PadicSections.G.FrobeniusPowerFrame

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistFrame₂

variable {K k : Type} [Field K] [Field k] [Algebra K k]

def FrobeniusPowerField (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (i : ℕ)
    (Z : IntermediateField k 𝒯.T) : IntermediateField k 𝒯.T where
  carrier := {x | ∃ z ∈ Z, z ^ p ^ i = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, Z.mul_mem ha hb, mul_pow a b _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    have : CharP 𝒯.T p := charP_of_injective_algebraMap (algebraMap k 𝒯.T).injective p
    exact ⟨a + b, Z.add_mem ha hb, add_pow_char_pow a b p i⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, Z.inv_mem ha, inv_pow a _⟩
  algebraMap_mem' c := by
    refine ⟨algebraMap k 𝒯.T ((iterateFrobeniusEquiv k p i).symm c), Z.algebraMap_mem _, ?_⟩
    rw [← map_pow, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem frobeniusPowerField_le (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (i : ℕ)
    (Z : IntermediateField k 𝒯.T) : FrobeniusPowerField 𝒯 p i Z ≤ Z := by
  rintro _ ⟨a, ha, rfl⟩; exact pow_mem ha _

def frobeniusPowerFrameOfModel {𝒯 : T2 K k} {Ω : Type} [Field Ω] [Algebra k Ω] {l : ℕ} [Fact l.Prime] {N : Subgroup 𝒯.Pg}
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (i : ℕ) (𝓕 : Fr 𝒯 Ω l N)
    (Zm' : CurveModelData k Ω (FrobeniusPowerField 𝒯 p i 𝓕.Z)) (π₂ : Zm'.C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T) : Fr 𝒯 Ω l N :=
  ⟨𝓕.M, 𝓕.T₀, 𝓕.Φ, 𝓕.dd, 𝓕.η, 𝓕.i, 𝓕.r, 𝓕.T, 𝓕.ι, 𝓕.pr, 𝓕.ζ, 𝓕.ι₀, 𝓕.Ψ, 𝓕.c, p ^ i * 𝓕.n,
    FrobeniusPowerField 𝒯 p i 𝓕.Z, Zm', π₂⟩

end PadicSections.G.FrobeniusPowerFrame
