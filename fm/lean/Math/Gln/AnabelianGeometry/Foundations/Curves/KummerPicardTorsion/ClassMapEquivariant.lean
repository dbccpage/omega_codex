import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.ClassMapSurjective

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B HE

variable {K : Type} [Field K] {L : Subfield (Cl K)} {k : Type} [Field k] [Algebra k L]
  {p n : ℕ} {S : Subfield (Cl K)}

theorem KummerClassHypotheses.equiv (H : KummerClassHypotheses (L := L) k p n S) (hd : PlaceDegreeAutInvariant.{0}) (s : GK K)
    (hs : ∀ x : Cl K, s x ∈ L ↔ x ∈ L) (σ : ConstantPreservingAut₃ k L) (hσ : ∀ x : L, ((σ.σ x : L) : Cl K) = s x)
    (hσd : ∀ (f : L) (D : HDiv k L), IsDivOf k L f D → IsDivOf k L (σ.σ f) (HDiv.push σ D))
    {χ : GK K → Cl K} (hχ : IsUnramifiedGeometricCharacter n L χ) :
    KummerDivisorClass (L := L) k n (fun g => s (χ (s⁻¹ * g * s))) =
      PicardZero.push hd σ (KummerDivisorClass (L := L) k n χ) := by
  obtain ⟨f, α, D, hr, hD⟩ := H.rep_ex hχ
  have hD2 : HDiv.push σ D ∈ DegreeZeroDivisors k L := (DegreeZeroDivisors.push hd σ ⟨D, hD⟩).2
  have hr2 : IsCharKummerDatum k n (fun g => s (χ (s⁻¹ * g * s))) (σ.σ f) (s α) (HDiv.push σ D) := by
    refine ⟨(map_ne_zero σ.σ).mpr hr.1, ?_, ?_, ?_⟩
    · rw [← map_pow, hr.2.1, hσ]
    · intro g hg
      have hg' : s⁻¹ * g * s ∈ GeometricGroupOfSubfield L := by
        intro x hx
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg (s x) ((hs x).mpr hx)]
        exact s.symm_apply_apply x
      have e : g (s α) = s ((s⁻¹ * g * s) α) := by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
        exact (s.apply_symm_apply _).symm
      rw [e, hr.2.2.1 _ hg', map_mul]
    · rw [← map_nsmul]
      exact hσd f _ hr.2.2.2
  rw [kummerDivisorClass_spec H.hn H.hdiv H.uniq H.fix hr2 hD2, kummerDivisorClass_spec H.hn H.hdiv H.uniq H.fix hr hD]
  rfl

end G
end PadicSections

end
