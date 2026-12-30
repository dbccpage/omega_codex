import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.LevelStatements

noncomputable section

open Classical

namespace PadicSections.G.KummerTwistTransport

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistedSubfield PadicSections.G.KummerTwistStatements PadicSections.G.FixedFieldEquivRestriction PadicSections.G.DivisorClassMap PadicSections.G.DivisorTransportEquiv

theorem kuP_of : KuP := by
  intro l K k X G _ _ _ _ _ _ ρ N χ x m h
  obtain ⟨n, y, f, D, hy, hf, hdiv, hx, hχ⟩ := h
  refine ⟨n, y ^ m, f ^ m, m • D, ?_, pow_ne_zero _ hf, ?_, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, hy]; simp
  · rw [smul_comm]; exact divOf_nsmul f _ m hdiv
  · rw [hx]; rfl
  · intro g
    rw [map_pow, hχ g, smul_pow]
    congr 1

theorem kummerClass_twist_holds : KuT := by
  intro p l _ K k _ _ _ _ _ 𝒯 N χ x h
  obtain ⟨n, y, f, D, hy, hf, hdiv, hx, hχ⟩ := h
  refine ⟨n, y, eL 𝒯 p N f, dm (eL 𝒯 p N) (frobeniusEquiv k p) (heL 𝒯 p N) D, ?_, ?_, ?_, ?_, ?_⟩
  · rw [twistLeftEquiv_val]; exact hy
  · intro h0; apply hf; exact (eL 𝒯 p N).injective (h0.trans (map_zero _).symm)
  · rw [← divisorMap_nsmul]; exact (divOf_iff _ _ _ f _).1 hdiv
  · rw [hx]; rfl
  · intro g
    have h1 := hχ g
    refine h1.trans ?_
    rw [Algebra.smul_def]
    erw [Algebra.smul_def]
    congr 1

end PadicSections.G.KummerTwistTransport
