import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section

open Classical Polynomial

namespace PadicSections.G.SubfieldTranscendenceDegree

open PadicSections.G.Mv PadicSections.G.ThetaVarieties

theorem trdeg_le_sub {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] :
    Algebra.trdeg k Ω ≤ Algebra.trdeg K Ω := by
  refine ciSup_le' fun i => ?_
  exact (i.2.restrictScalars (algebraMap K k).injective).cardinalMk_le_trdeg

theorem universalDomain_of_purelyInseparable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hUm : IsUniversalDomain p k k Ω)
    (hSL : ∀ c : k, ∃ e : ℕ, ∃ a : K, algebraMap K k a = c ^ p ^ e) :
    IsUniversalDomain p K k Ω := by
  obtain ⟨hc, hcl, hΩ, htr⟩ := hUm
  refine ⟨(RingHom.charP_iff_charP (algebraMap K k) p).2 hc, ?_, hΩ, htr.trans trdeg_le_sub⟩
  have hk : IsAlgClosed k := hcl.isAlgClosed
  refine ⟨hk, ⟨fun c => ?_⟩⟩
  obtain ⟨e, a, he⟩ := hSL c
  refine ⟨X ^ (p ^ e) - C a, X_pow_sub_C_ne_zero (pow_pos hp.pos e) _, ?_⟩
  rw [map_sub, map_pow, aeval_X, aeval_C, he, sub_self]

end PadicSections.G.SubfieldTranscendenceDegree
