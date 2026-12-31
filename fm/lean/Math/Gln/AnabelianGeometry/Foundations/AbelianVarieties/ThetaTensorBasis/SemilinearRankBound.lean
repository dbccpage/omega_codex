import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorBasis.GenericNonvanishing
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.TensorMultiplicationInjective
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.TwoForms
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.ConstantRatio
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part09

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace SemilinearRankBound

theorem rank_le {Ω M N : Type} [Field Ω] [AddCommGroup M] [Module Ω M] [AddCommGroup N] [Module Ω N]
    (σ : Ω ≃+* Ω) (Φ : M →+ N) (hs : ∀ (ω : Ω) (x : M), Φ (ω • x) = σ ω • Φ x)
    (hi : ∀ x, Φ x = 0 → x = 0) (P : Submodule Ω M) (Q : Submodule Ω N)
    [FiniteDimensional Ω P] [FiniteDimensional Ω Q] (hPQ : ∀ x ∈ P, Φ x ∈ Q) :
    Module.finrank Ω P ≤ Module.finrank Ω Q := by
  let b := Module.finBasis Ω P
  let v : Fin (Module.finrank Ω P) → Q := fun i => ⟨Φ (b i), hPQ _ (b i).2⟩
  have hli : LinearIndependent Ω v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : Φ (∑ j, σ.symm (c j) • (b j : M)) = 0 := by
      rw [map_sum]
      simp_rw [hs, RingEquiv.apply_symm_apply]
      have := congrArg Subtype.val hc
      simpa [v] using this
    have h2 := hi _ h1
    have h3 : ∑ j, σ.symm (c j) • b j = 0 := by
      apply Subtype.ext
      simpa using h2
    have h4 := (Fintype.linearIndependent_iff.1 b.linearIndependent) _ h3 i
    have h5 := congrArg σ h4
    simpa using h5
  have := hli.fintype_card_le_finrank
  simpa using this

end SemilinearRankBound

end PadicSections.G.Mv
