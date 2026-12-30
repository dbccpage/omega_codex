import Gln.AnabelianGeometry.ReciprocityLaw.EntirenessStatement
import Gln.AnabelianGeometry.ReciprocityLaw.LFunctions.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.Composition

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
open NumberField Filter

theorem entirenessCriterion_of (G : GaloisSteps) (C : CurveSteps) (noPole : AbelianOfNoPole)
    (entire : ∀ (L : Type) [Field L] [NumberField L] (ℓ N : ℕ) [Fact ℓ.Prime]
      (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[ℓ]) ι, IsAbelian ρ → SatisfiesHasseWeil ρ ι)
    (outside : ∀ (L : Type) [Field L] [NumberField L] (ℓ N : ℕ) [Fact ℓ.Prime]
      (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[ℓ]) ι, (∀ᶠ v in cofinite, UnramifiedAt ρ v) →
      HasEntireLFunction ρ ι → HasEntirePartialLFunction ρ ι) : EntirenessCriterion := by
  intro K _ _ X hX
  have law := reciprocityLaw_of G C K X hX
  have hasseWeil (h : X.IsCurve) (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (Y : X.Level)
      (V : Y.Layer ℓ) : SatisfiesHasseWeil V.ρ ι :=
    entire _ _ _ _ ι (G.abelian (law.compatible h) ℓ Y V)
  have equivalent (p : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ) (hp : X.IsAdmissible p) :
      [X.IsCurve, ∀ (Y : X.Level) (V : Y.Layer p), HasEntireLFunction V.ρ ι,
        ∀ (Y : X.Level) (V : Y.Layer p), HasEntirePartialLFunction V.ρ ι,
        ∀ (Y : X.Level) (V : Y.Layer p), HasNoPoleAtTwo V.ρ ι].TFAE := by
    tfae_have 1 → 2 := fun h Y V => (hasseWeil h p ι Y V).imp fun _ => And.left
    tfae_have 2 → 3 := fun h Y V => outside _ _ _ _ ι (hp.finitelyRamified Y V) (h Y V)
    tfae_have 3 → 4 := fun h Y V =>
      have ⟨S, f, hf, hd⟩ := h Y V
      ⟨S, f, hf, fun s _ => hd.analyticAt s⟩
    tfae_have 4 → 1 := fun h => ((C.curveIffCurveOver K X).trans (C.curveOverIffModel K K X)).2
      (C.curveOfWeights K X p hX (noPole K X p ι hX hp h) hp.density)
    tfae_finish
  refine ⟨⟨fun h => ?_, fun ⟨p, _, ι, hp, h⟩ => ?_⟩, equivalent, hasseWeil⟩
  · obtain ⟨ι⟩ := G.complex 3
    exact ⟨3, inferInstance, ι, ⟨by decide, G.dirichlet_of_forall fun v => (law.everyPlace h v).2,
      fun v _ => (law.everyPlace h v).2, (law.everyPrime h 3).1⟩,
      fun Y V => (hasseWeil h 3 ι Y V).imp fun _ => And.left⟩
  · exact (equivalent p ι hp _ (.head _) _ (.tail _ (.head _))).2 h

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
