import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.InvariantPairing
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.Contragredient
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

theorem d4IrrD_holds : ArtinGalois.EllipticWhittakerLocal.D4IrrD := by
  unfold ArtinGalois.EllipticWhittakerLocal.D4IrrD
  intro hE x n e ϖ ψ₀ β L S hn he h hψ hβ hL hsub hne hadd hsmul htr
  obtain ⟨σ, -, T, hTi, hTr, hTeq⟩ := hE x n e ϖ ψ₀ (-β) (ArtinGaloisProofs.ContragredientInducingRep.dual L) hn he h hψ
    (ArtinGaloisProofs.ContragredientInducingRep.charpoly_neg_irr hβ) (ArtinGaloisProofs.ContragredientInducingRep.dual_has L h he ψ₀ hβ hL)
  rw [ArtinGaloisProofs.ContragredientInducingRep.dual_set] at hTr
  obtain ⟨f, hf, hf0⟩ := hne
  let W : Subrepresentation σ.π :=
    { toSubmodule :=
        { carrier := {a | T a ∈ S}
          add_mem' := fun {a b} ha hb => by
            show T (a + b) ∈ S
            rw [map_add]; exact hadd _ ha _ hb
          zero_mem' := by
            show T 0 ∈ S
            have := hsmul 0 f hf
            rw [zero_smul] at this
            rw [map_zero]; exact this
          smul_mem' := fun c a ha => by
            show T (c • a) ∈ S
            rw [map_smul]; exact hsmul c _ ha }
      apply_mem_toSubmodule := fun g a ha => by
        show T (σ.π g a) ∈ S
        have e : T (σ.π g a) = fun y => T a (y * g) := funext fun y => hTeq g a y
        rw [e]; exact htr _ ha g }
  have := σ.irr
  rcases eq_bot_or_eq_top W with hW | hW
  · obtain ⟨a, rfl⟩ : f ∈ Set.range T := hTr ▸ hsub hf
    have hm : a ∈ W.toSubmodule := hf
    rw [hW] at hm
    have : a = 0 := (Submodule.mem_bot ℂ).1 hm
    subst this
    exact absurd (map_zero T) hf0
  · refine Set.Subset.antisymm hsub fun f' hf' => ?_
    obtain ⟨a, rfl⟩ : f' ∈ Set.range T := hTr ▸ hf'
    have hm : a ∈ W.toSubmodule := by rw [hW]; exact Submodule.mem_top
    exact hm

end ArtinGalois.EllipticWhittakerLocal
