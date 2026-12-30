import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducedIsomorphism.InducedRepresentation
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open LocalCorrespondence (lf)
noncomputable section
namespace ArtinGaloisProofs.LocalInductionIsomorphism

section irr
variable {k : Type} [Field k] [NumberField k] {v : RamanujanSelberg.Pl k} {n : ℕ} {β : SymplecticTransfer.Blocks n}
  {π : ∀ i, Rp (GLv (β.B i) v)} {z : Fin β.r → ℂ}

theorem good_of (hne : ParabolicInducedSpace β π z ≠ ⊥) (hirr : ∀ W ≤ ParabolicInducedSpace β π z, SymplecticTransfer.IsRightInvariantSpace W → W = ⊥ ∨ W = ParabolicInducedSpace β π z) :
    (rep β π z).Good := by
  refine ⟨fun ξ => ?_, ?_, fun W hW => ?_⟩
  · have e : {h | (rep β π z).π h ξ = ξ} = {h | SymplecticTransfer.rt h ξ.1 = ξ.1} := by
      ext h
      exact Subtype.ext_iff
    rw [e]
    exact AutomorphicComparison.smooth_of_mem_parabolicInducedSpace _ ξ.2
  · obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨⟨⟨f, hf⟩, 0, fun e => hf0 (congrArg Subtype.val e)⟩⟩
  · let W' := W.map (ParabolicInducedSpace β π z).subtype
    have hR : SymplecticTransfer.IsRightInvariantSpace W' := by
      rintro g _ ⟨f, hf, rfl⟩
      exact ⟨(rep β π z).π g f, hW g f hf, rfl⟩
    rcases hirr W' (Submodule.map_subtype_le _ _) hR with e | e
    · left
      rw [eq_bot_iff]
      intro f hf
      have : (@Subtype.val _ (· ∈ ParabolicInducedSpace β π z) f) ∈ W' := ⟨f, hf, rfl⟩
      rw [e, Submodule.mem_bot] at this
      exact (Submodule.mem_bot ℂ).2 (Subtype.ext this)
    · right
      rw [eq_top_iff]
      intro f _
      have : (@Subtype.val _ (· ∈ ParabolicInducedSpace β π z) f) ∈ W' := by
        rw [e]; exact @Subtype.property _ (· ∈ ParabolicInducedSpace β π z) f
      obtain ⟨f', hf', e'⟩ := this
      exact (Subtype.ext e' : f' = f) ▸ hf'

def irrOf (hne : ParabolicInducedSpace β π z ≠ ⊥) (hirr : ∀ W ≤ ParabolicInducedSpace β π z, SymplecticTransfer.IsRightInvariantSpace W → W = ⊥ ∨ W = ParabolicInducedSpace β π z) : LocalCorrespondence.Irr (lf v) n where
  V := ParabolicInducedSpace β π z
  π := (rep β π z).π
  smooth := (good_of hne hirr).1
  irr := isIrr_of _ (good_of hne hirr).2

def irrG {ι : ℕ} (X : Rp (GLv (Fin ι) v)) (g : X.Good) : LocalCorrespondence.Irr (lf v) ι where
  V := X.Y
  π := X.π
  smooth := g.1
  irr := isIrr_of _ g.2
end irr

end ArtinGaloisProofs.LocalInductionIsomorphism
