import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.UnramifiedCharacters
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnramifiedCharacters.LocalExtension
set_option autoImplicit false
noncomputable section
open NumberField

namespace ArtinGaloisProofs.xiExt

theorem q_rel (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]
    (u : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl M) (h : w.asIdeal.under (𝓞 F) = u.asIdeal) :
    ∃ f : ℕ, 0 < f ∧ (LocalCorrespondence.lf w).q = (LocalCorrespondence.lf u).q ^ f ∧ 2 ≤ (LocalCorrespondence.lf u).q := by
  have : w.asIdeal.LiesOver u.asIdeal := ⟨h.symm⟩
  have : Module.Finite (𝓞 F) (𝓞 M) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have hq := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal u.asIdeal u.isPrime u.ne_bot
  have h1 : Ideal.absNorm u.asIdeal ≠ 1 := fun h => u.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h0 : Ideal.absNorm u.asIdeal ≠ 0 := fun h => u.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hw1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  refine ⟨u.asIdeal.inertiaDeg' w.asIdeal, ?_, hq, ?_⟩
  · rcases Nat.eq_zero_or_pos (u.asIdeal.inertiaDeg' w.asIdeal) with h' | h'
    · exfalso; apply hw1; rw [hq, h', pow_zero]
    · exact h'
  · show 2 ≤ Ideal.absNorm u.asIdeal
    omega

end ArtinGaloisProofs.xiExt

theorem ArtinGalois.CharacterMultiplicity.xiExtN_holds : ArtinGalois.CharacterMultiplicity.XiExtN := by
  intro H
  unfold ArtinGalois.CharacterMultiplicity.XiExt
  intro a ε r hIsL F M L _ _ _ hM hL hfin hgal ξ hξ hAE c hc u hu w e hw he
  have hunr := H a ε r hIsL F M L hM hL hfin hgal ξ hξ hAE c hc u hu w e hw he
  letI := ArtinGalois.alg hM
  obtain ⟨f, hf, hq, hQ⟩ := ArtinGaloisProofs.xiExt.q_rel F M u w hw
  have hn : c.n = 1 := by
    obtain ⟨h, -⟩ := hc
    rw [← h]; exact hξ.1
  exact ArtinGaloisProofs.xiExt.loc_ext (LocalCorrespondence.lf u) (LocalCorrespondence.lf w) e f hf hq hQ hn (c.fin w) hunr
