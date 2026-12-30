import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormLift.FixedVector
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
open DworkFamily.St

theorem ArtinGalois.AutomorphicHeckeAnalysis.CuspFormCharacterConductor.twistConductorExponentBound_holds : ArtinGalois.AutomorphicHeckeAnalysis.CuspFormCharacterConductor.TwistConductorExponentBound := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.CuspFormCharacterConductor.TwistConductorExponentBound
  intro hLev hCD hComp k _ _ N Sg F hN hA hF
  obtain ⟨C, hC⟩ := hLev N
  have hl : ∀ v : RamanujanSelberg.Pl k, ∃ l : ℕ, ∀ g : GL (Fin N) (v.adicCompletion k),
      (∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ))) → ∀ x, F (x * RamanujanSelberg.finitePlaceEmbedding v g) = F x :=
    fun v => ArtinGaloisProofs.ConductorFixedVector.exists_lev v _ (ArtinGaloisProofs.ConductorFixedVector.fix_open Sg F hA v) (fun x => by simp)
  choose l hl using hl
  refine ⟨fun v => C * (l v + 1), ?_⟩
  intro π hP t e ψ hCψ hE hψ hS v hv
  by_cases hex : ∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r
  · obtain ⟨a, ε, r, hL⟩ := hex
    obtain ⟨σ, hσ, hg⟩ := ((hComp a ε r hL k ⟨N, hN, fun g => ψ (e g), hCψ⟩ hS).1 v).1
    obtain ⟨y, hy0, hy⟩ := ArtinGaloisProofs.ConductorFixedVector.fix_vec Sg F hN hA hF π hP t e ψ hCψ hE hψ hS v σ hσ (l v) (hl v)
    refine le_trans (ArtinGaloisProofs.ConductorCarrier.aExp_le (V := r (LocalCorrespondence.lf v) N σ) hL ⟨σ, hσ, 1, by simp, fun w => by simp⟩) ?_
    exact hC a ε r hL (LocalCorrespondence.lf v) σ (l v) hg ⟨y, hy0, hy⟩
  · unfold ArtinGalois.AutomorphicAnalyticInputs.aExp
    have h0 : (0 : ℕ) ∈ {c : ℕ | ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V,
        ArtinGalois.Aut.HasFiniteLocalParameter r v (⟨N, hN, fun g => ψ (e g), hCψ⟩ : RamanujanSelberg.Form k).φ V → ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V = c} :=
      fun a ε r hL => absurd ⟨a, ε, r, hL⟩ hex
    exact le_trans (Nat.sInf_le h0) (Nat.zero_le _)
