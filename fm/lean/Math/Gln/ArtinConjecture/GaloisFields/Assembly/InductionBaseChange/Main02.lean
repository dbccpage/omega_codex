import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.Assembly.InductionBaseChange.TwistedLifting
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section

theorem ArtinGalois.ComparisonReductions.induction_base_change_reduction_holds : ArtinGalois.ComparisonReductions.InductionTransferOfLocalGlobal := by
  unfold ArtinGalois.ComparisonReductions.InductionTransferOfLocalGlobal ArtinGalois.EN.InductionBaseChangeTransferReduction
  intro L2 L B a ε r hL F K _ _ _ _ _ P
  constructor
  · intro H n π x hP hπ hx
    obtain ⟨g, hn, hg, hsrc⟩ := ArtinGaloisProofs.TwistedParameterFamily.src L L2 hL hπ hx
    obtain ⟨S, ⟨-, hS, hr, -⟩, hA⟩ := H g hg (by rw [hn]; exact hP)
    obtain ⟨φ, θ, hf, hI, hs⟩ := hA a ε r hL
    obtain ⟨e, ψ, hX, hR⟩ := hsrc φ hf
    obtain ⟨Θ, hΘ⟩ := (B.1 F).1 θ
    obtain ⟨hd, hT⟩ := ArtinGaloisProofs.TwistedParameterFamily.tgt L L2 hL hS hs hΘ x
    have hi := ArtinGaloisProofs.TwistedParameterFamily.ind_twFam x (((B.2.2 F K).1 φ θ ψ Θ hX hΘ).1 hI)
    subst e
    have e' : θ.n = φ.n * Module.finrank F K := by rw [hd, hr, hn]
    revert hT hi
    generalize ArtinGaloisProofs.TwistedParameterFamily.twFam x Θ = Ψ
    revert Ψ
    rw [e']
    intro Ψ hT hi
    exact ⟨ArtinGaloisProofs.TwistedParameterFamily.twFam x ψ, Ψ, hR, hi, hT⟩
  · intro H n π x hP hπ hx
    obtain ⟨g, hn, hg, hsrc⟩ := ArtinGaloisProofs.TwistedParameterFamily.src L L2 hL hπ hx
    obtain ⟨S, ⟨-, hS, hr, -⟩, hA⟩ := H g hg (by rw [hn]; exact hP)
    obtain ⟨φ, θ, hf, hI, hs⟩ := hA a ε r hL
    obtain ⟨e, ψ, hX, hR⟩ := hsrc φ hf
    obtain ⟨h', -⟩ := id hI
    obtain ⟨n', fin', re', co', dR, dC, unr⟩ := θ
    change φ.n = n' at h'
    subst h'
    obtain ⟨Θ, hΘ⟩ := (B.1 K).1 ⟨φ.n, fin', re', co', dR, dC, unr⟩
    obtain ⟨-, hT⟩ := ArtinGaloisProofs.TwistedParameterFamily.tgt L L2 hL hS hs hΘ x
    have hi := ArtinGaloisProofs.TwistedParameterFamily.res_twFam x (((B.2.2 F K).2 φ ⟨φ.n, fin', re', co', dR, dC, unr⟩ rfl ψ Θ hX hΘ).1 hI)
    subst e
    exact ⟨ArtinGaloisProofs.TwistedParameterFamily.twFam x ψ, ArtinGaloisProofs.TwistedParameterFamily.twFam x Θ, hR, hi, hT⟩
