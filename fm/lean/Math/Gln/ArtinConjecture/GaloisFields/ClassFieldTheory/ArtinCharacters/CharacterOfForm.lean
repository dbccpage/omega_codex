import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinCharacters.RepresentationOfCharacter
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ClassFieldTheoryCharacters
set_option linter.unusedSectionVars false
variable {F : DworkFamily.St.Fld} [NumberField F]

theorem cusp_hecke (π : AutomorphicRepresentationsGL.Cusp F (Fin 1)) : ∃ η : AutomorphicRepresentationsGL.Hecke F, π = η.cusp := by
  obtain ⟨ω, cc⟩ := π.exists_cc
  exact ⟨ω, Subtype.ext cc.isChar⟩

theorem eventually_satake_eq_singleton {rec : LocalCorrespondence.Rec} {πX : AutomorphicRepresentation.Rep F 1} {η : AutomorphicRepresentationsGL.Hecke F} (hk : AutomorphicRepComparison.IsRepresentationOfModelCuspForm rec (RingEquiv.refl F) πX η.cusp) :
    ∀ᶠ v in cofinite, ∀ b, πX.HasSatakeParameters v b → b = {CyclicBaseChange.A.cx η v} := by
  filter_upwards [TransferCuspidality.FiniteOrderHeckeCharacter.eventually_spherical_satake_hecke η] with v s b hb
  have h := (hk.sat v b).1 hb
  rw [plE_refl] at h
  exact h.2.symm.trans s.2

theorem part2 (hL2 : ArtinGalois.LocalGlobalInputs.Lent2) (hLent : ArtinGalois.AutomorphicParameterComparison.Lent) (f : RamanujanSelberg.Form F) (m : ℕ) (hn : f.n = 1) (hm : 0 < m)
    (hp : ∀ g, f.φ g ^ m = f.φ 1 ^ m) : ∃ ρ : DworkFamily.St.AbsGaloisRat → GL (Fin 1) ℂ, ArtinGalois.Aut.ArtinRep F ρ ∧ ArtinGalois.Par.IsArtinParameterOf F ρ f := by
  obtain ⟨n, pos, φ, hφc⟩ := f
  obtain rfl : n = 1 := hn
  have hp' : ∀ g, φ g ^ m = φ 1 ^ m := hp
  obtain ⟨χT, hχT, hφχ⟩ := (ArtinGalois.LocalGlobalCompatibilityInputs.hkForm_holds F).2 φ hφc
  have hsph : ArtinGalois.Aut.Sph φ := spherical_of_heckeCharacter_det φ χT hφχ ((ArtinGalois.LocalGlobalCompatibilityInputs.hkForm_holds F).1 χT hχT).2
  obtain ⟨πX, hcX, huX, hsX⟩ := (hLent.ck.1.2.1 F).2 ⟨1, pos, φ, hφc⟩
  obtain ⟨-, hs0, -⟩ := (hLent.ck.1.2.1 F).1 1 πX hcX huX
  obtain ⟨a0, ε0, r0, hL0⟩ := hLent.fn.1.1.2.2.1
  obtain ⟨π0, hk0⟩ := (hL2.liftC a0 ε0 r0 hL0 F F (RingEquiv.refl F) 1).1 πX hcX
  obtain ⟨η0, rfl⟩ := cusp_hecke π0
  have h1 : φ 1 ≠ 0 := fun h => hφc.ne (funext fun g => pow_eq_zero_iff hm.ne' |>.1 (by rw [hp' g, h, zero_pow hm.ne']))
  have hroot : ∀ᶠ v in cofinite, CyclicBaseChange.A.cx η0 v ^ m = 1 := by
    filter_upwards [hsph, eventually_satake_eq_singleton hk0] with v ⟨a, ha⟩ hc
    have e := hc a (hsX v a ha)
    rw [e] at ha
    exact root_of_sat φ m hp' h1 v _ ha
  have hpow : η0.pow m = AutomorphicRepresentationsGL.Hecke.one F :=
    TransferCuspidality.FiniteOrderHeckeCharacter.hecke_ext_of_eventually_localValue_eq (hroot.mono fun v e => by rw [TransferCuspidality.FiniteOrderHeckeCharacter.heckeLocalValue_pow, TransferCuspidality.FiniteOrderHeckeCharacter.heckeLocalValue_one, e])
  have fo : IsOfFinOrder η0.χ := by
    have e : η0.χ ^ (m : ℤ) = η0.χ ^ m := MonoidHom.ext fun g => by simp
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, by rw [← e]; exact congrArg AutomorphicRepresentationsGL.Hecke.χ hpow⟩
  obtain ⟨ψ, ⟨N, hN, hψN⟩, hart⟩ := (SolubleTowers.art F).2.1 η0 fo
  have hc : Continuous ψ := AutomorphicRepresentationsGL.cont_fin hN hψN
  have hρ := artinRep_rhoOf_of_continuous ψ hc
  have ha : AutomorphicRepresentationsGL.IsArt (chi (rhoOf ψ) hρ) η0 := by rw [chi_rhoOf ψ hc]; exact hart
  refine ⟨rhoOf ψ, hρ, fun a ε r hL => ?_⟩
  obtain ⟨πr, hkr⟩ := (hL2.liftC a ε r hL F F (RingEquiv.refl F) 1).1 πX hcX
  obtain ⟨ηr, rfl⟩ := cusp_hecke πr
  have e : ηr = η0 := TransferCuspidality.FiniteOrderHeckeCharacter.hecke_ext_of_eventually_localValue_eq (by
    filter_upwards [hs0, eventually_satake_eq_singleton hk0, eventually_satake_eq_singleton hkr] with v ⟨b, hb⟩ h0 hr
    exact Multiset.singleton_inj.1 ((hr b hb).symm.trans (h0 b hb)))
  subst e
  obtain ⟨A, hA, h, ψ', hr, hx⟩ := core hLent hL hρ ha πX hkr hs0
  exact ⟨A, hA, h, πX, ψ', ⟨hcX, huX, hsph.mono fun v ⟨b, hb⟩ => ⟨b, hb, hsX v b hb⟩⟩, hr, hx⟩

end ArtinGaloisProofs.ClassFieldTheoryCharacters
