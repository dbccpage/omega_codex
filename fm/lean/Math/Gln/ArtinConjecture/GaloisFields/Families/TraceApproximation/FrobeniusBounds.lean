import Gln.ArtinConjecture.GaloisFields.Families.TraceApproximation.CharacterValues
import Gln.ArtinConjecture.GaloisFields.Families.TraceApproximation.LimitTrace
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.SphericalForms
import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.Lift
import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.FieldExtension
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical TensorProduct
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.F8t_gen ArtinGaloisProofs.HeckeOperatorTraces ArtinGaloisProofs.NewtonPowerSumBound
open DworkFamily.St (Ql)
open LocalCorrespondence (lf)
set_option maxHeartbeats 800000

theorem ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic.pBd_holds : ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic.PBd := by
  unfold ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic.PBd
  intro _ hUp hCT _hO _hS hF B D c 𝔊 φ0 𝓕 w hpw _hS0 hv ar ε r hL θ Φ hθ hΦ χ x Fs hAp U hU
  obtain ⟨H, C, rfl, hC0, _hC9, hTr⟩ := hCT B D c 𝔊 𝓕.ok.1 𝓕.can
  have hOK := 𝓕.ok.1
  have hin : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w := by
    obtain ⟨v, hov, hnn⟩ := hv
    exact ⟨v, ⟨(hOK.1 v hnn).1, (hOK.1 v hnn).2⟩, hov⟩
  obtain ⟨hc, ⟨f, hfF, hlim⟩, -⟩ := hAp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hnull, -⟩ := (hF B D c H C 𝓕.can hC0).2 φ0 𝓕
  have hBc := ArtinGalois.Fam.F8t_gen.unobstructedFieldExtensionCharZero_holds
  have hTr2 := ArtinGalois.Fam.F8t_gen.traceAtFieldPoint_holds
  have hLift := ArtinGalois.Fam.F8t_gen.p_Lift_holds
  have hH := ArtinGalois.Fam.F8t_cl.pHens_holds
  have h62 := hUp.f62
  have hocc : ∀ᶠ n in NatHyperfilter₂, C.OccursInDegree D.β ((f n).comp (prT D c n)) := by
    filter_upwards [hfF] with n hn
    exact (hC0.form n χ (Fs n) (f n) _ hc.2.1 hn.1 (ArtinGaloisProofs.F8t_cl.sph_of_form hn.1) hn.2 rfl).2.1
  have hS : ∀ (σ : Equiv.Perm (Fin D.N)) (m : Fin D.N → ℤ), StrictAnti m →
      IsEventuallyNormBounded NatHyperfilter₂ (fun n => ∑ s : Equiv.Perm (Fin D.N) with
                               (∀ j u, LocalCorrespondence.LF.deg u = 0 → θ (σ (s j)) u = θ (σ j) u),
        ∏ j, B.iC.symm ((U n (σ (s j))).ρ Φ 0 0) ^ m j) := by
    intro σ m hm
    obtain ⟨h, κ, hκ, -, htr⟩ :=
      hTr w hin hpw hv ar ε r hL (fun j => θ (σ j)) Φ m (fun j u hu => hθ (σ j) u hu) hΦ hm
    obtain ⟨hh, q, hpos, -, -, hev, hz⟩ := lim_part h62 hBc hTr2 hLift hH C hC0 h (x.comp 𝓕.πT)
      hc.1.2.1 (fun t ht => by rw [RingHom.comp_apply, ArtinGaloisProofs.F8t_gen.πT_null 𝓕 hnull t ht, map_zero]) f hlim hocc
    have hconv := hz (fun n => κ * (C.hdim ((f n).comp (prT D c n)) D.β : Ql B.p) *
        ∑ s : Equiv.Perm (Fin D.N) with (∀ j u, LocalCorrespondence.LF.deg u = 0 → θ (σ (s j)) u = θ (σ j) u),
          ∏ j, B.iC.symm ((U n (σ (s j))).ρ Φ 0 0) ^ m j) (by
      filter_upwards [hfF, hU] with n hn hUn
      obtain ⟨V, hpar, hsum, hmatch⟩ := hUn
      exact htr n χ (Fs n) (f n) hc.2.1 hn.1 hn.2 V (fun j => U n (σ j)) hpar (isSum_perm (U n) V σ hsum)
        (fun j u hu => hmatch (σ j) u hu))
    have hb := hconv.norm.eventually (ge_mem_nhds (lt_add_one ‖q‖))
    have hhne : (hh : Ql B.p) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
    have hkh : 0 < ‖κ * (hh : Ql B.p)‖ := norm_pos_iff.2 (mul_ne_zero hκ hhne)
    refine ⟨(‖q‖ + 1) / ‖κ * (hh : Ql B.p)‖, ?_⟩
    filter_upwards [hb, hev] with n hn hen
    rw [hen, norm_mul] at hn
    rw [le_div_iff₀ hkh, mul_comm]
    exact hn
  have hP : ∀ σ : Equiv.Perm (Fin D.N), ∀ m : Fin D.N → ℤ, StrictAnti m →
      IsEventuallyNormBounded NatHyperfilter₂ (fun n => PermutedMonomial (fun j => B.iC.symm ((U n j).ρ Φ 0 0)) σ m) := by
    intro σ m hm
    exact prod_bdd NatHyperfilter₂ (Finset.univ.filter fun s : Equiv.Perm (Fin D.N) =>
        ∀ j u, LocalCorrespondence.LF.deg u = 0 → θ (σ (s j)) u = θ (σ j) u) (by simp)
      (fun n j => B.iC.symm ((U n (σ j)).ρ Φ 0 0)) m
      (fun k hk => hS σ (fun j => m j * (k : ℤ)) (anti_mul hm hk))
  exact two_sided NatHyperfilter₂ (fun n j => B.iC.symm ((U n j).ρ Φ 0 0))
    (fun n j h0 => rho_ne (U n j) Φ (B.iC.symm.injective (h0.trans (map_zero _).symm))) hP
