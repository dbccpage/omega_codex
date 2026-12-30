import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanParameters.SolubleExtensions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.NearSatake
import Gln.ArtinConjecture.GaloisFields.LFunctions.BrauerInduction.Core
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.infGamS
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

theorem datS_single {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) : isobaricSumDatum (single f) = cuspFormDatum f := by
  rw [ArtinGaloisProofs.e_s3.isobaric_data_of_unitary _ (fun _ => rfl)]
  funext v m
  exact Fin.sum_univ_one _

theorem archParam_eq_zero_of_finite_order (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hsmo : ArtinGalois.AutomorphicAnalyticInputs.StrongMultiplicityOne₆) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {F : Type} [Field F] [NumberField F] {χ : RamanujanSelberg.Form F} (hχ : ArtinGalois.InducedDatumApproximation.FinChar χ) {c : Fam F}
    (hc : OfForm r χ c) : ∀ w hw, c.co w hw = {((0 : ℤ), (0 : ℂ))} := by
  obtain ⟨hn, hs, m, hm, hone⟩ := hχ
  intro w hw
  obtain ⟨k, t, hk, -⟩ := (hM.compOne a ε r hL F χ c hn hc).2.2 w hw
  have hO := (env hM).2.2.1.1 a ε r hL F F
  have hpow : ∀ j : ℕ, ∃ (g : RamanujanSelberg.Form F) (d : Fam F), Sph g.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum χ ^ (j + 1)) ∧ OfForm r g d ∧
      d.co w hw = {((((j + 1 : ℕ)) : ℤ) * k, ((j + 1 : ℕ) : ℂ) * (t * Complex.I))} := by
    intro j
    induction j with
    | zero => exact ⟨χ, c, hs, by rw [pow_one]; exact ArtinGaloisProofs.e_core.ae_refl _, hc, by simp [hk]⟩
    | succ j ih =>
      obtain ⟨g, d, hg, hga, hgd, hd⟩ := ih
      obtain ⟨g', hg', -, hg'a⟩ := (ArtinGalois.InducedDatumApproximation.tw_holds F).1 g χ hg hs hn
      obtain ⟨η, hη⟩ := (hO.1 d c).1
      have hof : OfForm r g' η := (hM.compTw a ε r hL F g g' d η hgd hg').2 χ c hn hc hη hg'a
      refine ⟨g', η, hg', ArtinGaloisProofs.e_core.ae_trans hg'a ?_, hof, ?_⟩
      · rw [pow_succ (cuspFormDatum χ) (j + 1)]
        exact hga.mono fun v hv i hi => by simp only [Pi.mul_apply, hv i hi]
      · rw [hη.2.2 w hw, hd, hk]
        simp [tensorComplex]
        push_cast
        constructor <;> ring
  obtain ⟨g, d, hg, hga, hgd, hd⟩ := hpow m
  have hAE : EqAtAlmostAllPlaces (isobaricSumDatum (single g)) (isobaricSumDatum (single χ)) := by
    rw [datS_single, datS_single]
    refine ArtinGaloisProofs.e_core.ae_trans hga ?_
    exact hone.mono fun v hv i hi => by
      rw [pow_succ]; simp only [Pi.mul_apply, hv i hi, Pi.one_apply, one_mul]
  have e := same_ae hM hsmo hL (S := single g) (S' := single χ) (fun _ => hg) (fun _ => hs) hAE
    ((hO.2.2.2.2.2 g d).2 hgd) ((hO.2.2.2.2.2 χ c).2 hc)
  have e' := congrFun (congrFun e w) hw
  rw [hd, hk, Multiset.singleton_inj, Prod.mk.injEq] at e'
  obtain ⟨e1, e2⟩ := e'
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  push_cast at e1 e2
  have k0 : k = 0 := by
    have : (m : ℤ) * k = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · omega
    · exact h
  have t0 : (t : ℂ) * Complex.I = 0 := by
    have : (m : ℂ) * ((t : ℂ) * Complex.I) = 0 := by linear_combination e2
    exact (mul_eq_zero.1 this).resolve_left hm0
  rw [hk, k0, t0]

end ArtinGaloisProofs.infGamS
