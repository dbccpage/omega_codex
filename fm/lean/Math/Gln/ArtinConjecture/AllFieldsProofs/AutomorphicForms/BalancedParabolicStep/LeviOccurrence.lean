import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.LeviOccurrenceStatement
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.OccurrenceLemmas
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.FactorActions
set_option autoImplicit false
noncomputable section
open scoped Classical
open AdelicSymplecticBasics (Pl)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅)
open AutomorphicCohomology (TS principalLevel₂ coefficientCohomology matRep standardParabolic)
open ArtinAllFieldsLemmas.OccurrenceLemmas

set_option maxHeartbeats 800000 in
theorem ArtinAllFieldsProofs.P3_11.coreB1_holds : ArtinAllFieldsProofs.P3_11.CoreB1 := by
  unfold ArtinAllFieldsProofs.P3_11.CoreB1
  intro hCoh hLy hPolG hGradedProductAnnihilation hLvE hLevi hModEx hHWD hProdB E _ _ a b σ' S m A l W θ k ha hb hm hA hW hnd
  by_contra hcon
  apply hnd
  obtain ⟨aA, aB, B, hAs, hBs, hB1, hB2, hinl, hinr⟩ := setup (E := E) S m hm a b
  have hφ := ArtinGaloisProofs.t5_step.satIsSat (E := E) S a b
  have hInt := ArtinGaloisProofs.t5_step.SatakeIsobaricSum.sat_integral (AutomorphicCohomology.ParabolicPrincipalLevel.parabolicSatakeMap (E := E) S a b) hφ
  obtain ⟨ι, pj, κ, _, _, π, sec, ad, u, U, W', -, -, -, -, -, -, hLv, hK⟩ :=
    hLevi hCoh hPolG hLvE E S m a b σ' (AutomorphicCohomology.ParabolicPrincipalLevel.parabolicSatakeMap S a b) A B l W hm hφ hA hW hinl hinr
  choose δ'' iF iD W'' z hMod hA1 hA2 using hModEx E a b l κ U W' hLv
  letI := iF
  letI := iD
  have hdies : ∀ θ' : MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ →ₐ[ℂ] ℂ,
      θ'.comp (AutomorphicCohomology.ParabolicPrincipalLevel.parabolicSatakeMap S a b) = θ → ∀ i : Fin (k + 1), LocalisationVanishes (RingHom.ker θ')
        (coefficientCohomology B (matRep ((W'' i.val).comp ((MonoidHom.id _).prodMap (standardParabolic E b σ').subtype)))
          ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ').subtype)) (k - i.val)) := by
    intro θ' hθ' i
    obtain ⟨r, l₁, l₂, p, s, hsum, hps, hint⟩ := hHWD E a b (δ'' i.val) (W'' i.val) (hA1 i.val) (hA2 i.val)
    refine dies_of_summands hCoh B θ' _ _ (fun j => (l₁ j).δ × (l₂ j).δ)
      (fun j => (kronHom (wHom (l₁ j)) (wHom (l₂ j))).comp ((MonoidHom.id _).prodMap (standardParabolic E b σ').subtype))
      p s hsum (fun j g => (hint j _).1) (fun j g => (hint j _).2) _ fun j => ?_
    refine hProdB hGradedProductAnnihilation E S m a b σ' aA aB B (l₁ j).δ (l₂ j).δ (wHom (l₁ j)) (wHom (l₂ j))
      (kronHom (wHom (l₁ j)) (wHom (l₂ j))) θ' (k - i.val) hB1 hB2 (kronHom_apply _ _) fun q hq => ?_
    by_contra hno
    rw [not_or] at hno
    refine hcon ⟨AutomorphicCohomology.ParabolicPrincipalLevel.parabolicSatakeMap S a b, θ', aA, aB, κ, inferInstance, inferInstance, U, W', i.val, q, k - i.val - q,
      δ'' i.val, iF i.val, iD i.val, W'' i.val, z i.val, l₁ j, l₂ j, wHom (l₁ j), wHom (l₂ j), p j, s j,
      hφ, hθ', hAs, hBs, hLv, by have := i.2; omega, hMod i.val, hps j, wHom_ent _, wHom_ent _,
      fun g => (hint j g).1, fun hd => hno.1 ?_, hno.2⟩
    exact dies_of_restrict_top hCoh aA _ (wHom (l₁ j)) (rationalToAdelicGL₅ E a) (standardParabolic E a ∅) (AutomorphicCohomology.ParabolicPrincipalLevel.parS_empty_eq_top E a) q hd
  obtain ⟨t, ht, hk⟩ := hLy (TS S (a + b)) (MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ)
    (∀ i : Fin (k + 1), coefficientCohomology B (matRep ((W'' i.val).comp ((MonoidHom.id _).prodMap (standardParabolic E b σ').subtype)))
      ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ').subtype)) (k - i.val))
    (AutomorphicCohomology.ParabolicPrincipalLevel.parabolicSatakeMap S a b) θ hInt fun θ' hθ' => dies_pi₂ θ' _ (hdies θ' hθ')
  refine ⟨t ^ (k + 1), fun h0 => ht ?_, hK t k fun i b' hib => ?_⟩
  · have := RingHom.mem_ker.1 h0
    rw [map_pow] at this
    exact eq_zero_of_pow_eq_zero this
  · obtain rfl : b' = k - i := by omega
    refine ⟨δ'' i, iF i, iD i, W'' i, z i, hMod i, fun x => ?_⟩
    have := congrFun (hk (Pi.single ⟨i, by omega⟩ x)) ⟨i, by omega⟩
    rw [Pi.smul_apply, Pi.single_eq_same] at this
    exact this
