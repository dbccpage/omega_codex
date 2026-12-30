import Gln.ArtinConjecture.GaloisFields.RealGroups.CohomologicalWeights.CohomologicalForm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.HeckeEquivariant
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.Induction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.pipar
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel

theorem sat_pi {K : Type} [Field K] [NumberField K] {n : ℕ} (e : RamanujanSelberg.G K n ≃ₜ* RamanujanSelberg.GK K n) (he : RamanujanSelberg.IsAdelicModelComparison e)
    (φ : RamanujanSelberg.G K n → ℂ) (Pi : AutomorphicRepresentationsGL.Cusp K (Fin n)) (hRel : ArtinGalois.AutomorphyLiftingGlobalData.Rel e φ Pi) (A : RamanujanSelberg.Pl K → Multiset ℂ)
    (hA : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v φ (A v)) : ∀ᶠ v in cofinite, RamanujanSelberg.satR Pi v = A v := by
  obtain ⟨ψ, hψ, hψ0⟩ := (LocalHarmonicAnalysis.flathAll K n Pi).ne
  have hsp := hRel.2 ψ hψ
  have h1 := ArtinGaloisProofs.B3span.eventually_satake_of_mem_spanOfForm hsp
  have h2 := ArtinGaloisProofs.FormToCuspidalRepresentation.sat_fin e he Pi hψ
  have h0 : (fun g => ψ (e g)) ≠ 0 := fun h => hψ0 (funext fun g => by
    have := congrFun h (e.symm g)
    simpa using this)
  filter_upwards [h1, h2, hA] with v a1 a2 a3
  exact ArtinGaloisProofs.FormToCuspidalRepresentation.sat_uniq h0 a2 (a1 _ a3)

theorem pi_wt (hP : CuspidalCohomologyHypothesesFlath) {B : Base} (D : Datum B) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V]
    [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V) (hσ : ArtinGalois.RCt.IsWt wt σ) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K))
    (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N) (hLev : Lev D U Uw S)
    (hsph : Sph f.φ) (hsat : ∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) (hocc : ∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥)
    (e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N) (Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N)) (he : RamanujanSelberg.IsAdelicModelComparison e)
    (hRel : ArtinGalois.AutomorphyLiftingGlobalData.Rel e (hn ▸ f.φ) Pi) : Pi.Wt wt := by
  obtain ⟨g, U', Uw', -, hLev', hK', -, ⟨eH, hmap, -⟩, -⟩ := levConjH_holds D σ U Uw S A hLev
  have hocc' : ∃ i, GeneralisedHeckeEigenspace₂ D U' σ S A i ≠ ⊥ := by
    obtain ⟨i, hi⟩ := hocc
    refine ⟨i, fun h => hi ?_⟩
    rw [← hmap i] at h
    refine eq_bot_iff.2 fun x hx => ?_
    have hx' : eH i x ∈ (GeneralisedHeckeEigenspace₂ D U σ S A i).map (eH i : _ →ₗ[ℂ] _) := Submodule.mem_map_of_mem hx
    rw [h, Submodule.mem_bot] at hx'
    rw [Submodule.mem_bot]
    exact (eH i).map_eq_zero_iff.1 hx'
  obtain ⟨Pi', hW', hs'⟩ := coh_form hP D wt σ hσ U' Uw' S f A hn hLev' hK' hsph hsat hocc'
  have hN0 : 0 < D.N := hn ▸ f.pos
  have hfin : S.Finite := hLev.2.1
  have hs : ∀ᶠ v in cofinite, RamanujanSelberg.satR Pi v = A v := by
    obtain ⟨n0, hp, φ, hφ⟩ := f
    change n0 = D.N at hn
    subst hn
    refine sat_pi e he φ Pi hRel A ?_
    filter_upwards [hfin.eventually_cofinite_notMem] with v hv
    exact hsat v hv
  have hR := RamanujanSelberg.strongMultiplicityOneSatake_holds D.K D.N Pi Pi' hN0 (by filter_upwards [hs, hs'] with v h1 h2; rw [h1, h2])
  have hEq : Pi = Pi' := BaseChangeAndInduction.Main.strongMultiplicityOne_holds₃ D.K D.N Pi Pi' (Eventually.of_forall fun v => (hR v).1)
  rw [hEq]; exact hW'

end ArtinGaloisProofs.pipar
