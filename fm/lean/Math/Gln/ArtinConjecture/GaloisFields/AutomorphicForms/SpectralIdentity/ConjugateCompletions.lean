import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralIdentity.ConjugatePlaces
import Gln.ArtinConjecture.GaloisFields.Families.CyclicAction.CompletionMaps
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTestSpectralIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt

section cj
variable {k : Fld} [NumberField k] [IsCMField k]

abbrev cc : k ≃+* k := (IsCMField.complexConj k).toRingEquiv

theorem σO_σO (z : 𝓞 k) : σO (σO z) = z := by
  apply RingOfIntegers.ext
  rw [σO_coe, σO_coe, IsCMField.complexConj_apply_apply]

theorem map_conjPlace_asIdeal (w : RamanujanSelberg.Pl k) : (cw w).asIdeal.map (RingOfIntegers.mapRingEquiv (cc (k := k))) = w.asIdeal := by
  show (w.asIdeal.map (σO (k := k))).map (σO (k := k)) = w.asIdeal
  ext y
  simp only [Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    rwa [σO_σO]
  · intro hy
    exact ⟨σO y, ⟨y, hy, rfl⟩, σO_σO y⟩

theorem hvA (w : RamanujanSelberg.Pl k) (x : k) : (cw w).valuation k (cc x) = w.valuation k x :=
  ArtinGaloisProofs.rk_cyc.val_map cc w (cw w) rfl x
theorem hvB (w : RamanujanSelberg.Pl k) (x : k) : w.valuation k (cc x) = (cw w).valuation k x :=
  ArtinGaloisProofs.rk_cyc.val_map cc (cw w) w (map_conjPlace_asIdeal w).symm x

theorem cc_cc (x : k) : cc (cc x) = x := IsCMField.complexConj_apply_apply k x

theorem completionMap_conj_completionMap_conj (w : RamanujanSelberg.Pl k) (y : (cw w).adicCompletion k) :
    ArtinGaloisProofs.rk_cyc.adicCompletionMap cc w (cw w) (hvA w) (ArtinGaloisProofs.rk_cyc.adicCompletionMap cc (cw w) w (hvB w) y) = y := by
  refine (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 k) (K := k) (v := cw w)).induction_on y
    (isClosed_eq ((ArtinGaloisProofs.rk_cyc.continuous_adicCompletionMap _ _ _ _).comp (ArtinGaloisProofs.rk_cyc.continuous_adicCompletionMap _ _ _ _)) continuous_id) ?_
  intro x
  rw [ArtinGaloisProofs.rk_cyc.cmap_algebraMap, ArtinGaloisProofs.rk_cyc.cmap_algebraMap, cc_cc]

theorem conjMap_conjMap (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) :
    ArtinGaloisProofs.rk_cyc.adicCompletionMap cc (cw w) w (hvB w) (ArtinGaloisProofs.rk_cyc.adicCompletionMap cc w (cw w) (hvA w) y) = y := by
  refine (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 k) (K := k) (v := w)).induction_on y
    (isClosed_eq ((ArtinGaloisProofs.rk_cyc.continuous_adicCompletionMap _ _ _ _).comp (ArtinGaloisProofs.rk_cyc.continuous_adicCompletionMap _ _ _ _)) continuous_id) ?_
  intro x
  rw [ArtinGaloisProofs.rk_cyc.cmap_algebraMap, ArtinGaloisProofs.rk_cyc.cmap_algebraMap, cc_cc]

def conjCompletionEquiv (w : RamanujanSelberg.Pl k) : (cw w).adicCompletion k ≃+* w.adicCompletion k :=
  RingEquiv.ofRingHom (ArtinGaloisProofs.rk_cyc.adicCompletionMap cc (cw w) w (hvB w)) (ArtinGaloisProofs.rk_cyc.adicCompletionMap cc w (cw w) (hvA w))
    (RingHom.ext fun y => conjMap_conjMap w y) (RingHom.ext fun y => completionMap_conj_completionMap_conj w y)

theorem conjCompletionEquiv_isSome (w : RamanujanSelberg.Pl k) : (cjE w (conjOf w)).isSome := by
  rw [conjOf_eq]
  unfold cjE
  have h : ∃ e : (cw w).adicCompletion k ≃+* w.adicCompletion k, Continuous e ∧
      ∀ x : k, e (algebraMap k _ x) = algebraMap k _ (IsCMField.complexConj k x) :=
    ⟨conjCompletionEquiv w, ArtinGaloisProofs.rk_cyc.continuous_adicCompletionMap cc (cw w) w (hvB w), fun x => ArtinGaloisProofs.rk_cyc.cmap_algebraMap cc (cw w) w (hvB w) x⟩
  rw [dif_pos h]
  rfl
end cj

theorem conjCompletionIsoExists_holds : ConjCompletionIsoExists := by
  intro H k _ _ k' L K _ _ hS T gc hB g n O hn v h
  exact conjCompletionEquiv_isSome _
end ArtinGaloisProofs.MeanTestSpectralIdentity
