import Gln.ArtinConjecture.GaloisFields.LFunctions.ConductorTower.TrivialRestriction
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.condJ
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

theorem boundK (htemperedMember : ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces) (hC : ArtinGalois.BoundedStepLemmas.StepCond) (hE : ArtinGalois.BoundedStepLemmas.StepEx) (hTop : ArtinGalois.BoundedStepLemmas.TopSupp)
    (hI : ArtinGalois.RamifiedPlaceBounds.RamifiedBaseChangeInputs) {k k' L K : DworkFamily.St.Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
    (hS : ArtinGalois.FieldTowers.Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : ArtinGalois.FieldTowers.Tower2 k) (hB : ArtinGalois.FieldTowers.BaseField' k)
    (hd : T.d < Tw.N) {a₀ : LocalCorrespondence.ArtinMapFamily} {ε₀ : LocalCorrespondence.EpsilonFactorFunction} {r₀ : LocalCorrespondence.Rec} (hL₀ : LocalCorrespondence.IsLocalLanglandsData a₀ ε₀ r₀) :
    ∃ e₁ C : ℕ, ∀ e ≥ e₁, ∀ t, ArtinGalois.InducedOftenGood.IsMemberWithWeakBaseChange hS Tw e t →
      ∀ SK : RamanujanSelberg.RealIsobaricSum K, (∀ i, Sph (SK.f i).φ) → ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK →
      ∀ X : Fam K, OfSum r₀ SK X → ∀ u : RamanujanSelberg.Pl K,
      (letI := ArtinGalois.alg (hS.le1.trans hS.le2); HeightOneSpectrum.under (𝓞 k) u ∈ Tw.S ∪ T.Sig) →
      ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε₀ (X.fin u) ≤ βf (hS.le1.trans hS.le2) Tw.Sd Tw.N e u + C := by
  have hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main := hI.2.1
  obtain ⟨K'', hK, hnf, htow, C₀, hC₀⟩ := hTop hI k k' L K hS T Tw hB hd
  obtain ⟨e₁, he₁⟩ := hC₀ 0
  refine ⟨e₁, ?_⟩
  letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  letI := ArtinGalois.alg hK
  letI := ArtinGalois.alg ((hS.le1.trans hS.le2).trans hK)
  haveI hst : IsScalarTower k K K'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsTotallyComplex K := isTotallyComplex_of_algebra k K
  set Q : Set (RamanujanSelberg.Pl K) := {v | HeightOneSpectrum.under (𝓞 k) v ∈ Tw.S ∪ T.Sig} with hQdef
  have hQ : Q.Finite := over_fin (F' := K) ((Tw.S ∪ T.Sig : Finset (RamanujanSelberg.Pl k)) : Set (RamanujanSelberg.Pl k)) (Finset.finite_toSet _)
  set β : ℕ → RamanujanSelberg.Pl K → ℕ := fun e v => βf (hS.le1.trans hS.le2) Tw.Sd Tw.N e v with hβ
  set D : ℕ → Dat K → Prop := fun e d => ∃ t, ArtinGalois.InducedOftenGood.IsMemberWithWeakBaseChange hS Tw e t ∧ ∃ SK : RamanujanSelberg.RealIsobaricSum K,
    (∀ i, Sph (SK.f i).φ) ∧ ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK ∧ d = isobaricSumDatum SK with hD
  refine chain (K := K) (L := K'') (fun F _ _ _ => UniformConductorBound K F D e₁ Tw.N β Q ε₀ r₀) _ ?_ ?_ ?_ ?_ htow
  · intro F F' _ _ _ _ _ _ _ _ hG hp hB'
    exact uniformConductorBound_descend hC hE hM hL₀ (isTotallyComplex_of_algebra K F) hG hp hQ hB'
  · intro F' _ _ _ hG hp hyp248
    obtain ⟨C', hC'⟩ := hyp248
    obtain ⟨C, hCs⟩ := step0 (F := K) (F' := F') hC hL₀ inferInstance hG hp Tw.N Q hQ
    refine ⟨C' + C, fun e he t hmem SK hsph hbc X hX u hu => ?_⟩
    have hU := ArtinGaloisProofs.entLocA.isobaric_unitary_of_isBC_of_memBC htemperedMember hS Tw e t hmem SK hbc
    have hSum : IsSum SK := ⟨hU, hsph⟩
    have hrk := ArtinGaloisProofs.entLocA.rank_eq hS Tw e t hmem SK hbc
    obtain ⟨A', hA', hAE'⟩ := hE K F' inferInstance hG hp SK hSum
    obtain ⟨X', hX'⟩ := (hM.comp a₀ ε₀ r₀ hL₀ F' A' hA'.2).1
    have hrk' : A'.rank = Tw.N := (ArtinGalois.CharacterRestrictionTraces.rankEq_holds K F' SK A' hSum hA' hAE').trans hrk
    exact hCs (β e) C' SK A' X X' hSum hA' hAE' hX hX' ((sum_rank hX).trans hrk)
      (fun w hw => hC' e he (isobaricSumDatum SK) ⟨t, hmem, SK, hsph, hbc, rfl⟩ A' hA' hrk' hAE' X' hX' w hw) u hu
  · intro hbt
    have hle : K'' ≤ K := by
      intro x hx
      have h1 : (⟨x, hx⟩ : K'') ∈ (⊥ : IntermediateField K K'') := hbt ▸ IntermediateField.mem_top
      obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 h1
      have h2 : (y : DworkFamily.St.Qb) = x := congrArg Subtype.val hy
      rw [← h2]; exact y.2
    have heq : K'' = K := le_antisymm hle hK
    subst heq
    refine ⟨C₀, fun e he t hmem SK hsph hbc X hX u hu => ?_⟩
    have hU := ArtinGaloisProofs.entLocA.isobaric_unitary_of_isBC_of_memBC htemperedMember hS Tw e t hmem SK hbc
    have hSum : IsSum SK := ⟨hU, hsph⟩
    have hAE : EqAtAlmostAllPlaces (isobaricSumDatum SK) (res K'' (isobaricSumDatum SK)) :=
      Filter.Eventually.of_forall fun w m _ => (res_refl hK (isobaricSumDatum SK) w m).symm
    exact (he₁ e he t hmem SK hsph hbc SK hSum hAE a₀ ε₀ r₀ hL₀ X hX u (Finset.mem_union.1 hu)).2.1
  · refine ⟨C₀, fun e he d hd A hA _ hAE X hX u hu => ?_⟩
    obtain ⟨t, hmem, SK, hsph, hbc, rfl⟩ := hd
    have hu' : HeightOneSpectrum.under (𝓞 k) u ∈ Tw.S ∨ HeightOneSpectrum.under (𝓞 k) u ∈ T.Sig := by
      rw [← under_under (K := k) (F := K) u]
      exact Finset.mem_union.1 hu
    have hb := (he₁ e he t hmem SK hsph hbc A hA hAE a₀ ε₀ r₀ hL₀ X hX u hu').2.1
    rw [← under_under (K := k) (F := K) u, ram_tower (K := k) (F := K) u] at hb
    refine hb.trans (Nat.add_le_add_right (le_of_eq ?_) _)
    simp only [hβ, βf]
    split_ifs <;> ring
end ArtinGaloisProofs.condJ
