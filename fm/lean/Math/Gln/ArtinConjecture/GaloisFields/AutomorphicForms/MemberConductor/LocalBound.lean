import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.MemberConductor.TowerChain
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.memCondJ
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

section fam
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} {F : Type} [Field F] [NumberField F]

theorem aW_eq_of_parF (hCF : ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {f : RamanujanSelberg.Form F} (hf : Sph f.φ) {φ : Fam F}
    (hφ : OfForm r f φ) {v : RamanujanSelberg.Pl F} {V : WD (lf v) f.n} (hV : HasFiniteLocalParameter r v f.φ V) :
    ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin v) := by
  obtain ⟨h, hh⟩ := (hCF a ε r hL F f hf).2.2 φ hφ
  rw [← ArtinGaloisProofs.EpsilonGammaBounds.aW_cast_eq h V]
  exact ArtinGaloisProofs.EpsilonGammaBounds.aW_eq_of_iso ((hh v V).1 hV)

theorem aW_fin_eq_of_ofForm (hCF : ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {f : RamanujanSelberg.Form F} (hf : Sph f.φ) {φ ψ : Fam F}
    (hφ : OfForm r f φ) (hψ : OfForm r f ψ) (v : RamanujanSelberg.Pl F) :
    ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin v) = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (ψ.fin v) := by
  obtain ⟨h, hh⟩ := (hCF a ε r hL F f hf).2.2 φ hφ
  have hV : HasFiniteLocalParameter r v f.φ (h.symm ▸ φ.fin v : WD (lf v) f.n) := (hh v _).2 (iso_cast h (φ.fin v))
  rw [← aW_eq_of_parF hCF hL hf hφ hV, aW_eq_of_parF hCF hL hf hψ hV]

theorem form_pos {f : RamanujanSelberg.Form F} {φ : Fam F} (h : OfForm r f φ) : 0 < φ.n := h.1 ▸ f.pos

theorem rank_pos {A : RamanujanSelberg.RealIsobaricSum F} (h : 0 < A.rank) : 0 < A.r := by
  rcases Nat.eq_zero_or_pos A.r with h0 | h0
  · exfalso
    have : A.rank = 0 := by
      unfold RamanujanSelberg.RealIsobaricSum.rank
      have e : (Finset.univ : Finset (Fin A.r)) = ∅ := by
        rw [Finset.univ_eq_empty_iff]; rw [h0]; exact Fin.isEmpty'
      rw [e, Finset.sum_empty]
    omega
  · exact h0
end fam

section key
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
variable {K K'' : Type} [Field K] [NumberField K] [Field K''] [NumberField K''] [Algebra K K'']

theorem member (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hC : ArtinGalois.LocalGlobalCompatibilityInputs.Comp) (hCF : ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂) (hCS : ArtinGalois.ConductorsOfSums.CondSumGe)
    (hB : HasWeakBaseChange K K'') (SK : RamanujanSelberg.RealIsobaricSum K) (hSK : IsSum SK) (u'' : RamanujanSelberg.Pl K'') (i : Fin SK.r) (C Mt : ℕ)
    (hCB : ∀ (A : RamanujanSelberg.RealIsobaricSum K) (A' : RamanujanSelberg.RealIsobaricSum K'') (φ : Fam K) (X : Fam K''), IsSum A → IsSum A' →
      EqAtAlmostAllPlaces (isobaricSumDatum A') (res K'' (isobaricSumDatum A)) → OfSum r A φ → OfSum r A' X → φ.n = (SK.f i).n →
      ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin u'') ≤ u''.asIdeal.ramificationIdx (𝓞 K) * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin (u''.under (𝓞 K))) + C)
    (hTop : ∀ A'' : RamanujanSelberg.RealIsobaricSum K'', IsSum A'' → EqAtAlmostAllPlaces (isobaricSumDatum A'') (res K'' (isobaricSumDatum SK)) → ∀ X : Fam K'', OfSum r A'' X →
      ∀ {ι : Type} [Fintype ι] (d : ι → ℕ) (U : ∀ i, LocalCorrespondence.WD (LocalCorrespondence.lf u'') (d i)) (s : ι → ℂ),
        LocalCorrespondence.WD.IsSum U s (X.fin u'') → ∀ i, 0 < d i → Mt ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (U i))
    (U : LocalCorrespondence.WD (LocalCorrespondence.lf (u''.under (𝓞 K))) (SK.f i).n) (hU : HasFiniteLocalParameter r (u''.under (𝓞 K)) (SK.f i).φ U) :
    Mt ≤ u''.asIdeal.ramificationIdx (𝓞 K) * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U + C := by
  have hx : ∀ j, ∃ A' : RamanujanSelberg.RealIsobaricSum K'', IsSum A' ∧ EqAtAlmostAllPlaces (isobaricSumDatum A') (res K'' (isobaricSumDatum (single (SK.f j)))) :=
    fun j => hB _ ⟨fun _ => rfl, fun _ => hSK.2 j⟩
  choose Aj hAj using hx
  have norms_le_uniformBound : IsSum (big Aj) := isSum_big Aj fun j => (hAj j).1
  have hAE : EqAtAlmostAllPlaces (isobaricSumDatum (big Aj)) (res K'' (isobaricSumDatum SK)) := by
    have e1 : isobaricSumDatum (big Aj) = fun v k => ∑ j, isobaricSumDatum (Aj j) v k := funext fun v => funext fun k => isobaricDatum_concat Aj v k
    have e2 : res K'' (isobaricSumDatum SK) = fun w k => ∑ j, res K'' (isobaricSumDatum (single (SK.f j))) w k := by
      funext w k; simp only [res]; rw [isobaricDatum_eq_sum_single_of_unitary hSK.1]
    rw [e1, e2]
    exact ae_sum _ _ fun j => (hAj j).2
  obtain ⟨X, hX⟩ := (hC a ε r hL K'' (big Aj) norms_le_uniformBound.2).1
  obtain ⟨θ, hθ, hθs, -, -⟩ := id hX
  have hall := hTop (big Aj) norms_le_uniformBound hAE X hX
    (fun p => (θ p).n) (fun p => (θ p).fin u'') (fun p => ((big Aj).x p : ℂ)) (hθs u'')
  have hpi : IsSum (single (SK.f i)) := ⟨fun _ => rfl, fun _ => hSK.2 i⟩
  have hrk : (Aj i).rank = (SK.f i).n := by
    rw [rank_eq hpi (hAj i).1 (hAj i).2]
    show ∑ _q : Fin 1, (SK.f i).n = _
    simp
  have hr : 0 < (Aj i).r := rank_pos (hrk ▸ (SK.f i).pos)
  let l : Fin (Aj i).r := ⟨0, hr⟩
  obtain ⟨Xi, hXi⟩ := (hC a ε r hL K'' (Aj i) (hAj i).1.2).1
  obtain ⟨θ', hθ', hθ's, -, -⟩ := id hXi
  have s1 := hCS a ε r hL (LocalCorrespondence.lf u'') (fun q => (θ' q).n) (fun q => (θ' q).fin u'') _ (Xi.fin u'') (hθ's u'') l
  set p := finSigmaFinEquiv (n := fun j => (Aj j).r) ⟨i, l⟩ with hp
  have hfp : (big Aj).f p = (Aj i).f l := big_f Aj i l
  have hθp : OfForm r ((Aj i).f l) (θ p) := hfp ▸ hθ p
  have s2 := hall p (form_pos (hθ p))
  have s3 := aW_fin_eq_of_ofForm hCF hL ((hAj i).1.2 l) hθp (hθ' l) u''
  obtain ⟨φ0, hφ0⟩ := (hC a ε r hL K (single (SK.f i)) hpi.2).1
  obtain ⟨θ0, hθ0, -, -, -⟩ := id hφ0
  have hf0 : OfForm r (SK.f i) (θ0 ⟨0, Nat.one_pos⟩) := hθ0 _
  have s4 := hCB (single (SK.f i)) (Aj i) (θ0 ⟨0, Nat.one_pos⟩) Xi hpi (hAj i).1 (hAj i).2
    (ofSum_single hf0) hXi (hf0.1.symm)
  have s5 := aW_eq_of_parF hCF hL (hSK.2 i) hf0 hU
  rw [s5]
  omega
end key
end ArtinGaloisProofs.memCondJ
