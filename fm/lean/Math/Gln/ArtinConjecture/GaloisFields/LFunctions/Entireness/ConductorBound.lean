import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.EntireDualForm
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.GammaQuotient
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonIndependence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par ArtinGalois.EntirenessBoundedConductor

namespace ArtinGaloisProofs.ConductorBound₃

theorem fin_above {k K : Fld} [NumberField k] [NumberField K] (hkK : k ≤ K) (S : Finset (RamanujanSelberg.Pl k)) :
    letI := ArtinGalois.alg hkK
    {u : RamanujanSelberg.Pl K | u.under (𝓞 k) ∈ S}.Finite := by
  letI := ArtinGalois.alg hkK
  refine (S.finite_toSet.biUnion fun v _ =>
    @Set.toFinite _ {u : RamanujanSelberg.Pl K | u.under (𝓞 k) = v} (ArtinGaloisProofs.e_e51.finite_over v)).subset ?_
  intro u hu
  exact Set.mem_biUnion hu rfl

theorem sph_all {k K : Fld} [NumberField k] [NumberField K] (hkK : k ≤ K) {S : Finset (RamanujanSelberg.Pl k)}
    {t : {w : RamanujanSelberg.Pl k // w ∉ S} → Multiset ℂ} {SK : RamanujanSelberg.RealIsobaricSum K} (h : ArtinGalois.EntirenessBoundedConductor.IsBC hkK t SK) (i : Fin SK.r) :
    ArtinGalois.Aut.Sph (SK.f i).φ := by
  letI := ArtinGalois.alg hkK
  have hae : ∀ᶠ u : RamanujanSelberg.Pl K in cofinite, u.under (𝓞 k) ∉ S := (fin_above hkK S).compl_mem_cofinite
  filter_upwards [h, hae] with u h1 h2
  obtain ⟨b, hb, -⟩ := h1 ⟨u.under (𝓞 k), h2⟩ rfl
  exact ⟨b i, hb i⟩

theorem cond_bd {k K : Fld} [NumberField k] [NumberField K] (hkK : k ≤ K) (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (g : RamanujanSelberg.Form K) (hg : ArtinGalois.Aut.Sph g.φ)
    (Sd : Finset (RamanujanSelberg.Pl k)) :
    letI := ArtinGalois.alg hkK
    ∃ c : ℕ, ∀ u : RamanujanSelberg.Pl K, u.under (𝓞 k) ∈ Sd → ∀ U : LocalCorrespondence.WD (LocalCorrespondence.lf u) g.n, ArtinGalois.Aut.HasFiniteLocalParameter r u g.φ U →
      ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U ≤ c := by
  letI := ArtinGalois.alg hkK
  obtain ⟨ψ, hψ⟩ := ArtinGaloisProofs.EpsilonGammaBounds.ofForm_ex hT.comp hL hg
  obtain ⟨hn, hp⟩ := (hT.compF a ε r hL K g hg).2.2 ψ hψ
  have hfin := fin_above hkK Sd
  refine ⟨∑ u ∈ hfin.toFinset, ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (ψ.fin u), fun u hu U hU => ?_⟩
  rw [← ArtinGaloisProofs.EpsilonGammaBounds.aW_cast_eq (ε := ε) hn, ArtinGaloisProofs.EpsilonGammaBounds.aW_eq_of_iso ((hp u U).1 hU)]
  exact Finset.single_le_sum (f := fun u => ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (ψ.fin u)) (fun _ _ => Nat.zero_le _)
    (hfin.mem_toFinset.2 hu)

end ArtinGaloisProofs.ConductorBound₃

theorem ArtinGalois.InducedOftenGood.conductorBound₃_holds : ArtinGalois.InducedOftenGood.EntireOfFixedDualMatch := by
  unfold ArtinGalois.InducedOftenGood.EntireOfFixedDualMatch
  intro hM hR _ htemperedMember hT hMain hG hMS hC hE hA k k' L K _ _ _ _ hS T Tw hk hd
  obtain ⟨-, -, ⟨a, ε, r, hL⟩, -⟩ := hMain.llc
  obtain ⟨Bv, hBs, hBn, -, e₁, h1⟩ := hM htemperedMember hT hMain hG hMS hC hE hA k k' L K hS T Tw hk hd a ε r hL
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.ConductorBound₃.cond_bd (hS.le1.trans hS.le2) hT hL Bv hBs Tw.Sd
  obtain ⟨e₂, h2⟩ := hR hT hMain hG hMS hC hE hA k k' L K hS T Tw hk hd a ε r hL c
  refine ⟨max e₁ e₂, fun e he t ht => ?_⟩
  obtain ⟨SK, m, cc, η, SKp, -, hbc, hp, -, Φ, hΦ, heq⟩ := h1 e (le_of_max_le_left he) t ht
  have hEx : ∀ i, ∃ E : ℂ → ℂ, ArtinGalois.AutomorphicAnalyticInputs.IsFin (η i) 1 E := fun i => by
    obtain ⟨hf, hrs⟩ := hp i
    obtain ⟨E, hE, -⟩ := (hT.rankinSelbergFinitePart₂ a ε r hL K (SK.f (cc i)) Bv (η i) hf hBs hrs).1
      (fun y => h2 e (le_of_max_le_right he) t ht SK (ArtinGaloisProofs.ConductorBound₃.sph_all _ hbc) hbc (cc i) Bv hBs hBn hc y)
    exact ⟨E, hE⟩
  choose E hE using hEx
  refine ⟨fun u => ∏ i, (E i (1 / 2 + u) * ∏ v ∈ SKp, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u)), ?_, fun u hu => ?_⟩
  · have hs : Differentiable ℂ (fun u : ℂ => 1 / 2 + u) := differentiable_id.const_add _
    refine Differentiable.fun_finsetProd fun i _ => ?_
    exact ((hE i).1.comp hs).mul
      (Differentiable.fun_finsetProd fun v _ => (ArtinGaloisProofs.FunctionalEquationGammaDivision.differentiable_inverseLFactor₂ _ _).comp hs)
  · obtain ⟨x, hx, hLs⟩ := heq u hu
    rw [hLs]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hre : 1 < (1 / 2 + u).re := by
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
      linarith
    obtain ⟨y, hy, hEy⟩ := (hE i).2 Φ hΦ (1 / 2 + u) hre
    simp only [Pi.one_apply, one_mul] at hEy
    rw [hEy, (hx i).unique hy]
