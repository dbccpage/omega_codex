import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.TransportStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.IwahoriLevel
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open TotallyRealModularity (hp2 pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.ModelFieldAutomorphy
open TotallyRealModularity.Se

theorem inf_eq_half_of_complexParameter {k : Type} [Field k] [NumberField k] [IsCMField k] (π : Cusp k (Fin 2))
    (h : ∀ w, π.parC w = {(1, 0), (-1, 0)}) (τ : k →+* ℂ) : π.inf τ = {1 / 2, -1 / 2} := by
  unfold Cusp.inf
  rw [dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))]
  split_ifs
  · rw [h]; simp [AutomorphicRepresentationsGL.pz]
  · rw [h]; simp [AutomorphicRepresentationsGL.antiholomorphicExponents]; norm_num; exact Multiset.cons_swap _ _ 0

theorem upG (tr : RamanujanSelberg.Tr) (up : RamanujanSelberg.Up) : UpG := by
  intro K _ _ _ k _ _ σ τ e M p _ ρ R Y ι π B hY hW hB
  obtain ⟨pl, hpl, hT⟩ := tr K k σ.symm
  obtain ⟨π', hn, hinf, hv⟩ := hT ⟨⟨2, π⟩, two_pos, hW.1⟩
  obtain ⟨f, hfn, hsat, hfi⟩ := up K π'
  have hn' : π'.1.1 = 2 := hn
  refine ⟨f, ⟨hfn.trans hn', fun τ' => ?_⟩, ?_⟩
  · have h1 := hinf (τ'.comp (σ : k →+* K))
    have h2 : (τ'.comp (σ : k →+* K)).comp (σ.symm : K →+* k) = τ' := by ext; simp
    rw [h2] at h1
    have := hfi τ'
    have h3 : RamanujanSelberg.inf (⟨⟨2, π⟩, two_pos, hW.1⟩ : AutomorphicRepresentationsGL.UC k) (τ'.comp (σ : k →+* K)) = {1 / 2, -1 / 2} :=
      inf_eq_half_of_complexParameter π hW.2.1 _
    have e1 : π'.1.2.inf τ' = {1 / 2, -1 / 2} := h1.trans h3
    rw [e1] at this; exact this
  · let f0 : 𝓞 K ≃+* 𝓞 k := RingOfIntegers.mapRingEquiv σ.symm
    have ev : ∀ᶠ u : TotallyRealModularity.Pl k in cofinite, ∀ p ∈ B, p.Prime → (p : 𝓞 k) ∉ u.asIdeal :=
      LocalLanglandsCorrespondence.pg.ev_of_off fun P hP o p hp pr m => o p hp pr (by
        have m' : (p : 𝓞 k) ∈ P.under (𝓞 k) := m
        rwa [Ideal.under_def, Ideal.mem_comap, map_natCast] at m')
    filter_upwards [(ArtinSatoTate.Tr.plE f0).injective.tendsto_cofinite.eventually ev] with v hv0 Φ
    set u : TotallyRealModularity.Pl k := ArtinSatoTate.Tr.plE f0 v with hu0
    have off : ∀ P : Ideal Zb, P.under (𝓞 k) = u.asIdeal → Off B P := fun P hu p hp pr m => hv0 p hp pr (by
      rw [← hu, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact m)
    have sph : (π.loc u).Sph := by
      have ov : (WeilDeligneTheory.ptV k u).P.under (𝓞 k) = u.asIdeal := (WeilDeligneTheory.ptV k u).ov
      obtain ⟨⟨hP, hs⟩, -⟩ := hB (WeilDeligneTheory.ptV k u).P (WeilDeligneTheory.ptV k u).max (off _ ov)
      rwa [HilbertGaloisRepresentation.ContragredientRepresentation.pt_v (L := k) _ hP ov] at hs
    have hplu : pl u = v := by
      refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
      rw [hpl]
      show f0.symm (RingOfIntegers.mapRingHom (σ.symm : K →+* k) x) ∈ v.asIdeal ↔ x ∈ v.asIdeal
      have : f0.symm (RingOfIntegers.mapRingHom (σ.symm : K →+* k) x) = x := by ext; simp [f0]
      rw [this]
    obtain ⟨hs1, hs2, -⟩ := hv u
    have hS := hsat (pl u) (hs1.2 sph)
    have e2 : RamanujanSelberg.satR π'.1.2 (pl u) = RamanujanSelberg.satR π u := hs2 sph
    rw [e2, hplu] at hS
    have hc : Multiset.card (RamanujanSelberg.satR π u) = 2 := hS.1.trans (hfn.trans hn')
    obtain ⟨α, β, hab⟩ := Multiset.card_eq_two.1 hc
    have hp1 := TotallyRealModularity.IwahoriLevelLocal.sat_prod π hW.2.2 u sph
    have := Φ.prime
    have hu := HilbertGaloisRepresentation.ContragredientRepresentation.under_Pm_eq σ.symm τ.symm (h_of M) (v' := u) rfl Φ.P Φ.lies
    have hm := HilbertGaloisRepresentation.ContragredientRepresentation.isMaximal_of_under_eq _ hu
    have hpv := HilbertGaloisRepresentation.ContragredientRepresentation.pt_v _ hm hu
    have hqq := HilbertGaloisRepresentation.ContragredientRepresentation.residueCard_eq_absNorm₁₁ _ hu
    obtain ⟨-, -, fr⟩ := hB _ hm (off _ hu)
    have h0 := tr_hp (fr _ (HilbertGaloisRepresentation.ContragredientRepresentation.T_frob σ.symm τ.symm (h_of M) rfl Φ))
    rw [hpv, hqq] at h0
    have h6 := h0.trans (congrArg ι (tr_gen M hY Φ.σ))
    change _ * (RamanujanSelberg.satR π u).sum = _ at h6
    have hq : Ideal.absNorm u.asIdeal = TotallyRealModularity.q v := ArtinSatoTate.Tr.absNorm_comap f0 v.asIdeal
    rw [hab] at hp1 hS h6
    refine ⟨α, β, hS, by simpa using hp1, ?_⟩
    rw [← h6, ← hq]; simp
end ModularityOverCMFields.ModelFieldAutomorphy
