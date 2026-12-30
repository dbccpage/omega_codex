import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.CuspidalSupports
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.topSupp

theorem fin_above {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    (S : Finset (RamanujanSelberg.Pl k)) : {u : RamanujanSelberg.Pl K | u.under (𝓞 k) ∈ S}.Finite := by
  have hv : ∀ v : RamanujanSelberg.Pl k, {u : RamanujanSelberg.Pl K | u.under (𝓞 k) = v}.Finite := fun v => by
    refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)).preimage
      (f := IsDedekindDomain.HeightOneSpectrum.asIdeal)
      fun _ _ _ _ e => IsDedekindDomain.HeightOneSpectrum.ext e).subset ?_
    intro u hu
    have h : u.asIdeal.under (𝓞 k) = v.asIdeal := by rw [← hu]; rfl
    exact ⟨u.isPrime, ⟨h.symm⟩⟩
  refine (S.finite_toSet.biUnion (t := fun v => {u : RamanujanSelberg.Pl K | u.under (𝓞 k) = v}) fun v _ => hv v).subset ?_
  intro u hu
  simp only [Set.mem_iUnion]
  exact ⟨_, Finset.mem_coe.2 hu, rfl⟩

end ArtinGaloisProofs.topSupp

theorem ArtinGalois.TopFieldSupport.topSuppR3_holds : ArtinGalois.TopFieldSupport.TopSuppR3 := by
  unfold ArtinGalois.TopFieldSupport.TopSuppR3
  intro htemperedMember hX16 hS2c hFin hLow hUp hTF hLC
  unfold ArtinGalois.BoundedStepLemmas.TopSupp
  intro ins k k' L K _ _ _ _ hS T Tw hB hd
  obtain ⟨K'', hK, hNF, hTow, hsupp⟩ := hTF ins hX16 hS2c hFin k k' L K hS T Tw hB hd
  refine ⟨K'', hK, hNF, hTow, ?_⟩
  let _ := ArtinGalois.alg hK
  let _ := ArtinGalois.alg ((hS.le1.trans hS.le2).trans hK)
  obtain ⟨e₀, hsupp⟩ := hsupp
  have hPf : {u : RamanujanSelberg.Pl K'' | u.under (𝓞 k) ∈ Tw.S ∪ T.Sig}.Finite := ArtinGaloisProofs.topSupp.fin_above _
  choose j hj using hsupp
  have hlc := fun u (hu : u.under (𝓞 k) ∈ Tw.S ∨ u.under (𝓞 k) ∈ T.Sig) =>
    hLC ins htemperedMember hLow hUp k k' L K hS T Tw hB hd K'' ((hS.le1.trans hS.le2).trans hK) u hu (j u hu) (hj u hu).1
  choose C hC using hlc
  let Cf : RamanujanSelberg.Pl K'' → ℕ := fun u =>
    if hu : (u.under (𝓞 k) ∈ Tw.S ∨ u.under (𝓞 k) ∈ T.Sig) then C u hu else 0
  refine ⟨hPf.toFinset.sup Cf, fun M => ?_⟩
  have hE := fun u (hu : u.under (𝓞 k) ∈ Tw.S ∨ u.under (𝓞 k) ∈ T.Sig) => hC u hu M
  choose E hE using hE
  let Ef : RamanujanSelberg.Pl K'' → ℕ := fun u =>
    if hu : (u.under (𝓞 k) ∈ Tw.S ∨ u.under (𝓞 k) ∈ T.Sig) then E u hu else 0
  refine ⟨max e₀ (hPf.toFinset.sup Ef), ?_⟩
  intro e he t hmem SK hsph hbc A'' hA hAE a ε r hL X hX u hu
  have huP : u ∈ hPf.toFinset := by
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_union]; exact hu
  obtain ⟨f, hf⟩ := hmem.1
  obtain ⟨σ, hσ, h, hres, hsum⟩ :=
    (hj u hu).2 e (le_trans (le_max_left _ _) he) t hmem f hf SK hsph hbc A'' hA hAE a ε r hL X hX
  have hEu : E u hu ≤ e := by
    refine le_trans ?_ (le_trans (le_max_right _ _) he)
    have := Finset.le_sup (f := Ef) huP
    simpa [Ef, hu] using this
  have hCu : C u hu ≤ hPf.toFinset.sup Cf := by
    have := Finset.le_sup (f := Cf) huP
    simpa [Cf, hu] using this
  obtain ⟨hb, hc, hl⟩ := hE u hu e hEu t f hf a ε r hL σ hσ X.n (X.fin u) h hres hsum
  exact ⟨hb, hc.trans (by omega), hl⟩
