import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.VanishingComponents
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestSpectralIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt

def ChosenPlacesDisjointSplit : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O =>
  (∀ v v' : (places k).V, v ≠ v' → v.1 ≠ v'.1 ∧ v.1 ≠ conjOf v'.1 ∧ conjOf v.1 ≠ v'.1 ∧ conjOf v.1 ≠ conjOf v'.1) ∧
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ v ∈ (W0 T Tw n gc).S, (places k).split v

def ConjCompletionIsoExists : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (v : (places k).V) (h : (places k).split v),
  (cjE (g.Qs v h).w (conjOf (g.Qs v h).w)).isSome

theorem reducedSubspace_one {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (w : RamanujanSelberg.Pl k)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ) (h : (cjE w (conjOf w)).isSome) :
    ConjugateWhittakerFunction w Wf 1 = Wf (conjOf w) 1 := by
  unfold ConjugateWhittakerFunction
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h
  rw [he]
  simp only [map_one]

theorem prod (hPB : ChosenPlacesDisjointSplit) (hCJ : ConjCompletionIsoExists) (hBU : LocalValueUnique) : ArtinGalois.AutomorphicHeckeAnalysis.Mt.Prod := by
  intro H k _ _ k' L K _ _ hS T gc hB g n O hn
  refine ⟨0, fun κ _ Tw hTw S => ⟨∅, fun i f Φs Φi hL Sg hLg τ Wf hW => ?_⟩⟩
  obtain ⟨hdis, hspl⟩ := hPB H k k' L K hS T gc hB g n O hn
  obtain ⟨hU1, hU2⟩ := hBU H k k' L K hS T gc hB g n O hn Tw hTw i τ
  set t : (places k).V → Finset (RamanujanSelberg.Pl k) := fun v => {v.1, conjOf v.1} with ht
  have hsupp : Function.mulSupport (fun w : RamanujanSelberg.Pl k => Wf w 1) ⊆ ↑(Sg.biUnion t) := by
    intro w hw
    by_contra hA
    apply hw
    refine (hW.1 w fun v hv => ?_).1
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, not_exists, not_and] at hA
    have := hA v hv
    simp only [ht, Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
  have hpd : (↑Sg : Set (places k).V).PairwiseDisjoint t := by
    intro v _ v' _ hne
    obtain ⟨a1, a2, a3, a4⟩ := hdis v v' hne
    simp only [ht, Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw hw'
    rcases hw with rfl | rfl <;> rcases hw' with h' | h'
    · exact a1 h'
    · exact a2 h'
    · exact a3 h'
    · exact a4 h'
  rw [Finset.prod_biUnion hpd]
  apply Finset.prod_congr rfl
  intro v hv
  obtain ⟨hWs, hWi⟩ := hW.2 v hv
  by_cases h : (places k).split v
  · have hne : v.1 ≠ conjOf v.1 := fun e => h e.symm
    simp only [ht]
    rw [Finset.prod_pair hne]
    obtain ⟨φ, σ₁, σ₂, hM, hLoc, hD, hBW⟩ := hWs h
    have hw : (g.Qs v h).w = v.1 := (g.hs v h).1
    have hBv : (g.Qs v h).Bv (Φs v h) σ₁ σ₂ (Wf (g.Qs v h).w 1 * ConjugateWhittakerFunction (g.Qs v h).w Wf 1) :=
      ⟨_, hBW.1, _, hBW.2.1, hBW.2.2, rfl⟩
    have hex : ∃ b : ℂ, ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), IsFormOfMember τ φ ∧
        ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ ∧ σ₁.IsDual σ₂ ∧ (g.Qs v h).Bv (Φs v h) σ₁ σ₂ b := ⟨_, φ, σ₁, σ₂, hM, hLoc, hD, hBv⟩
    have hwt : weightAtPlace T Tw n gc g Φs Φi τ v = Wf (g.Qs v h).w 1 * ConjugateWhittakerFunction (g.Qs v h).w Wf 1 := by
      unfold weightAtPlace wtS
      rw [dif_pos h, dif_pos hex]
      obtain ⟨φ', σ₁', σ₂', hM', hLoc', hD', hBv'⟩ := hex.choose_spec
      exact (hU1 v h (Φs v h) φ φ' σ₁ σ₂ σ₁' σ₂' _ _ hM hLoc hD hBv hM' hLoc' hD' hBv').symm
    rw [hwt, reducedSubspace_one _ _ (hCJ H k k' L K hS T gc hB g n O hn v h)]
    have e1 : Wf (g.Qs v h).w 1 = Wf v.1 1 := congrArg (fun w : RamanujanSelberg.Pl k => Wf w 1) hw
    have e2 : Wf (conjOf (g.Qs v h).w) 1 = Wf (conjOf v.1) 1 := congrArg (fun w : RamanujanSelberg.Pl k => Wf (conjOf w) 1) hw
    rw [e1, e2]
  · have hc : conjOf v.1 = v.1 := not_not.1 h
    simp only [ht, hc]
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.prod_singleton]
    obtain ⟨φ, σ, hM, hLoc, hBW⟩ := hWi h
    have hw : (g.Qi v h).w = v.1 := (g.hi v h).1
    have hBv : (g.Qi v h).IsInertWhittakerValue (nμ (g.Qi v h) (2 * n)) (Φi v h) σ (Wf (g.Qi v h).w 1) := ⟨_, hBW.1, hBW.2, rfl⟩
    have hex : ∃ b : ℂ, ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ ∧
        ArtinGalois.Aut.Loc (g.Qi v h).w φ σ ∧ (g.Qi v h).IsInertWhittakerValue (nμ (g.Qi v h) (2 * n)) (Φi v h) σ b := ⟨_, φ, σ, hM, hLoc, hBv⟩
    have hnS : v ∉ (W0 T Tw n gc).S := fun hS' => h (hspl Tw hTw v hS')
    have hwt : weightAtPlace T Tw n gc g Φs Φi τ v = Wf (g.Qi v h).w 1 := by
      unfold weightAtPlace wtI
      rw [dif_neg h, if_neg hnS, dif_pos hex]
      obtain ⟨φ', σ', hM', hLoc', hBv'⟩ := hex.choose_spec
      exact (hU2 v h (Φi v h) φ φ' σ σ' _ _ hM hLoc hBv hM' hLoc' hBv').symm
    rw [hwt]
    exact (congrArg (fun w : RamanujanSelberg.Pl k => Wf w 1) hw).symm
end ArtinGaloisProofs.MeanTestSpectralIdentity
