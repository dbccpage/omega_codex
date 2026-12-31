import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralIdentity.PeterssonSesquilinear
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralIdentity.Assembly
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralIdentity.ConjugateCompletions
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestSpectralIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.L9

section cl
variable {k : Fld} [NumberField k] [IsCMField k]

theorem goodE_sub {N : ℕ} (E₀ : Finset (places k).V) (φ φ' : RamanujanSelberg.G k N → ℂ) (a : ℂ) (h1 : IsKFiniteUnramifiedOff E₀ φ)
    (h2 : IsKFiniteUnramifiedOff E₀ φ') : IsKFiniteUnramifiedOff E₀ (φ - a • φ') := by
  obtain ⟨k1, r1, s1⟩ := h1
  obtain ⟨k2, r2, s2⟩ := h2
  refine ⟨fun w => ?_, fun w hw x hx y => ?_, fun v hv w hw => ?_⟩
  · have := k1 w
    have := k2 w
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {f : RamanujanSelberg.G k N → ℂ | ∃ u : GL (Fin N) ℂ,
        (u : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ f = fun x => φ (x * complexPlaceInclusion₂ w u)} ⊔
      Submodule.span ℂ {f : RamanujanSelberg.G k N → ℂ | ∃ u : GL (Fin N) ℂ,
        (u : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ f = fun x => φ' (x * complexPlaceInclusion₂ w u)}) ?_
    rw [Submodule.span_le]
    rintro f ⟨u, hu, rfl⟩
    have e : (fun x => (φ - a • φ') (x * complexPlaceInclusion₂ w u)) = (fun x => φ (x * complexPlaceInclusion₂ w u)) - a • (fun x => φ' (x * complexPlaceInclusion₂ w u)) := by
      funext x; simp only [Pi.sub_apply, Pi.smul_apply]
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨u, hu, rfl⟩))
      (Submodule.smul_mem _ a (Submodule.mem_sup_right (Submodule.subset_span ⟨u, hu, rfl⟩)))
  · simp only [Pi.sub_apply, Pi.smul_apply, r1 w hw x hx y, r2 w hw x hx y]
  · obtain ⟨U, hU, hU'⟩ := s1 v hv w hw
    obtain ⟨U', hV, hV'⟩ := s2 v hv w hw
    refine ⟨U ⊓ U', by rw [Subgroup.coe_inf]; exact hU.inter hV, fun x hx y => ?_⟩
    simp only [Pi.sub_apply, Pi.smul_apply, hU' x hx.1 y, hV' x hx.2 y]

theorem badPlaces_subset_exceptionalPlaces {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}
    (S : Sys T Tw n gc g κ O) (hW : SysW S) : (W0 T Tw n gc).S ⊆ E0 S := by
  intro v hv
  have h : ∃ x, EOk S x := hW.2
  unfold E0
  rw [dif_pos h]
  exact h.choose_spec.1 v hv

theorem whittaker_one_eq_arch_mul_finprod (g : GlobalChoices k) {N : ℕ} (φ : RamanujanSelberg.G k N → ℂ) (Wi : ArF k N)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ) (hF : WhittakerFactorsOverFinitePlaces g φ Wi Wf) :
    (g.Z N).WhittakerCoefficientAt φ 1 = Wi (fun _ => 1) * ∏ᶠ w : RamanujanSelberg.Pl k, Wf w 1 := by
  rw [hF 1]
  simp only [infiniteComponent_one, map_one]

theorem prod_core {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (i : ArtinGalois.PW.Fam Tw)
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) (τ : ArtinGalois.PW.Mem Tw i)
    (Sg : Finset (places k).V) (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ)
    (hW : CarriesBesselWhittakerWitnesses g Φs Φi τ Sg Wf)
    (hdis : ∀ v v' : (places k).V, v ≠ v' → v.1 ≠ v'.1 ∧ v.1 ≠ conjOf v'.1 ∧ conjOf v.1 ≠ v'.1 ∧ conjOf v.1 ≠ conjOf v'.1)
    (hspl : ∀ v ∈ (W0 T Tw n gc).S, (places k).split v)
    (hCJ : ∀ (v : (places k).V) (h : (places k).split v), (cjE (g.Qs v h).w (conjOf (g.Qs v h).w)).isSome)
    (hU1 : ∀ (v : (places k).V) (h : (places k).split v) (Φv : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
      (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ σ₂ σ₁' σ₂' : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)) (b b' : ℂ),
      IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ → σ₁.IsDual σ₂ → (g.Qs v h).Bv Φv σ₁ σ₂ b →
      IsFormOfMember τ φ' → ArtinGalois.Aut.Loc (g.Qs v h).w φ' σ₁' → σ₁'.IsDual σ₂' → (g.Qs v h).Bv Φv σ₁' σ₂' b' → b = b')
    (hU2 : ∀ (v : (places k).V) (h : ¬ (places k).split v) (Φv : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ)
      (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ σ' : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)) (b b' : ℂ),
      IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qi v h).w φ σ → (g.Qi v h).IsInertWhittakerValue (nμ (g.Qi v h) (2 * n)) Φv σ b →
      IsFormOfMember τ φ' → ArtinGalois.Aut.Loc (g.Qi v h).w φ' σ' → (g.Qi v h).IsInertWhittakerValue (nμ (g.Qi v h) (2 * n)) Φv σ' b' → b = b') :
    ∏ᶠ w : RamanujanSelberg.Pl k, Wf w 1 = ∏ v ∈ Sg, weightAtPlace T Tw n gc g Φs Φi τ v := by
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
    rw [hwt, reducedSubspace_one _ _ (hCJ v h)]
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
    have hnS : v ∉ (W0 T Tw n gc).S := fun hS' => h (hspl v hS')
    have hwt : weightAtPlace T Tw n gc g Φs Φi τ v = Wf (g.Qi v h).w 1 := by
      unfold weightAtPlace wtI
      rw [dif_neg h, if_neg hnS, dif_pos hex]
      obtain ⟨φ', σ', hM', hLoc', hBv'⟩ := hex.choose_spec
      exact (hU2 v h (Φi v h) φ φ' σ σ' _ _ hM hLoc hBv hM' hLoc' hBv').symm
    rw [hwt]
    exact (congrArg (fun w : RamanujanSelberg.Pl k => Wf w 1) hw).symm
end cl
end ArtinGaloisProofs.MeanTestSpectralIdentity
