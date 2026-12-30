import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ComplexPlaces
import Gln.AutomorphicForms.GeneralLinear.TemperedCorollaries.RiemannHypothesisForPairs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedCorollaries_sphC
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ComplexPlaces GeneralLinearForms.SphericalVectors

theorem main : AdelicAnalysis.AdelesLocallyCompact → ArchimedeanParameters.TotallyComplexArchimedeanIdentification → ArchimedeanParameters.St_sd → ArchimedeanParameters.ComplexPlaceParametersExist → ArchimedeanParameters.St_cs → ComplexPlaces.TotallyComplexInfinitesimalChars → ComplexPlaces.EigenformInfinitesimalCharsOfLists → SphericalVectors.St_unC → SphericalVectors.FixedFormOfSomeLevel → SphericalVectors.St_spA → SphericalVectors.UnitaryFixedVectorCriterion → TemperedCorollaries.SphericalComplexParameterBound := by
  intro hadl harC hsd hphC hcs hcj hinfK hunC hlvR hspA hspSC
  intro K _ _ _ τ f l hE hrot hinf
  have : AdeleTopologyProperties K := hadl K
  obtain ⟨A, hA⟩ := harC K
  have hA' : ArU A := hA
  obtain ⟨μ, hμ⟩ := hsd.2
  obtain ⟨Φ, hΦ⟩ := hphC K (InfinitePlace K) A μ hμ
  set w := InfinitePlace.mk τ with hw
  have hfx : FxK (jA A w) f.φ := hunC K A hA' τ f hrot
  obtain ⟨v₀, hv₀, hfx₀⟩ := hlvR K ℂ (InfinitePlace K) A f w hE hfx
  have hfin : {v : Pl K | ¬ ∃ a, Sat v f.φ a}.Finite := hE
  let S : Finset (Pl K) := hfin.toFinset
  let a : Pl K → Multiset ℂ := fun v => if h : ∃ a, Sat v f.φ a then h.choose else 0
  have hpar : Par f S a := by
    intro v hv
    have h : ∃ a, Sat v f.φ a := by
      by_contra h
      exact hv (hfin.mem_toFinset.2 h)
    simp only [a, dif_pos h]
    exact h.choose_spec
  obtain ⟨M, 𝒰, _, hCS, hne, _⟩ := hcs K f S a hpar
  let L : InfinitePlace K → List CharacterEntry := fun u => (Φ f u).toList
  have hL : ∀ u, (L u : Multiset CharacterEntry) = Φ f u := fun u => Multiset.coe_toList _
  obtain ⟨hIsL, hM⟩ := hΦ.mdl f L hE hL
  have hMdl := hM 1 M 𝒰 (Or.inl rfl) hCS hne
  obtain ⟨f₀, hf₀, hfk, hW⟩ := hspA K ℂ μ (InfinitePlace K) A f M 𝒰 L w v₀ hμ hCS hMdl hv₀ hfx₀
  have h01 : f₀ 1 ≠ 0 := by
    intro h
    have h0 := (hspSC f.n (L w) f₀ hf₀ hfk).1 h
    apply hW
    funext g
    rw [h0]
    exact map_zero (lam μ 1 (L w))
  have hi := (hspSC f.n (L w) f₀ hf₀ hfk).2 h01
  have hx0 : ∀ x ∈ L w, x.1 = 0 := by
    intro x hx
    obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hx
    have := hi ⟨i, (hIsL.1 w) ▸ hi1⟩
    rwa [List.getD_eq_getElem _ _ hi1] at this
  have hl : l = (Φ f w).map (·.2) := by
    rw [← hL w]
    have hAB : l = (L w : Multiset CharacterEntry).map (rA ℂ) ∨ l = (L w : Multiset CharacterEntry).map (rB ℂ) := by
      have h := hinfK K ℂ (InfinitePlace K) A μ f L w l hμ hE hIsL
      have hc := hcj K A hA' f.n w f.φ l
      rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding w : InfinitePlace.mk w.embedding = InfinitePlace.mk τ) with h1 | h1
      · left; exact h.1 (hc.1.1 (h1 ▸ hinf))
      · right; exact h.2 (hc.2.1 (h1 ▸ hinf))
    rcases hAB with h | h <;> rw [h] <;> refine Multiset.map_congr rfl fun x hx => ?_
    · simp [rA, hx0 x (by simpa using hx)]
    · simp [rB, hx0 x (by simpa using hx)]
  intro z hz
  rw [hl] at hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  exact hΦ.ht f w x hx

end GeneralLinearForms.Proofs₂.TemperedCorollaries_sphC
