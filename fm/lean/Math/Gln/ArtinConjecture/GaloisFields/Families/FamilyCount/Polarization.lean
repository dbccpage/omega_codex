import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.ConjugatePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

variable {k : Fld} [NumberField k] [IsCMField k]

theorem polIso (pl : ArtinGalois.BaseChangeLemmaOfInputs.PolLoc) {n : ℕ} (hn : 0 < n) (φ φ' : RamanujanSelberg.G k n → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ)
    (hφ' : RamanujanSelberg.IsCuspForm φ') {w w' : RamanujanSelberg.Pl k} {σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} {τ τ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w') n}
    (hp : ArtinGalois.Aut.Polarised (⟨n, hn, φ, hφ⟩ : RamanujanSelberg.Form k)) (hp' : ArtinGalois.Aut.Polarised (⟨n, hn, φ', hφ'⟩ : RamanujanSelberg.Form k))
    (hc : UnitaryTraceFormula.IsConjugatePlace w w') (l1 : ArtinGalois.Aut.Loc w φ σ) (l2 : ArtinGalois.Aut.Loc w φ' σ') (l3 : ArtinGalois.Aut.Loc w' φ τ)
    (l4 : ArtinGalois.Aut.Loc w' φ' τ') (hi : LocalCorrespondence.Irr.Iso σ σ') : LocalCorrespondence.Irr.Iso τ τ' := by
  obtain ⟨χ', -, h1, h2⟩ := pl k n hn φ φ' hφ hφ' w w' σ σ' τ τ' 1 hp hp' hc l1 l2 l3 l4 (fun _ _ => rfl) hi
  rw [h1 rfl] at h2
  exact h2

theorem member_pol (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) {Tw : Tower2 k} {e : ℕ} {t t' : Tw.Dat} {f f' : RamanujanSelberg.Form k}
    (hf : f.n = Tw.N) (hf' : f'.n = Tw.N) (hm : Tw.Member e t f) (hm' : Tw.Member e t' f') {w w' : RamanujanSelberg.Pl k}
    (hc : UnitaryTraceFormula.IsConjugatePlace w w') (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f'.n)
    (l1 : ArtinGalois.Aut.Loc w f.φ σ) (l2 : ArtinGalois.Aut.Loc w f'.φ σ')
    (hi : LocalCorrespondence.Irr.Iso (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) (hf' ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N))
    (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w') f.n) (τ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w') f'.n) (l3 : ArtinGalois.Aut.Loc w' f.φ τ) (l4 : ArtinGalois.Aut.Loc w' f'.φ τ') :
    LocalCorrespondence.Irr.Iso (hf ▸ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w') Tw.N) (hf' ▸ τ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w') Tw.N) := by
  have hp := hm.1.2.2
  have hp' := hm'.1.2.2
  obtain ⟨n1, p1, φ1, c1⟩ := f
  obtain ⟨n2, p2, φ2, c2⟩ := f'
  simp only at hf hf' σ σ' τ τ' l1 l2 l3 l4 hi hp hp' ⊢
  subst hf
  subst hf'
  exact polIso pr.polLoc p1 φ1 φ2 c1 c2 hp hp' hc l1 l2 l3 l4 hi

theorem polarizationHalfOfPlaces_holds : ArtinGalois.AutomorphicHeckeAnalysis.PolarizationHalfOfPlaces := by
  intro pr k _ _ hk Tw
  have tr := pr.tree
  let r : RamanujanSelberg.Pl k → RamanujanSelberg.Pl k → Prop := WellOrderingRel
  have hwo : IsWellOrder (RamanujanSelberg.Pl k) r := WellOrderingRel.isWellOrder
  have hsd : ∀ w ∈ Tw.Sd, conjugateFinitePlace w ∈ Tw.Sd ∧ conjugateFinitePlace w ≠ w := fun w hw =>
    ⟨(Tw.splitD w hw).2 _ (isConjugatePlace_conjugateFinitePlace w), (Tw.splitD w hw).1 _ (isConjugatePlace_conjugateFinitePlace w)⟩
  let H := Tw.Sd.filter (fun w => r w (conjugateFinitePlace w))
  have hnot : ∀ w ∈ Tw.Sd, ¬ r w (conjugateFinitePlace w) → conjugateFinitePlace w ∈ H := by
    intro w hw hn
    refine Finset.mem_filter.2 ⟨(hsd w hw).1, ?_⟩
    rw [conjugateFinitePlace_involutive]
    rcases trichotomous_of r w (conjugateFinitePlace w) with h | h | h
    · exact absurd h hn
    · exact absurd h.symm (hsd w hw).2
    · exact h
  refine ⟨H, Finset.filter_subset _ _, fun w hw => ?_, fun e => ?_, ?_⟩
  · by_cases hwH : w ∈ H
    · exact Or.inl hwH
    · right
      have hn : ¬ r w (conjugateFinitePlace w) := fun h => hwH (Finset.mem_filter.2 ⟨hw, h⟩)
      refine ⟨conjugateFinitePlace w, hnot w hw hn, ?_⟩
      have := isConjugatePlace_conjugateFinitePlace (conjugateFinitePlace w)
      rwa [conjugateFinitePlace_involutive] at this
  · have h1 := Finset.prod_filter_mul_prod_filter_not Tw.Sd (fun w => r w (conjugateFinitePlace w)) (fun w => RamanujanSelberg.q w ^ e)
    have h2 : ∏ w ∈ Tw.Sd.filter (fun w => ¬ r w (conjugateFinitePlace w)), RamanujanSelberg.q w ^ e = ∏ w ∈ H, RamanujanSelberg.q w ^ e := by
      refine Finset.prod_nbij' conjugateFinitePlace conjugateFinitePlace ?_ ?_ ?_ ?_ ?_
      · intro w hw
        obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
        exact hnot w hw1 hw2
      · intro w hw
        obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
        refine Finset.mem_filter.2 ⟨(hsd w hw1).1, ?_⟩
        rw [conjugateFinitePlace_involutive]
        haveI := hwo
        exact fun h => (asymm h) hw2
      · intro w _; exact conjugateFinitePlace_involutive w
      · intro w _; exact conjugateFinitePlace_involutive w
      · intro w _; rw [residueCard_conjugateFinitePlace]
    show ∏ w ∈ Tw.Sd, RamanujanSelberg.q w ^ e = _
    rw [← h1, h2, sq]
  · intro e t t' f f' hf hf' hm hm' hH
    refine ⟨f, f', hf, hf', hm, hm', fun w hw => ?_⟩
    by_cases hwH : w ∈ H
    · exact hH w hwH
    · have hn : ¬ r w (conjugateFinitePlace w) := fun h => hwH (Finset.mem_filter.2 ⟨hw, h⟩)
      have h0 := hnot w hw hn
      obtain ⟨σ, σ', l1, l2, hi⟩ := hH _ h0
      obtain ⟨τ, l3⟩ := comp_ex tr f (member_sph hm) w
      obtain ⟨τ', l4⟩ := comp_ex tr f' (member_sph hm') w
      have hc : UnitaryTraceFormula.IsConjugatePlace (conjugateFinitePlace w) w := by
        have := isConjugatePlace_conjugateFinitePlace (conjugateFinitePlace w)
        rwa [conjugateFinitePlace_involutive] at this
      exact ⟨τ, τ', l3, l4, member_pol pr hf hf' hm hm' hc σ σ' l1 l2 hi τ τ' l3 l4⟩

end ArtinGaloisProofs.FamilyCount
