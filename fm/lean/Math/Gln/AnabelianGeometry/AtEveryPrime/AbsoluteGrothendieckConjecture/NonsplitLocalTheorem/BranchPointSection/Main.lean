import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.BranchPointSection.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.BranchPointSection.ParameterCorrection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.BranchPointSection.PlaceStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.BranchPointSection.Section
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.BranchPointSection

namespace AbsoluteGrothendieck.CrossedProductExtension.BranchPointSection
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA Topology

noncomputable section

theorem branchPointStabilizerSplits_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : BranchPointStabilizerSplits₂AtEveryPrime p := by
  intro hG X A T hBr
  have hp : p.Prime := Fact.out
  obtain ⟨O, d1, hd1, hd1M⟩ := hBr
  let T0 : Pre0AtEveryPrime A := T.toPre0AtEveryPrime
  obtain ⟨ν, hν, -⟩ := ((hG X A T0 ⊤ isOpen_univ).2.2.2.2.2.1 O).2
  have hνM : T0.SendsPlaceTo ν O O := ((hν.1 ν).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν))).2
  have hd1c : d1 ∈ Cyc ν := (hν.1 d1).2 ⟨trivial, hd1M⟩
  have hν1 : ν ≠ 1 := by
    rintro rfl
    exact hd1 (eq_one_of_mem_cyc_one₅ hd1c)
  have hνc : ν ∈ Cusp X.x := by
    obtain ⟨c, t, hct⟩ := T.cusp O
    refine ⟨c, t, hct ⟨GroupCrossedProductAtEveryPrime.inl ν, hνM.1⟩ rfl fun z => ?_⟩
    rw [← action_eq_act_of_inl_mem_atEveryPrime T0 hνM.1]; exact hνM.2 z
  haveI := finiteDimensional_fixedField_top₅_atEveryPrime T0
  obtain ⟨t, ht, hpar⟩ := exists_isUnif_and_parameter₃_atEveryPrime T0 ⊤ isOpen_univ O
  have htne : (t : T.KK) ≠ 0 := hpar.2.1
  have hroot : ∀ k : ℕ, ∃ r : T.KK, O.1.valuation r ^ p ^ k = O.1.valuation (t : T.KK) := fun k =>
    exists_valuation_pow_eq_parameter₂_atEveryPrime T0 O hνM k (fun h => hν1 (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.WeightOfLifts.sc_tors p X.hyp.1.2.2.1 X.hyp.1.2.2.2.1 ν (p ^ k)
      (pow_pos hp.pos k) h)) ht
  obtain ⟨s, hs0, hsv, hsc⟩ := exists_compatible_root_system₂_atEveryPrime T0 O htne hroot
  have hs : ∀ k, s k ≠ 0 := fun k h => htne ((Valuation.zero_iff _).1 (by
    rw [← hsv k, h, map_zero, zero_pow (pow_ne_zero _ hp.ne_zero)]))
  obtain ⟨N, U, hN, hU, hkeep⟩ := exists_preservesPlace_fixes_right_eq_atEveryPrime T0 O (t : T.KK) t.2
  obtain ⟨U', hU', himg⟩ := T.img N hN
  have hex : ∀ σ ∈ U ⊓ U', ∃ e : T.E, spPAtEveryPrime T0 O s e ∧ (((e : GroupCrossedProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = σ := by
    intro σ hσ
    obtain ⟨e, he1, he2⟩ := himg σ hσ.2
    obtain ⟨e', hK, het, hr⟩ := hkeep e he1 (by rw [he2]; exact hσ.1)
    obtain ⟨e'', hP, hr'⟩ := exists_fixesRoots_right_eq_atEveryPrime T0 O hν ht hs0 hs hsv hsc hK het
    exact ⟨e'', hP, by rw [hr', hr, he2]⟩
  have huq : ∀ e : T.E, spPAtEveryPrime T0 O s e → (e : GroupCrossedProductAtEveryPrime A).right = 1 → e = 1 := fun e hP he =>
    eq_one_of_fixesRoots_of_right_eq_one₂_atEveryPrime T0 O ht hsv he hP
  obtain ⟨sec, hsc1, hsc2, hsc3⟩ := exists_section_mem_sectionComplementSet_atEveryPrime T0 O hs (U ⊓ U') (hU.inter hU') hex huq
  unfold SplitAAtEveryPrime Split
  refine ⟨U ⊓ U', sec, ν, hU.inter hU', hsc1, hsc2, hν1, hνc, fun σ => ?_⟩
  obtain ⟨hE, hP⟩ := hsc3 σ
  have h1 := AbsoluteGrothendieck.CrossedProductExtension.W77.Tw.semidirectConjHom_mem_stabiliser_atEveryPrime T0 O ⟨sec σ, hE⟩ hP.1 hνM
  exact ⟨AbsoluteGrothendieck.CrossedProductExtension.W77.Tw.semidirectConjHomAtEveryPrime (sec σ) ν, (hν.1 _).2 ⟨trivial, h1⟩, AbsoluteGrothendieck.CrossedProductExtension.W77.Tw.inl_semidirectConjHom₉_atEveryPrime _ _⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.BranchPointSection
