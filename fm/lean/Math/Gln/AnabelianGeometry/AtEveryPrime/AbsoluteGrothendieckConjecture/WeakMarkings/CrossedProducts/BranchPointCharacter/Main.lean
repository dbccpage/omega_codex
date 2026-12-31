import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointCharacter.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointCharacter.ParameterCorrection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointCharacter.CuspGroupNormaliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointCharacter.ActionOnRoots
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointCharacter.PlaceFixingElements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointStatement

namespace AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA Topology

noncomputable section

theorem branchPointGivesCyclotomic_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : BranchPointGivesCyclotomicAtEveryPrime p := by
  intro hG X A T hBr
  have hp : p.Prime := Fact.out
  obtain ⟨O, d1, hd1, hd1M⟩ := hBr
  let T0 : Pre0AtEveryPrime A := T.toPre0AtEveryPrime
  obtain ⟨ν, hν, -⟩ := ((hG X A T0 ⊤ isOpen_univ).2.2.2.2.2.1 O).2
  have hνM : T0.GaussTowerMapsPlace ν O O := ((hν.1 ν).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν))).2
  have hd1c : d1 ∈ Cyc ν := (hν.1 d1).2 ⟨trivial, hd1M⟩
  have hν1 : ν ≠ 1 := by
    rintro rfl
    exact hd1 (eq_one_of_mem_cyc_one₄ hd1c)
  have hνc : ν ∈ Cusp X.x := by
    obtain ⟨c, t, hct⟩ := T.cusp O
    refine ⟨c, t, hct ⟨CrossedProductGroupAtEveryPrime.inl ν, hνM.1⟩ rfl fun z => ?_⟩
    rw [← decomposition_act_eq_act_atEveryPrime T0 hνM.1]; exact hνM.2 z
  haveI := finiteDimensional_ratFunc_fixedField_top₂_atEveryPrime T0
  obtain ⟨t, ht, hpar⟩ := exists_uniformizer_isParameter_atEveryPrime T0 ⊤ isOpen_univ O
  have htne : (t : T.KK) ≠ 0 := hpar.2.1
  have hroot : ∀ k : ℕ, ∃ r : T.KK, O.1.valuation r ^ p ^ k = O.1.valuation (t : T.KK) := fun k =>
    exists_valuation_pow_eq_parameter_atEveryPrime T0 O hνM k (fun h => hν1 (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.WeightOfLifts.sc_tors p X.hyp.1.2.2.1 X.hyp.1.2.2.2.1 ν (p ^ k)
      (pow_pos hp.pos k) h)) ht
  obtain ⟨s, hs0, hsv, hsc⟩ := exists_compatible_root_system_atEveryPrime T0 O htne hroot
  have hs : ∀ k, s k ≠ 0 := fun k h => htne ((Valuation.zero_iff _).1 (by
    rw [← hsv k, h, map_zero, zero_pow (pow_ne_zero _ hp.ne_zero)]))
  obtain ⟨N, U, hN, hU, hkeep⟩ := exists_keepsPlace_fixes_right_eq_atEveryPrime T0 O (t : T.KK) t.2
  obtain ⟨U', hU', himg⟩ := T.img N hN
  have hex : ∀ σ ∈ U ⊓ U', ∃ e : T.E, spPAtEveryPrime T0 O s e ∧ (((e : CrossedProductGroupAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = σ := by
    intro σ hσ
    obtain ⟨e, he1, he2⟩ := himg σ hσ.2
    obtain ⟨e', hK, het, hr⟩ := hkeep e he1 (by rw [he2]; exact hσ.1)
    obtain ⟨e'', hP, hr'⟩ := exists_fixes_roots_right_eq_atEveryPrime T0 O hν ht hs0 hs hsv hsc hK het
    exact ⟨e'', hP, by rw [hr', hr, he2]⟩
  obtain ⟨f, hf, hf1, hfu⟩ := exists_semidirectConjHom_eq_pow_unit_atEveryPrime (A := A) hν1 hνc
  refine ⟨U ⊓ U', hU.inter hU', fun σ hσ => ?_⟩
  obtain ⟨e, hP, he⟩ := hex σ hσ
  obtain rfl : (e : CrossedProductGroupAtEveryPrime A).right = σ := Subtype.ext he
  have h1 := hfu e ((hν.1 _).2 ⟨trivial, AbsoluteGrothendieck.WeakMarkings.U.W77.Tw.stabilises_place_semidirectConjHom_atEveryPrime T0 O e hP.1 hνM⟩)
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun k => ?_)
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hprim := AbsoluteGrothendieck.CrossedProductTowers.GA.epsK_isPrimitiveRoot p k
  have h2 : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.congruentToConstant O.1 (T0.a ν (s k) / s k) (AbsoluteGrothendieck.CrossedProductTowers.algClosureRootOfUnity p k) := hν.2 (t : T.KK) (s k) k hpar (hsv k)
  have h3 := act_conj_root_div_congruent_galois_atEveryPrime T0 O hs hνM hP k h2
  have h4 := act_pow_root_div_congruent_pow_atEveryPrime T0 O hν f hf hf1 (hs k) k hprim.pow_eq_one h2 ((A.u (e : CrossedProductGroupAtEveryPrime A).right : ℤ_[p]ˣ) : ℤ_[p])
  rw [h1] at h3
  have h5 := congruentToConstant_unique₂_atEveryPrime T0 O h4 h3
  rw [padicCyclotomicChar_bar k _ hprim.pow_eq_one] at h5
  exact ZMod.val_injective _ (hprim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h5)

end

end AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
