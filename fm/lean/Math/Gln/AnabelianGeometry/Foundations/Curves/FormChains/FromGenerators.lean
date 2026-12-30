import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.SeparableRoot
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.AlgebraicDependence

noncomputable section

open Classical

namespace PadicSections.G.FromGenerators

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem core : PadicSections.G.CoefficientRatioDependence.Core := by
  intro p k _ hp hk L hAr c hc
  have : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  obtain ⟨s, hsep⟩ := hAr
  have hroot : ∀ i, ∃ e ∈ L, e ^ p ^ i = c := fun i => PadicSections.G.FrobeniusPowerSeparableRoot.exists_root_of_mem_powerSubfield hp L i (hc i)
  obtain ⟨c0, hc0L, hc0⟩ := hroot 0
  have hcL : c ∈ L := by
    rw [pow_zero, pow_one] at hc0
    rw [← hc0]
    exact hc0L
  by_cases halg : IsAlgebraic (ZMod p) c
  · have hint : IsIntegral (ZMod p) c := halg.isIntegral
    let A := IntermediateField.adjoin (ZMod p) ({c} : Set k)
    have : FiniteDimensional (ZMod p) A := IntermediateField.adjoin.finiteDimensional hint
    have : Finite A := Module.finite_of_finite (ZMod p)
    have : Fintype A := Fintype.ofFinite A
    have : CharP A p := charP_of_injective_algebraMap (algebraMap (ZMod p) A).injective p
    obtain ⟨n, -, hn⟩ := FiniteField.card A p
    refine ⟨n, n.pos, ?_⟩
    have h := FiniteField.pow_card (⟨c, IntermediateField.mem_adjoin_simple_self _ c⟩ : A)
    rw [hn] at h
    exact congrArg Subtype.val h
  · exfalso
    have htr : Transcendental (ZMod p) c := halg
    let cL : L := ⟨c, hcL⟩
    let T : Set k := L.subtype '' ((s : Set L) ∪ {cL})
    have hT : T.Finite := ((s.finite_toSet).union (Set.finite_singleton _)).image _
    have hcT : c ∈ T := ⟨cL, Or.inr rfl, rfl⟩
    have hrootT : ∀ i, ∃ e ∈ Subfield.closure T, e ^ p ^ i = c := by
      intro i
      obtain ⟨e, heL, he⟩ := hroot i
      have hmem := PadicSections.G.FrobeniusPowerSeparableRoot.root_mem hp L s hsep cL ⟨e, heL⟩ i (Subtype.ext he)
      refine ⟨e, ?_, he⟩
      have hmap : (Subfield.closure ((s : Set L) ∪ {cL})).map L.subtype = Subfield.closure T :=
        RingHom.map_field_closure _ _
      rw [← hmap]
      exact ⟨⟨e, heL⟩, hmem, rfl⟩
    have hind0 : AlgebraicIndepOn (ZMod p) id ({c} : Set k) := by
      show AlgebraicIndependent (ZMod p) (fun i : ({c} : Set k) => id (i : k))
      exact (algebraicIndependent_unique_type_iff).2 htr
    obtain ⟨u, hcu, hmax⟩ := exists_maximal_algebraicIndependent ({c} : Set k) T
      (Set.singleton_subset_iff.2 hcT) hind0
    have huT : u ⊆ T := hmax.prop.2
    have hu : AlgebraicIndependent (ZMod p) ((↑) : u → k) := hmax.prop.1
    let P := IntermediateField.adjoin (ZMod p) u
    have hTalg : ∀ t ∈ T, IsAlgebraic P t := by
      intro t ht
      by_contra hna
      have hnu : t ∉ u := fun htu =>
        hna (isAlgebraic_algebraMap (⟨t, IntermediateField.subset_adjoin _ _ htu⟩ : P))
      have htr' : Transcendental (Algebra.adjoin (ZMod p) (id '' u)) (id t) := by
        intro h
        apply hna
        have h' : IsAlgebraic (Algebra.adjoin (ZMod p) u) t := by
          rw [Set.image_id] at h
          exact h
        exact (IntermediateField.isAlgebraic_adjoin_iff).2 h'
      have hins := hmax.prop.1.insert htr'
      have heq := hmax.eq_of_subset ⟨hins, Set.insert_subset ht huT⟩ (Set.subset_insert t u)
      exact hnu (heq ▸ Set.mem_insert t u)
    have : Finite T := hT.to_subtype
    let N' := IntermediateField.adjoin P T
    have : FiniteDimensional P N' :=
      IntermediateField.finiteDimensional_adjoin fun x hx => (hTalg x hx).isIntegral
    have hCP : CharP P p := charP_of_injective_algebraMap (algebraMap (ZMod p) P).injective p
    set d := Module.finrank P N'
    obtain ⟨e, heT, he⟩ := hrootT d
    have heN : e ∈ N' :=
      (Subfield.closure_le.2 (fun x hx => IntermediateField.subset_adjoin P T hx) :
        Subfield.closure T ≤ N'.toSubfield) heT
    have hcP : c ∈ P := IntermediateField.subset_adjoin _ _ (hcu rfl)
    let a : P := ⟨c, hcP⟩
    have ha : ∀ w : P, w ^ p ≠ a := by
      intro w hw
      refine PadicSections.G.FractionNotPower.not_pow hp hu ⟨c, hcu rfl⟩ (w : k) ?_ (congrArg Subtype.val hw)
      rw [Subtype.range_coe]
      exact w.2
    exact PadicSections.G.ExtensionDegreeBound.deg_bound hp (F := P) (K := N') a ha ⟨e, heN⟩ d (Subtype.ext he)
      (Nat.lt_pow_self hp.one_lt)

theorem algebraic_dependence_of_generators (hG : PadicSections.G.GeneratorsAndDependence.Gen) : CurveFormAuxiliaryB := PadicSections.G.MonomialDependence.algebraic_dependence_of_generators core hG

end PadicSections.G.FromGenerators
