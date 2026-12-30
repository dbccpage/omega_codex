import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.PlacesOfBoundedDegree
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.LocalFrobenius
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.OpenSubgroupGalois
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.ExistsOver
noncomputable section
namespace PadicSections.G
open HE FunctionFieldLanglands.ProductFormulaTraceTheory OpenSubgroupUniqueness
theorem exists_frobenius_min_degree {p r : ℕ} [Fact p.Prime] {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] [CharP K p] [CharP (Cl K) p]
    (hK : B.IsFunField ka K) (hr : Nat.card ka = p ^ r) (x : B.HPlace ka K) (u : ClosureValuationSubring K) (hu : u ≠ ⊤) (e : below u = x.1) :
    (∃ g, Fr p g u (r * x.deg)) ∧ (∀ g n, Fr p g u n → r * x.deg ≤ n) ∧ ∀ g, Fr p g u (r * x.deg) → FrobAt g u := by
  have := finite_residueField_below hK u hu
  have h2 : Nat.card (IsLocalRing.ResidueField (below u)) = p ^ (r * x.deg) := by
    rw [e, pow_mul, ← hr]; exact ((FunctionFieldLFunctionRoots.base_holds ka K hK).2.2.2.2.2.2.1 x).2
  refine ⟨?_, fun g n h => ?_, fun g h => ⟨h.2.1, by rw [h2]; exact h.2.2⟩⟩
  · obtain ⟨g, h1, h3⟩ := exists_frobenius_algClosure_pow_card (K := K) u 1
    refine ⟨g, Nat.pos_of_ne_zero fun h0 => ?_, h1, fun a ha => by rw [← h2, ← pow_one (Nat.card _)]; exact h3 a ha⟩
    have : 1 < Nat.card (IsLocalRing.ResidueField (below u)) := Finite.one_lt_card
    rw [h2, h0] at this; simp at this
  · have := ValuationActionOrbits.res_le h
    rwa [h2, Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] at this
theorem fieldOfCoverExists_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FieldOfCoverExists := by
  intro l p _ ka K _ _ _ hB H hH
  obtain ⟨c1, c2⟩ := InertiaSubgroupAtPlace.charP_cl hB
  obtain ⟨hp, hl, f1, f2, hK⟩ := hB
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨-, -, -, ka', f3, hK'⟩ := OpenSubgroupFixedField₄.fixedField_open_subgroup_isFunctionField p ka K hK H hH
  obtain ⟨j⟩ := closureIdentificationOverFixedField_holds K H
  obtain ⟨-, hE, hR⟩ := galoisGroupFixedFieldEmbedding_holds K H hH j
  obtain ⟨a1, a2, -, -, -, a3⟩ := valuationPullbackCompatibility_holds p K H j
  have c3 : CharP (SeparableFixedFieldOfSubgroup H) p := charP_of_injective_algebraMap (algebraMap K (SeparableFixedFieldOfSubgroup H)).injective p
  have c4 : CharP (Cl (SeparableFixedFieldOfSubgroup H)) p := charP_of_injective_algebraMap (algebraMap (SeparableFixedFieldOfSubgroup H) _).injective p
  have c5 : CharP ka' p := (algebraMap ka' (SeparableFixedFieldOfSubgroup H)).charP (algebraMap ka' (SeparableFixedFieldOfSubgroup H)).injective p
  obtain ⟨r, hr⟩ : ∃ r, Nat.card ka' = p ^ r := by
    have := Fintype.ofFinite ka'
    obtain ⟨a, -, ha⟩ := FiniteField.card ka' p
    exact ⟨a, Nat.card_eq_fintype_card.trans ha⟩
  let i : GK (SeparableFixedFieldOfSubgroup H) ≃ₜ* H :=
    { OpenSubgroupGaloisBaseChange.openSubgroupGaloisEquiv H hH j with
      continuous_toFun := hE.continuous.subtype_mk _
      continuous_invFun := hE.continuous_iff.2 (continuous_subtype_val.congr fun y =>
        (congrArg Subtype.val ((OpenSubgroupGaloisBaseChange.openSubgroupGaloisEquiv H hH j).apply_symm_apply y)).symm) }
  let cm : ClosureValuationSubring K → ClosureValuationSubring (SeparableFixedFieldOfSubgroup H) := fun s => s.comap j.toRingEquiv.toRingHom
  have e1 : ∀ s, transportClosureValuationSubring j (cm s) = s := fun s => by
    ext y; show j (j.symm y) ∈ s ↔ _; rw [j.apply_symm_apply]
  have e2 : ∀ u, cm (transportClosureValuationSubring j u) = u := fun u => by
    ext y; show j.symm (j y) ∈ u ↔ _; rw [j.symm_apply_apply]
  have nt : ∀ s, s ≠ ⊤ → cm s ≠ ⊤ := fun s hs h => hs (by rw [← e1 s]; exact (a3 _).1 h)
  have cj : ∀ s s', below (cm s) = below (cm s') ↔ ∃ g ∈ H, act g s = s' := fun s s' => by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := InfinitelyManyPlacesLemmas.conj _ _ h
      exact ⟨GaloisInclusionOfSubgroup j g, OpenSubgroupGaloisBaseChange.fixedFieldGaloisMap_mem H hH j g, by rw [← e1 s, ← a1, hg, e1]⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨g, rfl⟩ : g ∈ Set.range (GaloisInclusionOfSubgroup j) := hR ▸ hg
      conv_rhs => rw [← e1 s, ← a1, e2, ValuationActionOrbits.below_act]
  let c : {o : PlaceOrbitQuotient H // o.out ≠ ⊤} → B.HPlace ka' (SeparableFixedFieldOfSubgroup H) := fun o =>
    ⟨below (cm o.1.out), fun a => algebraMap_finite_mem_below _ a, ValuationActionOrbits.below_ne_top (nt _ o.2)⟩
  have hc : Function.Bijective c := ⟨fun o o' e => Subtype.ext (o.1.out_eq.symm.trans
      ((LocalFrobenius.mk_eq o'.1).2 ((cj _ _).1 (congrArg Subtype.val e)))), fun x => by
    obtain ⟨w, hw⟩ := ValuationSubringExistsOver.exists_over (Y := Cl (SeparableFixedFieldOfSubgroup H)) x.1
    have e := ((cj _ _).2 ((LocalFrobenius.mk_eq (s := transportClosureValuationSubring j w) (LocalFrobenius.mk H (transportClosureValuationSubring j w))).1 rfl)).symm
    rw [e2] at e
    replace e := e.trans hw
    exact ⟨⟨LocalFrobenius.mk H (transportClosureValuationSubring j w), fun k => x.2.2 (by rw [← e, k]; rfl)⟩, Subtype.ext e⟩⟩
  refine ⟨ka', SeparableFixedFieldOfSubgroup H, inferInstance, inferInstance, inferInstance, j.toRingEquiv, i, r, (Equiv.ofBijective c hc).symm,
    ⟨hp, hl, f3, c5, hK'⟩, hr, fun g x => ?_, fun y => ⟨fun h => ⟨_, (j.commutes ⟨y, fun g => h.2 g.1 g.2, h.1⟩).symm⟩, ?_⟩, fun x => ?_⟩
  · show j (g x) = j (g (j.symm (j x)))
    rw [j.symm_apply_apply]
  · rintro ⟨x, hx⟩
    obtain rfl : y = x.1 := hx.trans (j.commutes x)
    exact ⟨x.2.2, fun g hg => x.2.1 ⟨g, hg⟩⟩
  · have e : below (cm _) = x.1 := congrArg Subtype.val ((Equiv.ofBijective c hc).apply_symm_apply x)
    have hs := ((Equiv.ofBijective c hc).symm x).2
    generalize ((Equiv.ofBijective c hc).symm x).1.out = s at e hs ⊢
    obtain ⟨⟨g, b1⟩, b2, b3⟩ := exists_frobenius_min_degree hK' hr x _ (nt s hs) e
    rw [a2, e1] at b1
    have m := OpenSubgroupGaloisBaseChange.fixedFieldGaloisMap_mem H hH j g
    obtain ⟨-, d1, d2⟩ := InertiaSubgroupAtPlace.frobeniusDegree_spec H s ⟨_, _, m, b1⟩
    have d3 : ∀ g, GaloisInclusionOfSubgroup j g = fr p H s → Fr p g (cm s) (dg p H s) := fun g hg => by rw [a2, e1, hg]; exact d2
    obtain ⟨f, hf⟩ : fr p H s ∈ Set.range (GaloisInclusionOfSubgroup j) := hR ▸ d1
    have d : dg p H s = r * x.deg := le_antisymm (InertiaSubgroupAtPlace.frobeniusDegree_le H s m b1) (b2 _ _ (d3 f hf))
    exact ⟨e, d, fun g hg => ⟨_, e, b3 g (d ▸ d3 g hg)⟩⟩
end PadicSections.G
