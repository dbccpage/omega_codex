import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LimitsOfCurves.LimitOfPoles

noncomputable section

namespace PadicSections
namespace G
namespace ModCC7C

open B HR UltralimitFunctionField FrattiniFrame FamilyLimitIsomorphism LabelledCurveModuli

theorem limit_curves_canonical_bases : LabelledCurveModuli.C7 := by
  intro F hF n h hgn U ix D x y hU hX
  obtain ⟨hs, -, -, -, -, -, -, -, hran, hplm, hsurj, hpleq, hAs, hAsal⟩ := D.lay
  let c : Fin (n + 1) → ∀ i, HPlace F.k (F.L (ix i)) := fun a i => F.S (ix i) (Fin.cast h.symm a)
  have hp : ∀ j, ∃ z : D.Sf, D.iota z = UltralimitFunctionField.mk U (fun i => x i j) :=
    fun j => ModCC7B.rep D (c 0) j _ (fun i => (hX i).1 j)
  choose xs hxs using hp
  have hC := ModCC7A.curve D
  have hinj' : Function.Injective D.iota := D.iota.toRingHom.injective
  have hinj : Function.Injective fun a : Fin (n + 1) => D.pl (c a) := by
    intro a a' haa
    obtain ⟨i, hi⟩ := ((hpleq _ _).1 haa).exists
    exact Fin.cast_injective _ ((hF.1.2.2.2.2.2 (ix i)).2.2.1 hi)
  intro Xs
  refine ⟨⟨hC.1, hgn, hC.2.1, hC.2.2, hinj, ⟨Set.finite_range _, fun g' hg' => ?_⟩, hAs, hAsal⟩, xs, hxs, ?_⟩
  · have hgg := PicardReductionToSpecialisation.genus_uniq hC.2.2 hg'
    have hcard : (Set.range fun a : Fin (n + 1) => D.pl (c a)).ncard = n + 1 := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    show 0 < 2 * g' - 2 + ((Set.range fun a : Fin (n + 1) => D.pl (c a)).ncard : ℤ)
    rw [hcard, ← hgg]
    push_cast
    omega
  refine ⟨fun j => ModCC7B.lim_pole D (c 0) j _ (fun i => (hX i).1 j) (xs j) (hxs j), ?_, ?_, ?_, ?_⟩
  · intro j hj hne
    have hne' : ∀ᶠ i in (U : Filter ℕ), x i j ≠ 0 :=
      Ultrafilter.eventually_not.2 fun h0 => hne ((LimitValuationOrder.zeroRep (hxs j)).2 h0)
    have hex : ∀ᶠ i in (U : Filter ℕ), ∃ a : Fin n, ValAt (c a.succ i) (x i j) 1 ∧
        (∀ a' < a, ValAt (c a'.succ i) (x i j) 0) ∧
        ∀ j', j < j' → j' ≤ 2 * F.g + 1 → ValAt (c a.succ i) (x i j') 0 :=
      hne'.mono fun i hi => (hX i).2.1 j hj hi
    obtain ⟨a, ha⟩ := ModCC7B.ae_fin hex
    have e1 : (1 : UP U (kS F)) = UltralimitFunctionField.mk U (fun _ => (1 : F.k)) := (map_one _).symm
    have e0 : (0 : UP U (kS F)) = UltralimitFunctionField.mk U (fun _ => (0 : F.k)) := (map_zero _).symm
    refine ⟨a, ?_, fun a' ha' => ?_, fun j' h1 h2 => ?_⟩
    · rw [e1]
      exact (ModCC7A.valAt_iff D (c a.succ) (xs j) _ (hxs j) _).2 (ha.mono fun i hi => hi.1)
    · rw [e0]
      exact (ModCC7A.valAt_iff D (c a'.succ) (xs j) _ (hxs j) _).2 (ha.mono fun i hi => hi.2.1 a' ha')
    · rw [e0]
      exact (ModCC7A.valAt_iff D (c a.succ) (xs j') _ (hxs j') _).2 (ha.mono fun i hi => hi.2.2 j' h1 h2)
  · intro j hj
    have hex : ∀ᶠ i in (U : Filter ℕ), ∃ a : Fin j, 1 ≤ (a : ℕ) ∧ x i j = x i a * x i (j - a) ∧
        ∀ a', 1 ≤ a' → a' < (a : ℕ) → x i a' * x i (j - a') = 0 :=
      Filter.Eventually.of_forall fun i => by
        obtain ⟨a, h1, h2, h3, h4⟩ := (hX i).2.2.1 j hj
        exact ⟨⟨a, h2⟩, h1, h3, h4⟩
    obtain ⟨a, ha⟩ := ModCC7B.ae_fin hex
    obtain ⟨i0, hi0⟩ := ha.exists
    refine ⟨a, hi0.1, a.2, ?_, fun a' h1 h2 => ?_⟩
    · apply hinj'
      rw [map_mul, hxs, hxs, hxs, ← LimitValuationOrder.mk_mul, LimitValuationOrder.mk_eq_iff]
      exact ha.mono fun i hi => hi.2.1
    · apply hinj'
      rw [map_mul, map_zero, hxs, hxs, ← LimitValuationOrder.mk_mul, LimitValuationOrder.mk_eq_zero_iff]
      exact ha.mono fun i hi => hi.2.2 a' h1 h2
  · intro i0 j0
    refine ⟨?_, fun a ha0 => ?_⟩
    · apply hinj'
      rw [map_mul, hxs, hxs, ← LimitValuationOrder.mk_mul, map_sum]
      simp only [map_smul, hxs, ModCC7B.mk_smul, ModCC7B.mk_sum]
      congr 1
      funext i
      exact ((hX i).2.2.2.1 i0 j0).1
    · have h0 := (LimitValuationOrder.zeroRep (hxs a)).1 ha0
      show UltralimitFunctionField.mk U (fun i => y i (.inl (i0, j0, a))) = 0
      rw [LimitValuationOrder.mk_eq_zero_iff]
      exact h0.mono fun i hi => ((hX i).2.2.2.1 i0 j0).2 a hi
  · intro j i0
    exact (ModCC7A.valAt_iff D (c i0.succ) (xs j) _ (hxs j) _).2
      (Filter.Eventually.of_forall fun i => (hX i).2.2.2.2 j i0)

end ModCC7C
end G
end PadicSections
