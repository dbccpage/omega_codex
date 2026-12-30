import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.FiniteFixedPlaces
import Gln.AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.OrbitSum

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusOrbitSums

theorem two_le_natCard_pow (k : Type) [Field k] [Finite k] {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ Nat.card k ^ n := by
  have h1 : 1 < Nat.card k := Finite.one_lt_card
  calc 2 ≤ Nat.card k := h1
    _ = Nat.card k ^ 1 := (pow_one _).symm
    _ ≤ Nat.card k ^ n := Nat.pow_le_pow_right (by omega) hn

theorem orb_holds : ConstantBaseChange.ConstantBaseChangeProperties → FixedPlaceSumEqPowerSum := by
  intro hBr p _ k K _ _ _ _ _ S n F _ _ ι s b hH om m hm
  obtain ⟨hK, hSfin, -, hSPl, hn, hD, -, -⟩ := hH
  obtain ⟨hFF, -, -, -, hPl, -, -, -⟩ := hBr p k K hK S hSfin hSPl n hn F ι s hD
  have hQ : 2 ≤ Nat.card k ^ n := two_le_natCard_pow k hn
  have hfix : ∀ x : K, s.σ (ι x) = ι x := hD.2.2.1
  have hs := hD.2.2.2
  have hper : ∀ V, V ∈ Function.periodicPts (B.HPlace.push s) := by
    intro V
    have hv := hPl V
    obtain ⟨-, -, -, -, -, hfin1, -, -⟩ := hBr p k K hK {V.1.comap ι} (Set.finite_singleton _)
      (Set.singleton_subset_iff.2 hv) n hn F ι s hD
    refine mem_periodicPts_of_finite_of_mapsTo (B.HPlace.push_injective s) hfin1 (fun W hW => ?_) rfl
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hW ⊢
    rw [comap_push_eq_of_fixes ι s hfix W]; exact hW
  have hP : ∀ W : B.HPlace (AlgebraicClosure k) F,
      (B.HPlace.push s W).1.comap ι ∉ S ↔ W.1.comap ι ∉ S := by
    intro W; rw [comap_push_eq_of_fixes ι s hfix W]
  have hfinj := fun j (hj : 1 ≤ j) => finite_places_fixed_by_push_iterate hQ ι s hD hFF j hj
  have hinj : Function.Injective fun O : Orb (k := k) ι S s => (Quot.out O).1 := by
    intro O O' e
    have e' : Quot.out O = Quot.out O' := Subtype.ext e
    rw [← Quot.out_eq O, ← Quot.out_eq O', e']
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine Set.finite_empty.subset fun O hO => ?_
      exfalso
      have := Function.minimalPeriod_pos_of_mem_periodicPts (hper (Quot.out O).1)
      simp only [Set.mem_ofPred_eq] at hO
      unfold dO at hO
      omega
    · refine ((hfinj j hj).preimage hinj.injOn).subset fun O hO => ?_
      simp only [Set.mem_ofPred_eq] at hO
      unfold dO at hO
      show (B.HPlace.push s)^[j] (Quot.out O).1 = (Quot.out O).1
      rw [← hO]
      exact (Function.isPeriodicPt_minimalPeriod _ _).eq
  · intro O
    exact Function.minimalPeriod_pos_of_mem_periodicPts (hper _)
  · refine finsum_eq_finsum_orbit_minimalPeriod_mul (R := PadicAlgCl p) (f := B.HPlace.push s)
      (P := fun W : B.HPlace (AlgebraicClosure k) F => W.1.comap ι ∉ S) hper hP m (hfinj m hm)
      (fun V => om.om (ConstantBaseChange.residueValue V (ι b) ^ ((Nat.card k ^ (n * m) - 1) / (Nat.card k ^ n - 1))))
      (fun O => cO om (Nat.card k ^ n) ι S s b O ^ (m / dO O)) ?_
    intro V hV hVm
    obtain ⟨i, hi⟩ := exists_iterate_quot_out_eq hper (⟨V, hV⟩ : {x : B.HPlace (AlgebraicClosure k) F // x.1.comap ι ∉ S})
    have hdW := minimalPeriod_quot_out_mk hper (⟨V, hV⟩ : {x : B.HPlace (AlgebraicClosure k) F // x.1.comap ι ∉ S})
    set x := (Quot.out (Quot.mk (InForwardOrbit (B.HPlace.push s)
      (fun W : B.HPlace (AlgebraicClosure k) F => W.1.comap ι ∉ S)) ⟨V, hV⟩)).1 with hxdef
    set d := Function.minimalPeriod (B.HPlace.push s) x with hddef
    have hdpos : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts (hper x)
    have hxd : (B.HPlace.push s)^[d] x = x := (Function.isPeriodicPt_minimalPeriod _ _).eq
    have hdm : d ∣ m := by
      rw [hdW]; exact Function.isPeriodicPt_iff_minimalPeriod_dvd.1 hVm
    obtain ⟨t, ht⟩ := hdm
    have hc : ConstantBaseChange.residueValue x (ι b) ^ ((Nat.card k ^ n) ^ d) = ConstantBaseChange.residueValue x (ι b) := by
      rw [← resV_iter hFF s hs (by omega) (hfix b) x d, hxd]
    have hV' : ConstantBaseChange.residueValue V (ι b) = ConstantBaseChange.residueValue x (ι b) ^ ((Nat.card k ^ n) ^ i) := by
      rw [← resV_iter hFF s hs (by omega) (hfix b) x i, hi]
    show om.om (ConstantBaseChange.residueValue V (ι b) ^ ((Nat.card k ^ (n * m) - 1) / (Nat.card k ^ n - 1))) =
      om.om (ConstantBaseChange.residueValue x (ι b) ^ (((Nat.card k ^ n) ^ d - 1) / (Nat.card k ^ n - 1))) ^ (m / d)
    rw [hV', ← teichmullerMap_pow, pow_mul, ← Nat.geomSum_eq hQ m, ← Nat.geomSum_eq hQ d, ht,
      Nat.mul_div_cancel_left t hdpos, pow_pow_geom_sum_mul_eq_pow _ hdpos (by omega) hc t i]

end FrobeniusOrbitSums
end G
end PadicSections
