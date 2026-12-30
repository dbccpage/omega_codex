import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.RamificationAtCusps.BranchPointSum
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.RamificationAtCusps.Representatives


namespace AbsoluteGrothendieck.CrossedProductTowers.LA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.GA

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {T : PreAtEveryPrime A} {V : Subgroup X.F}

theorem exists_place_above₃_atEveryPrime (b : Place (Qb p) (T.M V)) : ∃ O : Place (Qb p) T.KK, fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime V O = b := by
  obtain ⟨O, hO⟩ := AbsoluteGrothendieck.CrossedProductTowers.LN.exists_valuationSubring_comap_eq₁₇ (algebraMap (T.M V) T.KK) b.1
  refine ⟨⟨O, fun c => ?_, fun h => b.2.2 ?_⟩, Subtype.ext hO⟩
  · rw [IsScalarTower.algebraMap_apply (Qb p) (T.M V) T.KK, ← ValuationSubring.mem_comap, hO]
    exact b.2.1 c
  · rw [← hO, h]
    exact eq_top_iff.2 fun _ _ => ValuationSubring.mem_top _
variable (hG : GaloisTheoryStatementAtEveryPrime p) (hV : IsOpen (V : Set X.F))
include hG hV

theorem sum_hom_inertiaGenerator_eq_zero_atEveryPrime (hD : DifferentialOfPadicHom₄AtEveryPrime p) {B : Finset (Place (Qb p) T.KK)} (hB : Reps (placesConjugateUnder₂AtEveryPrime T V) (fun O => gnAtEveryPrime T V O ≠ 1) B)
    {l : X.F → ℤ_[p]} (hl : IsHom p V l) : ∑ O ∈ B, l (gnAtEveryPrime T V O) = 0 := by
  classical
  haveI := finiteDimensional_ratFunc_fixedField₃_atEveryPrime T.toPre0AtEveryPrime hV
  obtain ⟨m, g, -, -, -, h4, h5⟩ := hD X A T V hV
  obtain ⟨a, -, ha⟩ := h5 l hl
  have hb : ∀ O O', fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime V O = fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime V O' → placesConjugateUnder₂AtEveryPrime T V O O' := fun O O' h =>
    ((hG X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.2.1 O O').1 fun z hz =>
      SetLike.ext_iff.1 (congrArg Subtype.val h) ⟨z, hz⟩
  have hb' : ∀ O O', placesConjugateUnder₂AtEveryPrime T V O O' → fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime V O = fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime V O' := fun O O' h =>
    Subtype.ext (SetLike.ext fun z : T.M V => ((hG X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.2.1 O O').2 h z z.2)
  have h1 : ∀ i, ∑ O ∈ B, placeResidue (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime V O) (g i) = 0 := fun i => by
    rw [← finsum_placeResidue_eq_zero (k := Qb p) (g i), finsum_eq_sum_of_support_subset (s := B.image (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime V)),
      Finset.sum_image fun O hO O' hO' h => hB.2.1 O hO O' hO' (hb O O' h)]
    intro b hb0
    obtain ⟨O, rfl⟩ := exists_place_above₃_atEveryPrime b
    by_cases h : gnAtEveryPrime T V O = 1
    · exact absurd (dlog_resF_eq_zero_of_isRegularAt _ ((regular_iff _ _).2
        (h4 i _ O rfl (h ▸ inertiaGenerator_spec_atEveryPrime hG hV O)))) hb0
    · obtain ⟨O0, h0, h2⟩ := hB.2.2 O h
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨O0, h0, hb' _ _ h2⟩)
  apply zc_injective_branchPointSum
  rw [map_sum, map_zero, ← Finset.sum_congr rfl fun O _ => ha (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime V O) O _ rfl (inertiaGenerator_spec_atEveryPrime hG hV O), Finset.sum_comm]
  simp only [← Finset.mul_sum, ← map_sum, h1, map_zero, mul_zero, Finset.sum_const_zero]

omit hG in
theorem exists_relIndex_cusp_eq_pow_atEveryPrime (c : Fin X.n) (t : X.F) : ∃ k : ℕ, V.relIndex (Cyc (t * X.x c * t⁻¹)) = p ^ k ∧
    ∀ a : ℤ_[p], ConjugateCuspPowerHom₂AtEveryPrime A c t (Multiplicative.ofAdd a) ∈ V ↔ (p : ℤ_[p]) ^ k ∣ a := by
  haveI : Finite (X.F ⧸ V) := V.quotient_finite_of_isOpen hV
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨k, h1, h2, -⟩ := exists_procyclic_pow_eq_inf_open (continuous_conjCuspParam_atEveryPrime (A := A) c t) (V := V)
  exact ⟨k, conjCuspParam_one_atEveryPrime (A := A) c t ▸ h1, h2⟩

omit hG in
theorem relIndex_cusp_conj_eq_atEveryPrime (A : ArithAtEveryPrime X) (c : Fin X.n) (t : X.F) {v s : X.F} (hv : v ∈ V) (hs : s ∈ Cyc (X.x c)) :
    V.relIndex (Cyc (v * t * s * X.x c * (v * t * s)⁻¹)) = V.relIndex (Cyc (t * X.x c * t⁻¹)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, h1, h2⟩ := exists_relIndex_cusp_eq_pow_atEveryPrime (A := A) hV c t
  obtain ⟨k', h3, h4⟩ := exists_relIndex_cusp_eq_pow_atEveryPrime (A := A) hV c (v * t * s)
  have h5 : ∀ a : ℤ_[p], (p : ℤ_[p]) ^ k' ∣ a ↔ (p : ℤ_[p]) ^ k ∣ a := fun a => by
    rw [← h2, ← h4, conjCuspParam_mul_atEveryPrime _ _ _ hs, V.mul_mem_cancel_right (inv_mem hv), V.mul_mem_cancel_left hv]
  have h6 := fun a b : ℕ => pow_dvd_pow_iff (a := (p : ℤ_[p])) (Nat.cast_ne_zero.2 hp.ne_zero)
    PadicInt.prime_p.not_unit (n := a) (m := b)
  rw [h1, h3, le_antisymm ((h6 _ _).1 ((h5 _).1 dvd_rfl)) ((h6 _ _).1 ((h5 _).2 dvd_rfl))]

open Classical in
theorem sum_inertiaExponent_eq_index_mul_atEveryPrime (hC : Cus_Cut_atEveryPrime p) (hD : DifferentialOfPadicHom₄AtEveryPrime p) {B : Finset (Place (Qb p) T.KK)}
    (hB : Reps (placesConjugateUnder₂AtEveryPrime T V) (fun O => gnAtEveryPrime T V O ≠ 1) B) : ∃ la : ℤ_[p],
      (∀ c t, ∑ O ∈ B.filter (IsBranchPlaceOverCusp₂AtEveryPrime T V c t), hhAtEveryPrime T V O = (V.relIndex (Cyc (t * X.x c * t⁻¹)) : ℤ_[p]) * la) ∧
      ∀ c, ∑ O ∈ B.filter (fun O => cuAtEveryPrime T O = c), hhAtEveryPrime T V O = (V.index : ℤ_[p]) * la := by
  have hp : p.Prime := Fact.out
  haveI : Finite (X.F ⧸ V) := V.quotient_finite_of_isOpen hV
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨N, c, t, h1, h2⟩ := (hC X A V hV).2
  obtain ⟨-, -, h3⟩ := h2 _ fun _ => rfl
  choose k hk1 hk2 using fun i => exists_relIndex_cusp_eq_pow_atEveryPrime (A := A) hV (c i) (t i)
  choose f hf hfu using fun O : Place (Qb p) T.KK => h1 (cuAtEveryPrime T O) (tuAtEveryPrime T O)
  have hR : ∀ i, ∀ O ∈ B, IsBranchPlaceOverCusp₂AtEveryPrime T V (c i) (t i) O ↔ f O = i := fun i O hO =>
    ⟨fun h => (hfu O i ⟨h.2.1.symm, h.2.1 ▸ h.2.2⟩).symm, fun h => by
      subst h
      exact ⟨hB.1 O hO, (hf O).1.symm, (hf O).1.symm ▸ (hf O).2⟩⟩
  have hfil : ∀ i, B.filter (IsBranchPlaceOverCusp₂AtEveryPrime T V (c i) (t i)) = B.filter (fun O => f O = i) := fun i =>
    Finset.filter_congr (hR i)
  have hgn : ∀ O, ∃ v ∈ V, gnAtEveryPrime T V O = v * ConjugateCuspPowerHom₂AtEveryPrime A (c (f O)) (t (f O)) (Multiplicative.ofAdd (hhAtEveryPrime T V O)) * v⁻¹ := by
    intro O
    obtain ⟨g1, v, hv, s, hs, g2⟩ := hf O
    exact ⟨v, hv, by rw [← inertiaExponent_spec_atEveryPrime hG hV O, g1, ← conjCuspParam_mul_atEveryPrime _ _ _ hs, ← g2]⟩
  have hdv : ∀ O, ∃ a, hhAtEveryPrime T V O = (p : ℤ_[p]) ^ k (f O) * a := fun O => by
    obtain ⟨v, hv, g1⟩ := hgn O
    have := (inertiaGenerator_mem_atEveryPrime hG hV O).1
    rw [g1, V.mul_mem_cancel_right (inv_mem hv), V.mul_mem_cancel_left hv] at this
    exact (hk2 _ _).1 this
  choose h' hh' using hdv
  let lam : Fin N → ℤ_[p] := fun i => ∑ O ∈ B.filter (fun O => f O = i), h' O
  have hlam : ∀ i, ∑ O ∈ B.filter (fun O => f O = i), hhAtEveryPrime T V O = (p : ℤ_[p]) ^ k i * lam i := fun i => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun O hO => by rw [hh', (Finset.mem_filter.1 hO).2]
  have hrel : ∀ r : Fin N → ℤ_[p], ∑ i, r i = 0 → ∑ i, lam i * r i = 0 := fun r hr => by
    obtain ⟨⟨l, hl, hl2⟩, -⟩ := h3 r hr
    rw [← sum_hom_inertiaGenerator_eq_zero_atEveryPrime hG hV hD hB hl, ← Finset.sum_fiberwise_of_maps_to (g := f) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun O hO => ?_
    obtain rfl := (Finset.mem_filter.1 hO).2
    obtain ⟨v, hv, g1⟩ := hgn O
    have g2 : ∀ a, laS (ConjugateCuspPowerHom₂AtEveryPrime A (c (f O)) (t (f O))) ((p : ℤ_[p]) ^ k (f O)) a ∈ V := fun a =>
      (hk2 _ _).2 (Dvd.intro _ rfl)
    have g3 := isHom_apply_padicHom (continuous_scaledPadicHom (continuous_conjCuspParam_atEveryPrime _ _) _) g2 hl (h' O)
    have g4 := g2 (Multiplicative.ofAdd (h' O))
    rw [scaledPadicHom_apply, ← hh'] at g3 g4
    rw [scaledPadicHom_apply, mul_one, ← Nat.cast_pow, padicHom_natCast, conjCuspParam_one_atEveryPrime, ← hk1, hl2] at g3
    have g5 := hl.2 _ (inv_mem hv) _ hv
    have g6 := hl.2 _ V.one_mem _ V.one_mem
    rw [inv_mul_cancel] at g5
    rw [one_mul] at g6
    rw [g1, hl.2 _ (mul_mem hv g4) _ (inv_mem hv), hl.2 _ hv _ g4, g3]
    linear_combination g5 + g6
  have heq : ∀ i j, lam i = lam j := fun i j => by
    have := hrel (Pi.single i 1 - Pi.single j 1) (by simp [Finset.sum_sub_distrib])
    simpa [mul_sub, Finset.sum_sub_distrib, Pi.single_apply, sub_eq_zero] using this
  obtain ⟨i0, -⟩ := h1 ⟨0, X.hyp.2.1.1⟩ 1
  refine ⟨lam i0, fun c0 t0 => ?_, fun c0 => ?_⟩
  · obtain ⟨i, ⟨rfl, v, hv, s, hs, rfl⟩, -⟩ := h1 c0 t0
    rw [relIndex_cusp_conj_eq_atEveryPrime hV A _ _ hv hs, hk1, Nat.cast_pow, heq i0 i, ← hlam, ← hfil]
    refine Finset.sum_congr (Finset.filter_congr fun O _ => and_congr_right fun _ => and_congr_right fun _ => ?_)
      fun _ _ => rfl
    constructor
    · rintro ⟨v', hv', s', hs', h⟩
      exact ⟨v' * v, mul_mem hv' hv, s * s', mul_mem hs hs', by rw [h]; group⟩
    · rintro ⟨v', hv', s', hs', h⟩
      exact ⟨v' * v⁻¹, mul_mem hv' (inv_mem hv), s⁻¹ * s', mul_mem (inv_mem hs) hs', by rw [h]; group⟩
  · rw [← sum_relIndex_doubleCoset_eq_index V (Cyc (X.x c0)) (Finset.univ.filter fun i => c i = c0) t (fun i => Cyc (t i * X.x c0 * (t i)⁻¹))
      (fun i g => AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.mem_cyc_conj_iff_conj_mem _ _ _) fun g => by simpa using h1 c0 g,
      ← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ.filter fun i => c i = c0) fun O hO =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (hf O).1.trans (Finset.mem_filter.1 hO).2⟩,
      Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain rfl := (Finset.mem_filter.1 hi).2
    rw [hk1, Nat.cast_pow, heq i0 i, ← hlam, Finset.filter_filter]
    exact Finset.sum_congr (Finset.filter_congr fun O _ =>
      ⟨fun h => h.2, fun h => ⟨h ▸ (hf O).1.symm, h⟩⟩) fun _ _ => rfl

end

end AbsoluteGrothendieck.CrossedProductTowers.LA
