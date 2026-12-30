import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.RamificationAtCusps.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.RamificationAtCusps.BranchPointSum


namespace AbsoluteGrothendieck.CrossedProductTowers.LA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.GA

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {T : PreAtEveryPrime A} {V V' : Subgroup X.F}

theorem le_rel_atEveryPrime (D V V' : Subgroup X.F) (h : V' ≤ V) : (D ⊓ V').relIndex (D ⊓ V) = V'.relIndex (D ⊓ V) := by
  rw [← Subgroup.inf_relIndex_right V', inf_left_comm, inf_eq_left.2 h]
variable (hG : GaloisTheoryStatementAtEveryPrime p) (hC : Cus_Cut_atEveryPrime p) (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) (h : V' ≤ V)
include hG hC hV hV' h

theorem le_small_atEveryPrime [V'.Normal] (O : Place (Qb p) T.KK) : (gnAtEveryPrime T V' O ≠ 1 ↔ gnAtEveryPrime T V O ≠ 1) ∧
    hhAtEveryPrime T V' O = (V'.relIndex (Cyc (gnAtEveryPrime T V O)) : ℤ_[p]) * hhAtEveryPrime T V O := by
  haveI : Finite (X.F ⧸ V') := V'.quotient_finite_of_isOpen hV'
  haveI : V'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have e1 : laS (ConjugateCuspPowerHom₂AtEveryPrime A (cuAtEveryPrime T O) (tuAtEveryPrime T O)) (hhAtEveryPrime T V O) (Multiplicative.ofAdd 1) = gnAtEveryPrime T V O := by
    rw [scaledPadicHom_apply, mul_one, inertiaExponent_spec_atEveryPrime hG hV]
  have h1 := inertiaGenerator_eq_atEveryPrime hG hV' (lb_pow_atEveryPrime h hV hV' (continuous_scaledPadicHom (continuous_conjCuspParam_atEveryPrime _ _) _) (e1 ▸ inertiaGenerator_spec_atEveryPrime hG hV O))
  rw [← padicHom_natCast, e1, scaledPadicHom_apply, ← inertiaExponent_spec_atEveryPrime hG hV' O] at h1
  have h2 : hhAtEveryPrime T V' O = hhAtEveryPrime T V O * (V'.relIndex (Cyc (gnAtEveryPrime T V O)) : ℤ_[p]) :=
    Multiplicative.ofAdd.injective (conjCuspParam_injective_atEveryPrime _ _ h1)
  have h3 : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → (gnAtEveryPrime T W O = 1 ↔ hhAtEveryPrime T W O = 0) := fun W hW => by
    rw [← inertiaExponent_spec_atEveryPrime hG hW O, map_eq_one_iff _ (conjCuspParam_injective_atEveryPrime _ _), ofAdd_eq_one]
  refine ⟨not_congr ?_, by rw [h2, mul_comm]⟩
  rw [h3 V' hV', h3 V hV, h2, mul_eq_zero, or_iff_left]
  exact Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero

open Classical in
theorem le_sum_atEveryPrime [V'.Normal] {B B' : Finset (Place (Qb p) T.KK)} (hB : Reps (placesConjugateUnder₂AtEveryPrime T V) (fun O => gnAtEveryPrime T V O ≠ 1) B)
    (hB' : Reps (placesConjugateUnder₂AtEveryPrime T V') (fun O => gnAtEveryPrime T V' O ≠ 1) B') (c : Fin X.n) :
    ∑ O ∈ B'.filter (fun O => cuAtEveryPrime T O = c), hhAtEveryPrime T V' O =
      ((T.D ⊓ V').relIndex (T.D ⊓ V) : ℤ_[p]) * ∑ O ∈ B.filter (fun O => cuAtEveryPrime T O = c), hhAtEveryPrime T V O := by
  haveI : Finite (X.F ⧸ V') := V'.quotient_finite_of_isOpen hV'
  haveI : V'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hex : ∀ O', ∃ (O : Place (Qb p) T.KK) (d : ↥(T.D ⊓ V)), O' ∈ B' → O ∈ B ∧ T.MapsPlaceTo₃ d O O' := fun O' => by
    by_cases h0 : O' ∈ B'
    · obtain ⟨O, h1, d, h2, h3⟩ := hB.2.2 O' ((le_small_atEveryPrime hG hC hV hV' h O').1.1 (hB'.1 O' h0))
      exact ⟨O, ⟨d, h3.1, h2⟩, fun _ => ⟨h1, h3⟩⟩
    · exact ⟨O', 1, fun h1 => absurd h1 h0⟩
  choose f t hf using hex
  have hm := fun O' (h0 : O' ∈ B') => inertiaExponent_translate_atEveryPrime hG hV hC (t O').2.2 (hf O' h0).2 (hB.1 _ (hf O' h0).1)
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := B.filter fun O => cuAtEveryPrime T O = c) fun O' h0 =>
    Finset.mem_filter.2 ⟨(hf O' (Finset.mem_filter.1 h0).1).1,
      (hm O' (Finset.mem_filter.1 h0).1).2.2.1.symm.trans (Finset.mem_filter.1 h0).2⟩, Finset.mul_sum]
  refine Finset.sum_congr rfl fun O hO => ?_
  obtain ⟨hOB, rfl⟩ := Finset.mem_filter.1 hO
  have hle : ∀ O1, Cyc (gnAtEveryPrime T V O1) ≤ T.D ⊓ V := fun O1 g hg =>
    ⟨(((inertiaGenerator_spec_atEveryPrime hG hV O1).1 g).1 hg).2.1, (((inertiaGenerator_spec_atEveryPrime hG hV O1).1 g).1 hg).1⟩
  have h1 := sum_relIndex_doubleCoset_eq_index (V'.subgroupOf (T.D ⊓ V)) ((Cyc (gnAtEveryPrime T V O)).subgroupOf (T.D ⊓ V)) (B'.filter fun O' => f O' = O) t
    (fun O' => (Cyc ((t O' : X.F) * gnAtEveryPrime T V O * (t O' : X.F)⁻¹)).subgroupOf (T.D ⊓ V))
    (fun O' g => AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.mem_cyc_conj_iff_conj_mem _ _ _) fun g => ?_
  · rw [le_rel_atEveryPrime _ _ _ h, Subgroup.relIndex, ← h1, Nat.cast_sum, Finset.sum_mul, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun O' h0 => ⟨fun h => h.2, fun h => ⟨h ▸ (hm O' h0).2.2.1, h⟩⟩)
      fun O' h0 => ?_
    obtain ⟨h2, rfl⟩ := Finset.mem_filter.1 h0
    rw [(le_small_atEveryPrime hG hC hV hV' h O').2, (hm O' h2).2.2.2.2, ← (hm O' h2).1, Subgroup.relIndex_subgroupOf (hle O')]
  obtain ⟨O1, g1⟩ := lb_ex_atEveryPrime (T := T.toPre0AtEveryPrime) g.2.1 O
  have g2 : gnAtEveryPrime T V' O1 ≠ 1 := (le_small_atEveryPrime hG hC hV hV' h O1).1.2 (inertiaExponent_translate_atEveryPrime hG hV hC g.2.2 g1 (hB.1 O hOB)).2.1
  obtain ⟨O', g3, d, g4, g5⟩ := hB'.2.2 O1 g2
  have g6 := lb_mv_mul_atEveryPrime (lb_mv_mul_atEveryPrime (hf O' g3).2 g5) (lb_mv_inv_atEveryPrime g1)
  have g7 : (g : X.F)⁻¹ * (d * t O') ∈ V := mul_mem (inv_mem g.2.2) (mul_mem (h g4) (t O').2.2)
  obtain rfl : f O' = O := hB.2.1 _ (hf O' g3).1 _ hOB ⟨_, g7, g6⟩
  refine ⟨O', ⟨Finset.mem_filter.2 ⟨g3, rfl⟩, ⟨d, g5.1, h g4⟩, g4, ⟨_, T.D.inv_mem g6.1, V.inv_mem g7⟩,
    inv_mem (((inertiaGenerator_spec_atEveryPrime hG hV _).1 _).2 ⟨g7, g6⟩), Subtype.ext (by simp [mul_assoc])⟩, ?_⟩
  rintro O2 ⟨k1, v, k2, u, k3, rfl⟩
  obtain ⟨k4, k5⟩ := Finset.mem_filter.1 k1
  have k6 := (((inertiaGenerator_spec_atEveryPrime hG hV _).1 _).1 k3).2
  have k7 := lb_mv_mul_atEveryPrime (lb_mv_mul_atEveryPrime (lb_mv_inv_atEveryPrime (k5 ▸ (hf O2 k4).2)) (lb_mv_inv_atEveryPrime k6)) g1
  have k8 : T.MapsPlaceTo₃ v O2 O1 := by simpa [mul_assoc] using k7
  exact hB'.2.1 _ k4 _ g3 ((placeConjRel_equivalence_atEveryPrime T V').trans ⟨_, k2, k8⟩ ((placeConjRel_equivalence_atEveryPrime T V').symm ⟨_, g4, g5⟩))

end

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem lam_main_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hD : DifferentialOfPadicHom₄AtEveryPrime p) (hC : Cus_Cut_atEveryPrime p) : GaussPointLambdaExistsAtEveryPrime p := by
  classical
  intro X A T
  have hp : p.Prime := Fact.out
  let c0 : Fin X.n := ⟨0, X.hyp.2.1.1⟩
  have fi : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V.FiniteIndex := fun V hV =>
    haveI := V.quotient_finite_of_isOpen hV
    Subgroup.finiteIndex_of_finite_quotient
  have base : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) →
      (∀ (c : Fin X.n) (t : X.F), ∃ B h, T.BranchRepsOverCusp V (t * X.x c * t⁻¹) B h) ∧
      ∃ B la, Reps (placesConjugateUnder₂AtEveryPrime T V) (fun O => gnAtEveryPrime T V O ≠ 1) B ∧ T.Lam V la ∧ (∀ la', T.Lam V la' → la' = la) ∧
        ∑ O ∈ B.filter (fun O => cuAtEveryPrime T O = c0), hhAtEveryPrime T V O = (V.index : ℤ_[p]) * la := by
    intro V hV
    obtain ⟨B, hB⟩ := lc_B0_atEveryPrime (T := T) hG hV
    obtain ⟨la, h1, h2⟩ := sum_inertiaExponent_eq_index_mul_atEveryPrime hG hV hC hD hB
    have hR := fun c t => lc_filter (placeConjRel_equivalence_atEveryPrime T V) (R' := IsBranchPlaceOverCusp₂AtEveryPrime T V c t) hB (fun _ h => h.1) (RC_mv_atEveryPrime hG hV hC)
    have hO := fun c t => (branchRepsOverCusp_iff_atEveryPrime hG hV hC _ (hhAtEveryPrime T V)).2 ⟨hR c t, fun _ _ => rfl⟩
    refine ⟨fun c t => ⟨_, _, hO c t⟩, B, la, hB, fun c t B1 h h3 => ?_, fun la' h3 => ?_, h2 c0⟩
    · obtain ⟨h4, h5⟩ := (branchRepsOverCusp_iff_atEveryPrime hG hV hC _ _).1 h3
      rw [← h1, ← Finset.sum_congr rfl h5]
      exact lc_sum (placeConjRel_equivalence_atEveryPrime T V) h4 (hR c t) _ fun a b ha ⟨d, hd, hm⟩ => (inertiaExponent_translate_atEveryPrime hG hV hC hd hm ha.1).2.2.2.2.symm
    · have h4 := h3 c0 1 _ _ (hO c0 1)
      rw [h1] at h4
      haveI := fi V hV
      exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero) h4).symm
  have a0 : ∀ (V V' : Subgroup X.F) (la la' : ℤ_[p]), IsOpen (V : Set X.F) → IsOpen (V' : Set X.F) → V'.Normal →
      V' ≤ V → T.Lam V la → T.Lam V' la' →
      (V'.relIndex V : ℤ_[p]) * la' = ((T.D ⊓ V').relIndex (T.D ⊓ V) : ℤ_[p]) * la := by
    intro V V' la la' hV hV' hn h h1 h2
    obtain ⟨-, B, l, g1, -, g2, g3⟩ := base V hV
    obtain ⟨-, B', l', g4, -, g5, g6⟩ := base V' hV'
    have g7 := le_sum_atEveryPrime hG hC hV hV' h g1 g4 c0
    rw [g3, g6, ← g2 _ h1, ← g5 _ h2, ← Subgroup.relIndex_mul_index h, Nat.cast_mul] at g7
    haveI := fi V hV
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (Subgroup.FiniteIndex.index_ne_zero (H := V)))
      (by linear_combination g7)
  have core : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → IsOpen (V.normalCore : Set X.F) := fun V hV =>
    haveI := fi V hV
    V.normalCore.isOpen_of_isClosed_of_finiteIndex (V.normalCore_isClosed (V.isClosed_of_isOpen hV))
  have a1 : ∀ (V V' : Subgroup X.F) (la la' : ℤ_[p]), IsOpen (V : Set X.F) → IsOpen (V' : Set X.F) →
      V' ≤ V → T.Lam V la → T.Lam V' la' →
      (V'.relIndex V : ℤ_[p]) * la' = ((T.D ⊓ V').relIndex (T.D ⊓ V) : ℤ_[p]) * la := by
    intro V V' la la' hV hV' h h1 h2
    obtain ⟨-, -, l, -, g1, -⟩ := base _ (core V' hV')
    have g2 := a0 V _ la l hV (core V' hV') inferInstance (V'.normalCore_le.trans h) h1 g1
    have g3 := a0 V' _ la' l hV' (core V' hV') inferInstance V'.normalCore_le h2 g1
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ V'.normalCore_le h, ← Subgroup.relIndex_mul_relIndex _ (T.D ⊓ V') _
      (inf_le_inf_left _ V'.normalCore_le) (inf_le_inf_left _ h), Nat.cast_mul, Nat.cast_mul] at g2
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (relIndex_inf_ne_zero_of_isOpen₃_atEveryPrime T.toPre0AtEveryPrime V'.normalCore_le (core V' hV')))
      (by linear_combination g2 - (V'.relIndex V : ℤ_[p]) * g3)
  intro V hV
  obtain ⟨b1, B, l, -, b2, b3, -⟩ := base V hV
  refine ⟨b1, ⟨l, b2, b3⟩, fun la hla => ⟨fun V' la' hV' h h2 => a1 V V' la la' hV hV' h hla h2, fun h0 =>
    ⟨?_, fun V' la' hV' h2 h3 => ?_⟩⟩⟩
  · have bd : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → N.Normal → N ≤ V →
        ((N ⊔ (T.D ⊓ V)).relIndex V : ℤ_[p]) ∣ la := fun N hN hn h => by
      obtain ⟨-, -, l', -, g1, -⟩ := base N hN
      have g2 := a1 V N la l' hV hN h hla g1
      rw [← Subgroup.relIndex_mul_relIndex N (N ⊔ (T.D ⊓ V)) V le_sup_left (sup_le h inf_le_right),
        Subgroup.relIndex_sup_left, ← le_rel_atEveryPrime _ _ _ h, Nat.cast_mul, mul_assoc] at g2
      exact ⟨l', (mul_left_cancel₀ (Nat.cast_ne_zero.2 (relIndex_inf_ne_zero_of_isOpen₃_atEveryPrime T.toPre0AtEveryPrime h hN)) g2).symm⟩
    let m : Subgroup X.F → ℕ := fun N => (N ⊔ (T.D ⊓ V)).relIndex V
    let S : Set (Subgroup X.F) := {N | IsOpen (N : Set X.F) ∧ N.Normal ∧ N ≤ V}
    have hb : ∀ N ∈ S, m N ≤ p ^ la.valuation := fun N ⟨hN, hn, h⟩ => by
      obtain ⟨n, hn'⟩ := ga_proPGroup_atEveryPrime (X := X) N hN hn
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 ((Subgroup.relIndex_dvd_of_le_left V
        (le_sup_left : N ≤ N ⊔ (T.D ⊓ V))).trans (hn' ▸ N.relIndex_dvd_index_of_normal V))
      have g1 := bd N hN hn h
      rw [hj, Nat.cast_pow, ← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation la h0] at g1
      exact hj.trans_le (Nat.pow_le_pow_right hp.pos g1)
    obtain ⟨N0, ⟨k1, k2, k3⟩, k4⟩ := Set.Finite.exists_maximalFor' m S
      ((Set.finite_le_nat _).subset (by rintro _ ⟨N, hN, rfl⟩; exact hb N hN))
      ⟨V.normalCore, core V hV, inferInstance, V.normalCore_le⟩
    refine Subgroup.isOpen_mono (H₁ := N0) (le_trans ?_ (inf_le_left : T.D ⊓ V ≤ _)) k1
    have k5 := ProfiniteGrp.closedSubgroup_eq_sInf_open (G := X.F) ⟨T.D ⊓ V, ga_closedInf_atEveryPrime T.toPre0AtEveryPrime V hV⟩
    refine le_of_le_of_eq (le_sInf fun W hW0 => ?_) k5.symm
    have hW : IsOpen (W : Set X.F) := hW0.1
    have hW2 : T.D ⊓ V ≤ W := hW0.2
    have k6 : W.normalCore ⊓ N0 ∈ S := ⟨(core W hW).inter k1, inferInstance, inf_le_right.trans k3⟩
    have k7 : (W.normalCore ⊓ N0) ⊔ (T.D ⊓ V) ≤ N0 ⊔ (T.D ⊓ V) := sup_le_sup_right inf_le_right _
    have k8 := Subgroup.relIndex_mul_relIndex _ _ V k7 (sup_le k3 inf_le_right)
    haveI := fi _ (Subgroup.isOpen_mono (le_sup_left : _ ≤ (W.normalCore ⊓ N0) ⊔ (T.D ⊓ V)) k6.1)
    have k9 : m (W.normalCore ⊓ N0) ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have k10 : m N0 ≤ m (W.normalCore ⊓ N0) := Nat.le_of_dvd (Nat.pos_of_ne_zero k9) (Dvd.intro_left _ k8)
    have k11 : m (W.normalCore ⊓ N0) = m N0 := le_antisymm (k4 k6 k10) k10
    have k12 := Subgroup.relIndex_eq_one.1 (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (show m N0 ≠ 0 from k11 ▸ k9))
      (k8.trans (k11.trans (one_mul _).symm)))
    exact (le_sup_left.trans k12).trans (sup_le (inf_le_left.trans W.normalCore_le) hW2)
  · have hI := hV.inter hV'
    rw [← Subgroup.coe_inf] at hI
    obtain ⟨-, -, l', -, g1, -⟩ := base _ hI
    have g2 := a1 V _ la l' hV hI inf_le_left hla g1
    have g3 := a1 V' _ la' l' hV' hI inf_le_right h2 g1
    haveI := fi _ hI
    have g4 : (V ⊓ V').relIndex V' ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    rw [h3, mul_zero, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 g4)] at g3
    rw [g3, mul_zero, eq_comm, mul_eq_zero, or_iff_left h0] at g2
    exact relIndex_inf_ne_zero_of_isOpen₃_atEveryPrime T.toPre0AtEveryPrime inf_le_left hI (Nat.cast_eq_zero.1 g2)

end

end AbsoluteGrothendieck.CrossedProductTowers.LA
