import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.RiemannHurwitz
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.RiemannHurwitz.PlaceCount
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.RiemannHurwitz.PlacesUnderCusps

namespace AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.DE

noncomputable section
variable (p : ℕ) [Fact p.Prime]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem riemannHurwitz_tower_atEveryPrime (h : InAtEveryPrime p) : TowerRiemannHurwitzAtEveryPrime p := by
  intro X A T V _ _ N cc t hF hV hC
  classical
  have hD := mem_D_of_full_atEveryPrime T.toPre0AtEveryPrime hF
  have hDt : T.D = ⊤ := eq_top_iff.mpr fun d _ => hD d
  have hcu : ∀ c : Fin X.n, ∃ O : Place (Qb p) T.KK, ∀ d, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (X.x c) := fun c => by
    obtain ⟨O, hO, -⟩ := hF.2.2.1 c 1
    exact ⟨O, fun d => by rw [hO, show (1 : X.F) * X.x c * 1⁻¹ = X.x c by group]⟩
  choose Oc hOc using hcu
  have := finiteDimensional_fixedField_top_atEveryPrime T.toPre0AtEveryPrime V
  have hdeg : Module.finrank (T.M ⊤) (T.M V) = V.index := by
    have h1 := (h.w.gal X A T.toPre0AtEveryPrime ⊤ isOpen_univ).2.2.2.1 V hV le_top
    rw [hDt, top_inf_eq, top_inf_eq, Subgroup.relIndex_top_right,
      ← Module.finrank_mul_finrank (RatFunc (Qb p)) (T.M ⊤) (T.M V)] at h1
    have hpos : 0 < Module.finrank (RatFunc (Qb p)) (T.M ⊤) := Module.finrank_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans (mul_comm _ _))
  obtain ⟨hπ0, hF2⟩ := FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds (Qb p) (T.M ⊤) (T.M V)
  choose π hπ using hπ0
  choose tb htb using fun b : Place (Qb p) (T.M ⊤) => exists_isUnif_thm b
  let e : Place (Qb p) (T.M V) → ℤ := fun V' => FunctionFieldAdelesRiemannRoch.ord V' (algebraMap (T.M ⊤) (T.M V) (tb (π V')))
  have he : ∀ (V' : Place (Qb p) (T.M V)) (V0 : Place (Qb p) (T.M ⊤)) (s : T.M ⊤),
      V'.1.comap (algebraMap (T.M ⊤) (T.M V)) = V0.1 → IsUnif V0 s →
      e V' = FunctionFieldAdelesRiemannRoch.ord V' (algebraMap (T.M ⊤) (T.M V) s) := by
    intro V' V0 s hV0 hs
    have e0 : V0 = π V' := Subtype.ext (hV0.symm.trans (hπ V'))
    subst e0
    show FunctionFieldAdelesRiemannRoch.ord V' _ = _
    rw [FunctionFieldAdelesRiemannRoch.ord_algebraMap_eq_ramification_mul hV0 (htb _) s, FunctionFieldAdelesRiemannRoch.ord_unif _ hs, mul_one]
  obtain ⟨-, hrh⟩ := FunctionFieldAdelesRiemannRoch.riemannHurwitzFormula_holds₄ (Qb p) (T.M ⊤) (T.M V) e he
  have hπb : ∀ b, ∀ V' ∈ towerPlacesOverAtEveryPrime T.toPre0AtEveryPrime V b, π V' = b := fun b V' hV' =>
    Subtype.ext ((hπ V').symm.trans hV')
  have hsum : ∀ b, (towerPlacesOverAtEveryPrime T.toPre0AtEveryPrime V b).Finite ∧ (∀ V' ∈ towerPlacesOverAtEveryPrime T.toPre0AtEveryPrime V b, 1 ≤ e V') ∧
      ∑ᶠ V' ∈ towerPlacesOverAtEveryPrime T.toPre0AtEveryPrime V b, e V' = Module.finrank (T.M ⊤) (T.M V) := fun b => by
    obtain ⟨h1, h2, h3⟩ := hF2 b (tb b) (htb b)
    refine ⟨h1, fun V' hV' => ?_, ?_⟩
    · show 1 ≤ FunctionFieldAdelesRiemannRoch.ord V' _
      rw [hπb b V' hV']; exact h2 V' hV'
    · rw [← h3]
      exact finsum_mem_congr rfl fun V' hV' => by show FunctionFieldAdelesRiemannRoch.ord V' _ = _; rw [hπb b V' hV']
  have hfree : ∀ O : Place (Qb p) T.KK, (∀ g, T.MapsPlaceTo₃ g O O → g = 1) →
      ∀ V' ∈ towerPlacesOverAtEveryPrime T.toPre0AtEveryPrime V (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime ⊤ O), e V' = 1 := fun O hO => by
    obtain ⟨h1, h2, h3⟩ := hsum (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime ⊤ O)
    refine forall_eq_one_of_finsum_eq_ncard _ h1 e h2 ?_
    rw [h3, hdeg, ncard_towerPlacesOver_eq_index_atEveryPrime T V hV hD O hO]
  have hsupp : ∀ V', e V' - 1 ≠ 0 → V' ∈ ⋃ c, towerPlacesOverAtEveryPrime T.toPre0AtEveryPrime V (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime ⊤ (Oc c)) := by
    intro V' hne
    obtain ⟨O, hO⟩ := exists_place_comap_fixedField_eq_atEveryPrime T ⊤ (π V')
    have hb : fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime ⊤ O = π V' := Subtype.ext hO
    have hV' : V' ∈ towerPlacesOverAtEveryPrime T.toPre0AtEveryPrime V (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime ⊤ O) := by rw [hb]; exact hπ V'
    rcases stabilizer_trivial_or_over_cusp_atEveryPrime T hF Oc hOc O with hf | ⟨c, hc⟩
    · exact absurd (sub_eq_zero.mpr (hfree O hf V' hV')) hne
    · exact Set.mem_iUnion.mpr ⟨c, hc ▸ hV'⟩
  have hdis : Pairwise (Function.onFun Disjoint fun c => towerPlacesOverAtEveryPrime T.toPre0AtEveryPrime V (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime ⊤ (Oc c))) :=
    fun c c' hne => Set.disjoint_left.mpr fun V' h1 h2 =>
      hne (cusp_eq_of_place_below_eq_atEveryPrime T (hOc c) (hOc c') (Subtype.ext ((h1 : _ = _).symm.trans h2)))
  have htot := finsum_eq_sum_finsum_mem_of_disjoint (fun V' => e V' - 1) _ (fun c => (hsum _).1) hdis hsupp
  have hc : ∀ c, ∑ᶠ V' ∈ towerPlacesOverAtEveryPrime T.toPre0AtEveryPrime V (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime ⊤ (Oc c)), (e V' - 1) =
      (V.index : ℤ) - (Finset.univ.filter fun i => cc i = c).card := fun c => by
    rw [finsum_mem_sub_one _ (hsum _).1 e _ (hsum _).2.2, hdeg, card_cusp_atEveryPrime T V hV hD (Oc c) cc t c (hOc c) hC]
  simp_rw [hc] at htot
  have hN : (N : ℤ) = ∑ c : Fin X.n, ((Finset.univ.filter fun i => cc i = c).card : ℤ) := by
    have := Finset.card_eq_sum_card_fiberwise (f := cc) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← hN] at htot
  rw [hdeg] at hrh
  rw [hrh, htot]
  ring

end

end AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂
