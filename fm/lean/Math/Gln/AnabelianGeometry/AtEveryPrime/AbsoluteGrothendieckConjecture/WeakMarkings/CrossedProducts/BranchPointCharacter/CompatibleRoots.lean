import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointCharacter.CompatibleRoots
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.StabiliserGenerator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProducts

namespace AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK)

theorem exists_congruentToConstant_of_valuation_eq_one_atEveryPrime (u : T.KK) (hu : O.1.valuation u = 1) : ∃ c : Qb p, c ≠ 0 ∧ congruentToConstant O.1 u c := by
  haveI := finiteDimensional_ratFunc_fixedField_top₂_atEveryPrime T
  haveI := isGalois_tower_over_fixedField₂_atEveryPrime T ⊤
  obtain ⟨t, ht⟩ := exists_isUnif_thm (placeBelowInFixedFieldAtEveryPrime T ⊤ O)
  let E := FiniteGaloisIntermediateField.adjoin (T.M ⊤) ({u} : Set T.KK)
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := stabiliser_action_finite_level (k := Qb p) (O := O.1) (placeBelowInFixedField_val_atEveryPrime T ⊤ O).symm ht
    E.toIntermediateField
  exact h u (FiniteGaloisIntermediateField.subset_adjoin _ _ rfl) hu

theorem exists_valuation_pow_eq_parameter_atEveryPrime {y : X.F} (hy : T.GaussTowerMapsPlace y O O) (k : ℕ) (hk : y ^ p ^ k ≠ 1) {t : T.M ⊤}
    (ht : IsUnif (placeBelowInFixedFieldAtEveryPrime T ⊤ O) t) : ∃ s : T.KK, O.1.valuation s ^ p ^ k = O.1.valuation (t : T.KK) := by
  haveI := finiteDimensional_ratFunc_fixedField_top₂_atEveryPrime T
  haveI := isGalois_tower_over_fixedField₂_atEveryPrime T ⊤
  have hp : p.Prime := Fact.out
  have hyD : y ∈ T.D ⊓ ⊤ := ⟨hy.1, trivial⟩
  have hyk : y ^ p ^ k ∈ T.D := T.D.pow_mem hy.1 _
  obtain ⟨z, hz⟩ : ∃ z, T.a (y ^ p ^ k) z ≠ z := by
    by_contra h
    push_neg at h
    exact hk (eq_of_decomposition_act_eq_atEveryPrime T hyk T.D.one_mem fun z => by rw [h, decomposition_act_one_atEveryPrime])
  let E := FiniteGaloisIntermediateField.adjoin (T.M ⊤) ({z} : Set T.KK)
  obtain ⟨s, e, -, s0, -, h1, h2, -, -, h3, h4, -⟩ := stabiliser_action_finite_level (k := Qb p) (O := O.1) (placeBelowInFixedField_val_atEveryPrime T ⊤ O).symm ht
    E.toIntermediateField
  obtain ⟨n, hn⟩ := exists_finrank_galois_subextension_eq_pow_atEveryPrime T ⊤ isOpen_univ E.toIntermediateField
  rw [hn] at h1
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp h1
  let σ := infToTowerGaloisGroupAtEveryPrime T ⊤ ⟨y, hyD⟩
  have hσ : stabilisesValuationRing O.1 σ := fun z => by rw [infToTowerGaloisGroup_apply_atEveryPrime]; exact hy.2 z
  have hpow : ∀ (m : ℕ) (a : T.KK), (σ ^ m) a = T.a (y ^ m) a := fun m a => by
    rw [← map_pow, infToTowerGaloisGroup_apply_atEveryPrime, SubgroupClass.coe_pow]
  rcases le_total k j with h5 | h5
  · exact ⟨s ^ p ^ (j - k), by rw [map_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel h5]; exact h2.symm⟩
  · obtain ⟨c, c1, c2⟩ := h3 σ hσ
    have c3 := acts_npow O.2.1 hσ s0 c2 (p ^ k)
    rw [← Nat.add_sub_cancel' h5, pow_add, pow_mul c, c1, one_pow, ← pow_add, Nat.add_sub_cancel' h5] at c3
    exact (hz ((hpow _ z).symm.trans (h4 _ ((valuationRingStabiliser O.1).pow_mem hσ _) c3 z
      (FiniteGaloisIntermediateField.subset_adjoin _ _ rfl)))).elim

theorem valuation_eq_one_of_pow_eq_one₁₃_atEveryPrime {u : T.KK} {n : ℕ} (hn : n ≠ 0) (h : O.1.valuation u ^ n = 1) : O.1.valuation u = 1 :=
  (pow_eq_one_iff.mp h).resolve_right hn

theorem exists_compatible_root_succ_atEveryPrime {t : T.KK} (ht0 : t ≠ 0) (k : ℕ) (a : T.KK) (ha : O.1.valuation a ^ p ^ k = O.1.valuation t)
    (hr : ∃ r : T.KK, O.1.valuation r ^ p ^ (k + 1) = O.1.valuation t) :
    ∃ b : T.KK, O.1.valuation b ^ p ^ (k + 1) = O.1.valuation t ∧ congruentToConstant O.1 (b ^ p / a) (1 : Qb p) := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, hr⟩ := hr
  have hvt : O.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  have ha0 : O.1.valuation a ≠ 0 := fun h => hvt (by rw [← ha, h, zero_pow (pow_ne_zero _ hp.ne_zero)])
  set u := r ^ p / a
  have hu : O.1.valuation u = 1 := by
    refine valuation_eq_one_of_pow_eq_one₁₃_atEveryPrime T O (pow_ne_zero k hp.ne_zero) ?_
    rw [map_div₀, map_pow, div_pow, ← pow_mul, ← pow_succ', hr, ← ha, div_self (pow_ne_zero _ ha0)]
  obtain ⟨c, hc0, hcu⟩ := exists_congruentToConstant_of_valuation_eq_one_atEveryPrime T O u hu
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
  have hd0 : d ≠ 0 := by rintro rfl; exact hc0 (by rw [← hd, zero_pow hp.ne_zero])
  refine ⟨r / algebraMap (Qb p) T.KK d, ?_, ?_⟩
  · rw [map_div₀, valuation_algebraMap_const_eq_one₅ O.2.1 hd0, div_one, hr]
  · have e1 : (r / algebraMap (Qb p) T.KK d) ^ p / a = u * algebraMap (Qb p) T.KK c⁻¹ := by
      rw [div_pow, ← map_pow, hd, map_inv₀]
      simp only [u]
      ring
    rw [e1]
    have h2 : congruentToConstant O.1 (algebraMap (Qb p) T.KK c⁻¹) c⁻¹ := by
      unfold congruentToConstant; rw [sub_self, map_zero]; exact zero_lt_one
    have h3 := congruentToConstant_mul O.2.1 hcu h2
    rwa [mul_inv_cancel₀ hc0] at h3

theorem exists_compatible_root_system_atEveryPrime {t : T.KK} (ht0 : t ≠ 0) (hroot : ∀ k : ℕ, ∃ r : T.KK, O.1.valuation r ^ p ^ k = O.1.valuation t) :
    ∃ s : ℕ → T.KK, s 0 = t ∧ (∀ k, O.1.valuation (s k) ^ p ^ k = O.1.valuation t) ∧
      ∀ k, congruentToConstant O.1 (s (k + 1) ^ p / s k) (1 : Qb p) := by
  choose f hf1 hf2 using fun (k : ℕ) (a : {a : T.KK // O.1.valuation a ^ p ^ k = O.1.valuation t}) =>
    exists_compatible_root_succ_atEveryPrime T O ht0 k a.1 a.2 (hroot (k + 1))
  let g : ∀ k, {a : T.KK // O.1.valuation a ^ p ^ k = O.1.valuation t} := fun k =>
    Nat.rec (motive := fun k => {a : T.KK // O.1.valuation a ^ p ^ k = O.1.valuation t})
      ⟨t, by simp⟩ (fun k a => ⟨f k a, hf1 k a⟩) k
  exact ⟨fun k => (g k).1, rfl, fun k => (g k).2, fun k => hf2 k (g k)⟩

theorem valuation_act_lt_one_iff₃_atEveryPrime {e : T.E} (hK : ∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) (z : T.KK) :
    O.1.valuation (T.act e z) < 1 ↔ O.1.valuation z < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₂, valuation_lt_one_iff_eq_zero_or_inv_not_mem₂, map_eq_zero_iff _ (T.act e).injective, ← map_inv₀, ← hK]

theorem congruentToConstant_act_atEveryPrime {e : T.E} (hK : ∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) {x : T.KK} {c : Qb p} (h : congruentToConstant O.1 x c) :
    congruentToConstant O.1 (T.act e x) ((((e : CrossedProductGroupAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) c) := by
  unfold congruentToConstant at *
  rw [← T.semi, ← map_sub, valuation_act_lt_one_iff₃_atEveryPrime T O hK]; exact h

theorem congruentToConstant_act_one_atEveryPrime {e : T.E} (hK : ∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) {x : T.KK} (h : congruentToConstant O.1 x (1 : Qb p)) :
    congruentToConstant O.1 (T.act e x) (1 : Qb p) := by
  have := congruentToConstant_act_atEveryPrime T O hK h
  rwa [map_one] at this

end

end AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
