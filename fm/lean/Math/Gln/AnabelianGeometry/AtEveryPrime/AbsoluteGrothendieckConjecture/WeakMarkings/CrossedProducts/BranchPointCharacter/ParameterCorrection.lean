import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointCharacter.ParameterCorrection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointCharacter.StabiliserCorrection

namespace AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK)
variable {s : ℕ → T.KK} {t : T.M ⊤}

theorem exists_fixes_roots_right_eq_atEveryPrime {ν : X.F} (hν : T.Gen ⊤ O ν) (ht : IsUnif (placeBelowInFixedFieldAtEveryPrime T ⊤ O) t) (hs0 : s 0 = t) (hs : ∀ k, s k ≠ 0)
    (hsv : ∀ k, O.1.valuation (s k) ^ p ^ k = O.1.valuation (t : T.KK))
    (hsc : ∀ k, congruentToConstant O.1 (s (k + 1) ^ p / s k) (1 : Qb p))
    {e : T.E} (hK : spKAtEveryPrime T O e) (het : T.act e (t : T.KK) = t) :
    ∃ e' : T.E, spPAtEveryPrime T O s e' ∧ (e' : CrossedProductGroupAtEveryPrime A).right = (e : CrossedProductGroupAtEveryPrime A).right := by
  haveI := finiteDimensional_ratFunc_fixedField_top₂_atEveryPrime T
  haveI := isGalois_tower_over_fixedField₂_atEveryPrime T ⊤
  haveI := compactSpace_inf_of_isOpen₂_atEveryPrime T ⊤ isOpen_univ
  have hp : p.Prime := Fact.out
  choose ζ hζ0 hζ using exists_act_root_div_congruentToConstant_atEveryPrime T O hs0 hs hsc hK het
  have hrel : ∀ k, ζ (k + 1) ^ p = ζ k := fun k => by
    have e1 := congruentToConstant_pow O.2.1 (hζ (k + 1)) p
    have h2 : (T.act e (s (k + 1)) / s (k + 1)) ^ p = (T.act e (s (k + 1) ^ p / s k) / (s (k + 1) ^ p / s k)) *
        (T.act e (s k) / s k) := by
      have hq0 : s (k + 1) ^ p / s k ≠ 0 := div_ne_zero (pow_ne_zero _ (hs _)) (hs k)
      have e2 : s (k + 1) ^ p = (s (k + 1) ^ p / s k) * s k := by rw [div_mul_cancel₀ _ (hs k)]
      rw [div_pow, ← map_pow, e2, map_mul, mul_div_cancel_right₀ _ (hs k)]
      field_simp
    have h1 : congruentToConstant O.1 (T.act e (s (k + 1) ^ p / s k) / (s (k + 1) ^ p / s k)) (1 : Qb p) := by
      have := congruentToConstant_mul O.2.1 (congruentToConstant_act_one_atEveryPrime T O hK (hsc k)) (congruentToConstant_inv O.2.1 one_ne_zero (hsc k)).2
      rwa [inv_one, mul_one, ← div_eq_mul_inv] at this
    have h3 := congruentToConstant_mul O.2.1 h1 (hζ k)
    rw [← h2, one_mul] at h3
    exact congruentToConstant_unique₂_atEveryPrime T O e1 h3
  have hz0 : ζ 0 = 1 := by
    refine congruentToConstant_unique₂_atEveryPrime T O (hζ 0) ?_
    rw [hs0, het, div_self (hs0 ▸ hs 0)]; exact congruentToConstant_one
  have hζp : ∀ j k, j ≤ k → ζ k ^ p ^ (k - j) = ζ j := fun j k h => by
    have := compatible_roots_pow_pow p ζ hrel j (k - j)
    rwa [Nat.add_sub_cancel' h] at this
  have hεp : ∀ j k, j ≤ k → AbsoluteGrothendieck.CrossedProductTowers.algClosureRootOfUnity p k ^ p ^ (k - j) = AbsoluteGrothendieck.CrossedProductTowers.algClosureRootOfUnity p j := fun j k h => by
    have := compatible_roots_pow_pow p (AbsoluteGrothendieck.CrossedProductTowers.algClosureRootOfUnity p) (AbsoluteGrothendieck.CrossedProductTowers.GA.epsK_succ_pow p) j (k - j)
    rwa [Nat.add_sub_cancel' h] at this
  obtain ⟨hνD, hνK⟩ := generator_mem_inf_and_stabilises_atEveryPrime T ⊤ hν
  let σν := infToTowerGaloisGroupAtEveryPrime T ⊤ ⟨ν, hνD⟩
  have hσν : stabilisesValuationRing O.1 σν := fun z => by rw [infToTowerGaloisGroup_apply_atEveryPrime]; exact hνK z
  have hεa : ∀ j, actsByConstant O.1 σν (s j) (AbsoluteGrothendieck.CrossedProductTowers.algClosureRootOfUnity p j) := fun j => by
    have := hν.2 (t : T.KK) (s j) j (isParameter_of_isUniformizer_atEveryPrime T ⊤ O ht) (hsv j)
    unfold actsByConstant congruentToConstant; rw [infToTowerGaloisGroup_apply_atEveryPrime]; exact this
  let S0 : Set (T.KK ≃ₐ[T.M ⊤] T.KK) := {σ | stabilisesValuationRing O.1 σ}
  let S1 : ℕ → Set (T.KK ≃ₐ[T.M ⊤] T.KK) := fun j => {σ | actsByConstant O.1 σ (s j) (ζ j)⁻¹}
  have c0 : IsClosed S0 := isClosed_stabilisesValuationRing O.1
  have c1 : ∀ j, IsClosed (S1 j) := fun j => closed_acts O.1 (s j) (ζ j)⁻¹
  let C : ℕ → Set ↥(T.D ⊓ ⊤) := fun k =>
    infToTowerGaloisGroupAtEveryPrime T ⊤ ⁻¹' S0 ∩ ⋂ (j : ℕ) (_ : j ≤ k), infToTowerGaloisGroupAtEveryPrime T ⊤ ⁻¹' S1 j
  have hCc : ∀ k, IsClosed (C k) := fun k =>
    (c0.preimage (continuous_infToTowerGaloisGroup_atEveryPrime T ⊤)).inter (isClosed_iInter fun j => isClosed_iInter fun _ =>
      (c1 j).preimage (continuous_infToTowerGaloisGroup_atEveryPrime T ⊤))
  have hCm : ∀ k, C (k + 1) ⊆ C k := fun k d hd =>
    ⟨hd.1, Set.mem_iInter₂.2 fun j hj => Set.mem_iInter₂.1 hd.2 j (hj.trans (Nat.le_succ k))⟩
  have hCn : ∀ k, (C k).Nonempty := fun k => by
    have hk : ((ζ k)⁻¹) ^ p ^ k = 1 := by
      have := hζp 0 k (Nat.zero_le k)
      rw [Nat.sub_zero, hz0] at this
      rw [inv_pow, this, inv_one]
    obtain ⟨m, -, hm⟩ := (AbsoluteGrothendieck.CrossedProductTowers.GA.epsK_isPrimitiveRoot p k).eq_pow_of_pow_eq_one hk
    refine ⟨⟨ν, hνD⟩ ^ m, ?_, Set.mem_iInter₂.2 fun j hj => ?_⟩
    · rw [Set.mem_preimage, map_pow]; exact (valuationRingStabiliser O.1).pow_mem hσν m
    · rw [Set.mem_preimage, map_pow]
      have h1 := acts_npow O.2.1 hσν (hs j) (hεa j) m
      rw [← hεp j k hj, ← pow_mul, mul_comm, pow_mul, hm, inv_pow, hζp j k hj] at h1
      exact h1
  obtain ⟨d0, hd0⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hCm hCn
    (hCc 0).isCompact hCc
  have hd0k : ∀ k, d0 ∈ C k := fun k => Set.mem_iInter.1 hd0 k
  have hdD : CrossedProductGroupAtEveryPrime.inl (d0 : X.F) ∈ T.E := d0.2.1
  let de : T.E := ⟨_, hdD⟩
  have hde : ∀ z, T.act de z = infToTowerGaloisGroupAtEveryPrime T ⊤ d0 z := fun z => by rw [infToTowerGaloisGroup_apply_atEveryPrime, decomposition_act_eq_act_atEveryPrime T hdD]
  have hst : stabilisesValuationRing O.1 (infToTowerGaloisGroupAtEveryPrime T ⊤ d0) := (hd0k 0).1
  have hKd : spKAtEveryPrime T O de := fun z => by rw [hde]; exact hst z
  refine ⟨de * e, ⟨keepsPlace_mul_atEveryPrime T O hKd hK, fun k => ?_⟩, by simp [de]⟩
  have h1 := congruentToConstant_map O.2.1 hst (hζ k)
  have h2 : actsByConstant O.1 (infToTowerGaloisGroupAtEveryPrime T ⊤ d0) (s k) (ζ k)⁻¹ := Set.mem_iInter₂.1 (hd0k k).2 k le_rfl
  unfold actsByConstant at h2
  have h3 := congruentToConstant_mul O.2.1 h1 h2
  rw [mul_inv_cancel₀ (hζ0 k)] at h3
  have h4 : infToTowerGaloisGroupAtEveryPrime T ⊤ d0 (T.act e (s k) / s k) * (infToTowerGaloisGroupAtEveryPrime T ⊤ d0 (s k) / s k) = T.act (de * e) (s k) / s k := by
    have : infToTowerGaloisGroupAtEveryPrime T ⊤ d0 (s k) ≠ 0 := (map_ne_zero_iff _ (infToTowerGaloisGroupAtEveryPrime T ⊤ d0).injective).2 (hs k)
    rw [map_div₀, div_mul_div_cancel₀ this, tower_act_mul_atEveryPrime, hde]
  rwa [h4] at h3

end

end AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
