import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusDegreeThree.Defs

namespace AbsoluteGrothendieck.MagnusFoxCusps.ReducedMagnusExpansion

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] {g : ℕ}
  {gen : Fin g × Fin 2 → V} {ρ : H0 →* MulAut V} {μ : V → List (Fin (g * 2)) → ℤ_[p]}
  {A : padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2) 2) (nonemptyWordLe (g * 2) 2) ℤ_[p]}
  {A3 : padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2) 3) (nonemptyWordLe (g * 2) 3) ℤ_[p]}
  {Θ : nonemptyWordLe (g * 2) 2 → nonemptyWordLe (g * 2) 2 → ℂ_[p]}
  {Θ3 : nonemptyWordLe (g * 2) 3 → nonemptyWordLe (g * 2) 3 → ℂ_[p]}

theorem blk3 (hμ : isMagnusSeries p gen μ) (hA : isMagnusCoordAction p ρ μ 2 A)
    (hA3 : isMagnusCoordAction p ρ μ 3 A3) (hΘ : isSenDerivMatrix p H0 (repMatrixComplexPadic p A) Θ)
    (hΘ3 : isSenDerivMatrix p H0 (repMatrixComplexPadic p A3) Θ3) :
    ∀ w w', Θ3 (wordLengthTwoToThree w) (wordLengthTwoToThree w') = Θ w w' := by
  intro w w'
  have hrho : ∀ σ ∈ H0, ∀ v : nonemptyWordLe (g * 2) 3 → ℂ_[p],
      (fun w => semilinearMatrixAction p (repMatrixComplexPadic p A3) σ v (wordLengthTwoToThree w)) =
        semilinearMatrixAction p (repMatrixComplexPadic p A) σ (fun w => v (wordLengthTwoToThree w)) := by
    intro σ hσ v
    funext w
    have e1 : ∀ b, A3 σ (wordLengthTwoToThree w) (letterWordLeThree b) = A σ w (wordOfLetter b) :=
      action_lengthThree_eq_on_letter hμ hA hA3 ⟨σ, hσ⟩ w
    have e2 : ∀ j k, A3 σ (wordLengthTwoToThree w) (pairWordLeThree j k) = A σ w (wordOfPair j k) :=
      action_lengthThree_eq_on_pair hμ hA hA3 ⟨σ, hσ⟩ w
    have z3 : ∀ a b c, A3 σ (wordLengthTwoToThree w) (wordThreeLengthThree a b c) = 0 := fun a b c =>
      hA3.2.1 σ _ _ (by show w.1.length < 3; have := w.2.2; omega)
    simp only [semilinearMatrixAction, tsum_fintype, repMatrixComplexPadic]
    rw [sum_nonemptyWordLe_three, sum_nonemptyWordLe_two]
    simp only [e1, e2, z3, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  have hdiff : ∀ v wv, hasSenDerivAt p H0 (repMatrixComplexPadic p A3) v wv →
      hasSenDerivAt p H0 (repMatrixComplexPadic p A) (fun w => v (wordLengthTwoToThree w)) (fun w => wv (wordLengthTwoToThree w)) := by
    rintro v wv ⟨-, Hv, hvo, hvH, hvf, hvt⟩
    refine ⟨tendsto_cofinite_zero_of_finite p _, Hv, hvo, hvH, fun σ hσ h1 => ?_, ?_⟩
    · rw [← hrho σ (hvH hσ) v, hvf σ hσ h1]
    · refine squeeze_zero' (Eventually.of_forall fun _ => ?_) ?_ hvt
      · exact Real.iSup_nonneg fun _ => norm_nonneg _
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        rw [← hrho σ (hvH hσ.1) v]
        exact vnorm_restrict_lengthTwo_le (p := p) (fun i => (cyclotomicCharCp p σ - 1)⁻¹ *
          (semilinearMatrixAction p (repMatrixComplexPadic p A3) σ v i - v i) - wv i)
  let L : (nonemptyWordLe (g * 2) 3 → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
    { toFun := fun v => (∑ x, Θ w x * v (wordLengthTwoToThree x)) - ∑ y, Θ3 (wordLengthTwoToThree w) y * v y
      map_add' := fun a b => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring }
  have hL0 : ∀ u, (tendstoZeroCofinite p u ∧ ∃ wu, hasSenDerivAt p H0 (repMatrixComplexPadic p A3) u wu) → L u = 0 := by
    rintro u ⟨hu0, wu, hu⟩
    have h3 := hΘ3.1 u wu hu0 hu
    have h2 := hΘ.1 _ _ (tendsto_cofinite_zero_of_finite p _) (hdiff u wu hu)
    have h2w := congrFun h2 w
    have h3w := congrFun h3 (wordLengthTwoToThree w)
    simp only [infiniteMatrixMulVec_eq_sum] at h2w h3w
    show (∑ x, Θ w x * u (wordLengthTwoToThree x)) - ∑ y, Θ3 (wordLengthTwoToThree w) y * u y = 0
    rw [← h2w, ← h3w, sub_self]
  have hv := linearMap_eq_zero_of_dense_span p _ (fun v ε hε => hΘ3.2 v (tendsto_cofinite_zero_of_finite p v) ε hε) L hL0
    (Pi.single (wordLengthTwoToThree w') 1)
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, wordLengthTwoToThree_inj, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hv
  exact (sub_eq_zero.1 hv).symm

theorem isWordLeibniz_of_isSenDerivMatrix (hμ : isMagnusSeries p gen μ) (hA3 : isMagnusCoordAction p ρ μ 3 A3)
    (hΘ3 : isSenDerivMatrix p H0 (repMatrixComplexPadic p A3) Θ3) : isWordLeibniz Θ3 := by
  have hL := senDeriv_leibniz_concatStructureConst p H0 (repMatrixComplexPadic p A3) Θ3 hΘ3 (magnus_action_multiplicative_length_three hμ hA3)
  intro w u v z hz
  have h := congrFun (hL (Pi.single u 1) (Pi.single v 1)) w
  rw [cat_single u v z hz] at h
  simp only [infiniteMatrixMulVec_eq_sum, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  rw [h, Pi.add_apply]
  congr 1
  · unfold intStructureBilinear
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single v (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
    simp only [concatStructureConst, Pi.single_eq_same, mul_one]
    split_ifs <;> simp
  · unfold intStructureBilinear
    rw [Finset.sum_eq_single u (fun a _ ha => Finset.sum_eq_zero fun b _ => by
      simp [Pi.single_apply, ha]) (by simp)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [concatStructureConst, Pi.single_eq_same, one_mul]
    split_ifs <;> simp

theorem magnus_pow_coeff_length_le_three (hμ : isMagnusSeries p gen μ) (y : V) (hx1 : ∀ j, μ y [j] = 0) (n : ℕ) :
    (∀ a, μ (y ^ n) [a] = 0) ∧
      (∀ a b, μ (y ^ n) [a, b] = n * μ (y) [a, b]) ∧
        ∀ a b c, μ (y ^ n) [a, b, c] = n * μ (y) [a, b, c] := by
  have h0 := hμ.2.1
  induction n with
  | zero =>
    obtain ⟨h1, h2, h3⟩ := magnus_one_lengthThree_eq_zero hμ
    refine ⟨fun a => ?_, fun a b => ?_, fun a b c => ?_⟩
    · rw [pow_zero, h1]
    · rw [pow_zero, h2, Nat.cast_zero, zero_mul]
    · rw [pow_zero, h3, Nat.cast_zero, zero_mul]
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨fun a => ?_, fun a b => ?_, fun a b c => ?_⟩
    · rw [pow_succ, hμ.2.2.1, wordSeriesMul_singleton_of_nil_eq_one _ _ (h0 _) (h0 _), i1, hx1, add_zero]
    · rw [pow_succ, hμ.2.2.1, wordSeriesMul_pair_of_nil_eq_one _ _ (h0 _) (h0 _), i2, hx1]
      push_cast
      ring
    · rw [pow_succ, hμ.2.2.1, wordSeriesMul_triple_of_nil_eq_one _ _ (h0 _) (h0 _), i3, i1, hx1]
      push_cast
      ring

theorem magnus_pow_eq_mul_of_length_one_zero (hμ : isMagnusSeries p gen μ) (y : V) (hx1 : ∀ j, μ y [j] = 0) (n : ℕ) (w : nonemptyWordLe (g * 2) 3) :
    μ (y ^ n) w.1 = n * μ (y) w.1 := by
  obtain ⟨h1, h2, h3⟩ := magnus_pow_coeff_length_le_three hμ y hx1 n
  obtain ⟨w, hw1, hw2⟩ := w
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · simp at hw1
  · show μ _ [a] = _ * μ _ [a]
    rw [h1, hx1, mul_zero]
  · exact h2 a b
  · exact h3 a b c
  · simp only [List.length_cons] at hw2
    omega

theorem senDerivMatrix_fixes_magnus_length_three (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hμ : isMagnusSeries p gen μ) (y : V)
    (e' : Multiplicative ℤ_[p] →* V) (he' : Continuous e') (he1 : e' (Multiplicative.ofAdd 1) = y)
    (hρ : ∀ σ : H0, ρ σ y = e' (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))))
    (hy1 : ∀ j, μ y [j] = 0) (hA3 : isMagnusCoordAction p ρ μ 3 A3)
    (hΘ3 : isSenDerivMatrix p H0 (repMatrixComplexPadic p A3) Θ3) :
    infiniteMatrixMulVec p Θ3 (fun w => padicIntToComplexPadic p (μ y w.1)) = fun w => padicIntToComplexPadic p (μ y w.1) := by
  set m : nonemptyWordLe (g * 2) 3 → ℂ_[p] := fun w => padicIntToComplexPadic p (μ (y) w.1) with hm
  have hexp : ∀ (c : ℤ_[p]) (w : nonemptyWordLe (g * 2) 3),
      μ (e' (Multiplicative.ofAdd c)) w.1 = c * μ (y) w.1 := by
    intro c w
    have hF : Continuous fun c : ℤ_[p] => μ (e' (Multiplicative.ofAdd c)) w.1 :=
      (hμ.1 w.1).comp (he'.comp continuous_ofAdd)
    have hG : Continuous fun c : ℤ_[p] => c * μ (y) w.1 := continuous_id.mul continuous_const
    have h := PadicInt.denseRange_natCast.equalizer hF hG (funext fun n => by
      simp only [Function.comp_apply]
      have hpow : Multiplicative.ofAdd (n : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
        rw [← ofAdd_nsmul, nsmul_one]
      rw [hpow, map_pow, he1, magnus_pow_eq_mul_of_length_one_zero hμ y hy1 n w])
    exact congrFun h c
  have hrho : ∀ σ ∈ H0, semilinearMatrixAction p (repMatrixComplexPadic p A3) σ m = padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ) • m := by
    intro σ hσ
    have hfix : ∀ z : ℤ_[p], σ • padicIntToComplexPadic p z = padicIntToComplexPadic p z := fun z =>
      AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ z
    funext i
    have h := hA3.1 ⟨σ, hσ⟩ (y) i
    rw [hρ ⟨σ, hσ⟩, hexp] at h
    dsimp only at h
    simp only [semilinearMatrixAction, tsum_fintype, repMatrixComplexPadic, hm, Pi.smul_apply, smul_eq_mul, hfix]
    simp only [← map_mul]
    rw [← map_sum, h]
  have hdiff : hasSenDerivAt p H0 (repMatrixComplexPadic p A3) m m := by
    refine ⟨tendsto_cofinite_zero_of_finite p _, H0, hH0, le_rfl, fun σ hσ h1 => ?_, ?_⟩
    · rw [hrho σ hσ, inertiaCyclotomicCharVal, h1, Units.val_one]
      simp
    · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_)
      have hne := cyclotomicCharCp_sub_one_ne_zero p hσ.2
      have hc : padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ) = cyclotomicCharCp p σ := by
        rw [padicIntToComplexPadic_eq_algebraMap, cyclotomicCharCp]
      have e0 : (fun i => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p (repMatrixComplexPadic p A3) σ m i - m i) - m i) = 0 := by
        funext i
        rw [hrho σ hσ.1, Pi.smul_apply, smul_eq_mul, hc, Pi.zero_apply]
        field_simp
        ring
      have e1 : vectorSupNorm p (fun i => (cyclotomicCharCp p σ - 1)⁻¹ *
          (semilinearMatrixAction p (repMatrixComplexPadic p A3) σ m i - m i) - m i) = 0 := by
        rw [e0, vnorm_eq, norm_zero]
      exact e1.symm
  exact ((hΘ3.1 m m (tendsto_cofinite_zero_of_finite p _) hdiff)).symm

theorem exists_degree_three_equations (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hμ : isMagnusSeries p gen μ)
    (hA : isMagnusCoordAction p ρ μ 2 A) (hA3 : isMagnusCoordAction p ρ μ 3 A3)
    (hΘ : isSenDerivMatrix p H0 (repMatrixComplexPadic p A) Θ) (hΘ3 : isSenDerivMatrix p H0 (repMatrixComplexPadic p A3) Θ3)
    (y : V) (e' : Multiplicative ℤ_[p] →* V) (he' : Continuous e')
    (he1 : e' (Multiplicative.ofAdd 1) = y)
    (hρ : ∀ σ : H0, ρ σ y = e' (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))))
    (hy : μ y = μ (w21_x gen)) :
    ∃ (ω : Matrix (Fin (g * 2)) (Fin (g * 2)) ℂ_[p]) (c : Fin (g * 2) → Fin (g * 2) → Fin (g * 2) → ℂ_[p]),
      IsUnit ω.det ∧ fixedDegreeTwoThreeEquations (lengthOneBlock p Θ) ω (fun i l j => Θ (wordOfPair i l) (wordOfLetter j)) c := by
  have hm := senDerivMatrix_fixes_magnus_length_three hH0 hμ y e' he' he1 hρ (fun j => by rw [hy]; exact magnus_singleton_relator hμ j) hA3 hΘ3
  rw [hy] at hm
  have hb := blk3 hμ hA hA3 hΘ hΘ3
  have hl := isWordLeibniz_of_isSenDerivMatrix hμ hA3 hΘ3
  obtain ⟨hx1, hω⟩ := relator_magnus_degreeTwo_isUnit p V g gen μ hμ
  refine ⟨Matrix.of fun j k => padicIntToComplexPadic p (μ (w21_x gen) [j, k]),
    fun i l n => padicIntToComplexPadic p (μ (w21_x gen) [i, l, n]), hω, ?_⟩
  exact degree_three_equations_of_relator_fixed Θ Θ3 (fun w => padicIntToComplexPadic p (μ (w21_x gen) w.1)) hb hl
    (fun j => by simp [letterWordLeThree, hx1])
    (fun w => by
      have := congrFun hm w
      simpa [infiniteMatrixMulVec, tsum_fintype] using this)

end

end AbsoluteGrothendieck.MagnusFoxCusps.ReducedMagnusExpansion
