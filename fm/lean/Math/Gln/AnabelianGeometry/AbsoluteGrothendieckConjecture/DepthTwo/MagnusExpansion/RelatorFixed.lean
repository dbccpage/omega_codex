import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LengthThreeStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.FoxMagnusCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem padicIntToComplexPadic_eq_algebraMap (z : ℤ_[p]) : padicIntToComplexPadic p z = algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p]) := by
  have hι : Continuous (algebraMap ℚ_[p] ℂ_[p]) :=
    AddMonoidHomClass.continuous_of_bound (algebraMap ℚ_[p] ℂ_[p]) 1 fun x => by
      rw [one_mul, padicComplex_norm_algebraMap]
  have h := PadicInt.denseRange_natCast.equalizer (rankOneBaseCp p).ι_cont
    (hι.comp continuous_subtype_val) (funext fun n => by
      show (rankOneBaseCp p).ι (n : ℤ_[p]) = algebraMap ℚ_[p] ℂ_[p] ((n : ℤ_[p]) : ℚ_[p])
      simp)
  exact congrFun h z

theorem wordSeriesMul_triple_of_nil_eq_one {h : ℕ} (X Y : List (Fin h) → ℤ_[p]) (hx : X [] = 1) (hy : Y [] = 1)
    (a b c : Fin h) :
    wordSeriesMul X Y [a, b, c] = X [a, b, c] + X [a, b] * Y [c] + X [a] * Y [b, c] + Y [a, b, c] := by
  simp [wordSeriesMul, Finset.sum_range_succ, hx, hy]
  ring

section

variable {V : Type} [Group V] [TopologicalSpace V] {g : ℕ} {gen : Fin g × Fin 2 → V}
  {μ : V → List (Fin (g * 2)) → ℤ_[p]}

theorem magnus_one_lengthThree_eq_zero (hμ : isMagnusSeries p gen μ) :
    (∀ a, μ 1 [a] = 0) ∧ (∀ a b, μ 1 [a, b] = 0) ∧ ∀ a b c, μ 1 [a, b, c] = 0 := by
  have h0 := hμ.2.1
  have e : μ 1 = wordSeriesMul (μ 1) (μ 1) := by rw [← hμ.2.2.1, mul_one]
  have h1 : ∀ a, μ 1 [a] = 0 := by
    intro a
    have := congrFun e [a]
    rw [wordSeriesMul_singleton_of_nil_eq_one _ _ (h0 1) (h0 1)] at this
    linear_combination -this
  have h2 : ∀ a b, μ 1 [a, b] = 0 := by
    intro a b
    have := congrFun e [a, b]
    rw [wordSeriesMul_pair_of_nil_eq_one _ _ (h0 1) (h0 1), h1 a] at this
    linear_combination -this
  refine ⟨h1, h2, fun a b c => ?_⟩
  have := congrFun e [a, b, c]
  rw [wordSeriesMul_triple_of_nil_eq_one _ _ (h0 1) (h0 1), h1 a, h2 a b] at this
  linear_combination -this

theorem magnus_singleton_relator (hμ : isMagnusSeries p gen μ) (j : Fin (g * 2)) : μ (w21_x gen) [j] = 0 := by
  let φ : V →* Multiplicative ℤ_[p] :=
    { toFun := fun v => Multiplicative.ofAdd (μ v [j])
      map_one' := by
        show Multiplicative.ofAdd (μ 1 [j]) = 1
        rw [(magnus_one_lengthThree_eq_zero hμ).1 j]
        rfl
      map_mul' := fun u v => by
        show Multiplicative.ofAdd (μ (u * v) [j]) = Multiplicative.ofAdd (μ u [j]) * Multiplicative.ofAdd (μ v [j])
        rw [hμ.2.2.1, wordSeriesMul_singleton_of_nil_eq_one _ _ (hμ.2.1 u) (hμ.2.1 v)]
        rfl }
  have hφ : φ (w21_x gen) = 1 := by
    rw [w21_x, map_list_prod]
    refine List.prod_eq_one fun c hc => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
    show φ (gen (i, 0) * gen (i, 1) * (gen (i, 0))⁻¹ * (gen (i, 1))⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (φ (gen (i, 0))) (φ (gen (i, 1))), mul_inv_cancel_right, mul_inv_cancel]
  have : Multiplicative.ofAdd (μ (w21_x gen) [j]) = Multiplicative.ofAdd 0 := hφ
  exact Multiplicative.ofAdd.injective this

theorem magnus_relator_pow (hμ : isMagnusSeries p gen μ) (n : ℕ) :
    (∀ a, μ (w21_x gen ^ n) [a] = 0) ∧
      (∀ a b, μ (w21_x gen ^ n) [a, b] = n * μ (w21_x gen) [a, b]) ∧
        ∀ a b c, μ (w21_x gen ^ n) [a, b, c] = n * μ (w21_x gen) [a, b, c] := by
  have h0 := hμ.2.1
  have hx1 := magnus_singleton_relator hμ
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

theorem magnus_relator_pow_word (hμ : isMagnusSeries p gen μ) (n : ℕ) (w : nonemptyWordLe (g * 2) 3) :
    μ (w21_x gen ^ n) w.1 = n * μ (w21_x gen) w.1 := by
  obtain ⟨h1, h2, h3⟩ := magnus_relator_pow hμ n
  obtain ⟨w, hw1, hw2⟩ := w
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · simp at hw1
  · show μ _ [a] = _ * μ _ [a]
    rw [h1, magnus_singleton_relator hμ, mul_zero]
  · exact h2 a b
  · exact h3 a b c
  · simp only [List.length_cons] at hw2
    omega

end

theorem deriv_lengthThree_fixes_relator : derivLengthThreeFixesRelator p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e μ A Θ hG A3 hA3 Θ3 hΘ3
  obtain ⟨-, hHyp, hμ, -, -⟩ := hG
  obtain ⟨hH0o, -, -, -, -, he, he1, hρx, -, -⟩ := hHyp
  set m : nonemptyWordLe (g * 2) 3 → ℂ_[p] := fun w => padicIntToComplexPadic p (μ (w21_x gen) w.1) with hm
  have hexp : ∀ (c : ℤ_[p]) (w : nonemptyWordLe (g * 2) 3),
      μ (e (Multiplicative.ofAdd c)) w.1 = c * μ (w21_x gen) w.1 := by
    intro c w
    have hF : Continuous fun c : ℤ_[p] => μ (e (Multiplicative.ofAdd c)) w.1 :=
      (hμ.1 w.1).comp (he.comp continuous_ofAdd)
    have hG : Continuous fun c : ℤ_[p] => c * μ (w21_x gen) w.1 := continuous_id.mul continuous_const
    have h := PadicInt.denseRange_natCast.equalizer hF hG (funext fun n => by
      simp only [Function.comp_apply]
      have hpow : Multiplicative.ofAdd (n : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
        rw [← ofAdd_nsmul, nsmul_one]
      rw [hpow, map_pow, he1, magnus_relator_pow_word hμ n w])
    exact congrFun h c
  have hrho : ∀ σ ∈ H0, semilinearMatrixAction p (repMatrixComplexPadic p A3) σ m = padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ) • m := by
    intro σ hσ
    have hfix : ∀ z : ℤ_[p], σ • padicIntToComplexPadic p z = padicIntToComplexPadic p z := fun z =>
      AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ z
    funext i
    have h := hA3.1 ⟨σ, hσ⟩ (w21_x gen) i
    rw [hρx ⟨σ, hσ⟩, hexp] at h
    dsimp only at h
    simp only [semilinearMatrixAction, tsum_fintype, repMatrixComplexPadic, hm, Pi.smul_apply, smul_eq_mul, hfix]
    simp only [← map_mul]
    rw [← map_sum, h]
  have hdiff : hasSenDerivAt p H0 (repMatrixComplexPadic p A3) m m := by
    refine ⟨tendsto_cofinite_zero_of_finite p _, H0, hH0o, le_rfl, fun σ hσ h1 => ?_, ?_⟩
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

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
