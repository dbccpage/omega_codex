import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DiscBasis.LevelFractions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.DiscBasis.LineBasis

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.DiscBasis
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1 AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
variable (Z : LeafData₂AtEveryPrime p m) (n : ℕ)

def levelHolomorphicRingAtEveryPrime : Subring (PS m Z.G.CC) :=
  holomorphicSubringOfExpAdd (lev Z.j Z.β) (rd p Z.R Z.δ n ⊤) (m0_Gen_nn (m1_gen_atEveryPrime Z n ⊤)) expSeries_mul_expSeries (levelExponent_map_add_atEveryPrime Z)

theorem coeff_eq_zero_of_sum_character_mul_atEveryPrime (hC : ComparisonStatementAtEveryPrime p) (c : Fin Z.Nx → LeafSeriesFractionField m Z.G.CC) (hc : ∀ i, c i ∈ subringFractionField (levelHolomorphicRingAtEveryPrime Z n))
    (h : ∑ i, ik (br (zb ⊤ Z.β) (Z.ξ i)) * c i = 0) (i : Fin Z.Nx) : c i = 0 := by
  obtain ⟨g, g0, f, hf⟩ := F_den _ c hc
  have h1 : f = 0 := (hC m Z n ⊤ fun _ => Or.inl rfl).1 f (fun i => (hf i).1) (toFraction_injective₂ (by
    have h2 := congrArg (· * (ik g : LeafSeriesFractionField m Z.G.CC)) h
    simp only [Finset.sum_mul, mul_assoc, (hf _).2, zero_mul] at h2
    simp only [map_sum, map_mul, map_zero, h2]))
  have h3 := (hf i).2
  rw [h1, Pi.zero_apply, map_zero] at h3
  exact (mul_eq_zero.1 h3).resolve_right (toFraction_ne_zero g0)

def characterCombinationMapAtEveryPrime : (Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) →ₗ[LeafSeriesFractionField m Z.G.CC] (Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) where
  toFun := Z.sm ⊤
  map_add' x y := by funext l; simp [LeafData₂AtEveryPrime.sm, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by funext l; simp [LeafData₂AtEveryPrime.sm, Finset.mul_sum, mul_left_comm]

theorem characterCombinationMap_injOn_fractions_atEveryPrime (hC : ComparisonStatementAtEveryPrime p) {x y : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC} (hx : ∀ i, x i ∈ subringFractionField (levelHolomorphicRingAtEveryPrime Z n))
    (hy : ∀ i, y i ∈ subringFractionField (levelHolomorphicRingAtEveryPrime Z n)) (h : characterCombinationMapAtEveryPrime Z x = characterCombinationMapAtEveryPrime Z y) : x = y := by
  funext I
  obtain ⟨⟨l, i⟩, rfl⟩ := finProdFinEquiv.surjective I
  have h1 : characterCombinationMapAtEveryPrime Z (x - y) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.1 (coeff_eq_zero_of_sum_character_mul_atEveryPrime Z n hC (fun i => (x - y) (finProdFinEquiv (l, i)))
    (fun i => sub_mem (hx _) (hy _)) (congrFun h1 l) i)

theorem specialisation_top_mem_Oj_atEveryPrime {f : PS m Z.G.CC} (hf : f ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β)) : sp ⊤ f ∈ levelHolomorphicRingAtEveryPrime Z n := by
  obtain ⟨K, T, g, hT, rfl, hg⟩ := hf _ (m1_gen_atEveryPrime Z n ⊤)
  rw [← specializeRingHom_apply, map_sum]
  refine (levelHolomorphicRingAtEveryPrime Z n).sum_mem fun a ha => ?_
  obtain ⟨a', ha'⟩ := hT a ha
  have e : (br (zb ⊤ Z.β) a : PS m Z.G.CC) =
      ex fun i => lev Z.j Z.β i ((Fin.cons a' 0 : Fin (m + 1) → Fin Z.M.h → ℤ_[p]) i) := by
    refine congrArg ex (funext fun i => Fin.cases ha' (fun i => ?_) i)
    simp [zb, lev, additiveForm_apply_zero (m1_add_atEveryPrime Z)]
  rw [specializeRingHom_apply, specialize_mul, specialisation_bracket_eq_bracket_zb, e]
  exact ⟨K, HLe_ex _ (polydiscBound_specialize (m0_Gen_nn (m1_gen_atEveryPrime Z n ⊤)) ⊤ (hg a ha))⟩

theorem mulVec_mem_subringFractionField_atEveryPrime (W : Z.M1) (M : Matrix (Fin (Z.M.R * Z.Nx)) (Fin (Z.M.R * Z.Nx)) (PS m Z.G.CC))
    (hM : ∀ i j, M i j ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β)) {x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC}
    (hx : ∀ i, x i ∈ subringFractionField (levelHolomorphicRingAtEveryPrime Z n)) (i : Fin (Z.M.R * Z.Nx)) : (W.mK ⊤ M).mulVec x i ∈ subringFractionField (levelHolomorphicRingAtEveryPrime Z n) := by
  let D := genericCharacterSumSubring Z.β (PowerDivisibleExponents Z.j Z.β) (m1_add_atEveryPrime Z) (zero_mem_powerDivisibleExponents (m1_add_atEveryPrime Z) _) (add_mem_powerDivisibleExponents (m1_add_atEveryPrime Z) _)
  have hq : Z.q ∈ D := D.mul_mem (X_mem_genericCharacterSums (m1_add_atEveryPrime Z) (zero_mem_powerDivisibleExponents (m1_add_atEveryPrime Z) _) 0)
    (D.sub_mem (character_mem_genericCharacterSums (prime_pow_smul_mem_powerDivisibleExponents_atEveryPrime Z _)) D.one_mem)
  show ∑ j, ik (sp ⊤ (M i j)) / ik (sp ⊤ Z.q) ^ W.N * x j ∈ _
  exact sum_mem fun j _ => mul_mem (div_mem (toFraction_mem_levelFractions _ (specialisation_top_mem_Oj_atEveryPrime Z n (hM i j)))
    (pow_mem (toFraction_mem_levelFractions _ (specialisation_top_mem_Oj_atEveryPrime Z n hq)) _)) (hx j)

theorem connection_mem_subringFractionField_atEveryPrime (W : Z.M1) {x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC} (hx : ∀ i, x i ∈ subringFractionField (levelHolomorphicRingAtEveryPrime Z n))
    (i : Fin (Z.M.R * Z.Nx)) : W.na Z.B.wt ⊤ x i ∈ subringFractionField (levelHolomorphicRingAtEveryPrime Z n) := by
  have hr := m0_Gen_nn (m1_gen_atEveryPrime Z n ⊤)
  refine add_mem (mul_mem (inv_mem (toFraction_mem_levelFractions _ ⟨_, HLe_X (additiveForm_apply_zero (levelExponent_map_add_atEveryPrime Z)) hr 0⟩))
    (fractionEuler_mem_levelFractions _ _ (fun f hf => ?_) (hx i))) (mulVec_mem_subringFractionField_atEveryPrime Z n W W.A W.A_mem hx i)
  exact seriesEuler_mem_Hl Z.tan.1 (fun i => ((lev_lin_atEveryPrime Z).2 i).2) hr _ hf

theorem character_mul_holomorphic_specialize_atEveryPrime (i : Fin Z.Nx) {f : PS m Z.G.CC} (hf : f ∈ HolomorphicFunctions Z.β (rd p Z.R Z.δ n ⊤)) (hs : sp ⊤ f = f) :
    br (zb ⊤ Z.β) (Z.ξ i) * f ∈ HolomorphicFunctions Z.β (rd p Z.R Z.δ n ⊤) ∧
      sp ⊤ (br (zb ⊤ Z.β) (Z.ξ i) * f) = br (zb ⊤ Z.β) (Z.ξ i) * f := by
  refine ⟨(holomorphicSubringOfExpAdd Z.β _ (m0_Gen_nn (m1_gen_atEveryPrime Z n ⊤)) expSeries_mul_expSeries (m1_add_atEveryPrime Z)).mul_mem ?_ hf, ?_⟩
  · have e : (br (zb ⊤ Z.β) (Z.ξ i) : PS m Z.G.CC) =
        ex fun k => Z.β k ((Fin.cons (Z.ξ i) 0 : Fin (m + 1) → Fin Z.M.h → ℤ_[p]) k) := by
      refine congrArg ex (funext fun k => Fin.cases rfl (fun k => ?_) k)
      simp [zb, additiveForm_apply_zero (m1_add_atEveryPrime Z)]
    rw [e]
    exact ⟨1, HLe_ex_one _⟩
  · rw [specialize_mul, hs, ← specialisation_bracket_eq_bracket_zb, specialize_specialize]

theorem levelCoordinateNorm_pos_atEveryPrime {g : PS m Z.G.CC} (hg : g ∈ HolomorphicFunctions (lev Z.j Z.β) (rd p Z.R Z.δ n ⊤)) (g0 : g ≠ 0) :
    0 < Z.Q1.nu (rd p Z.R Z.δ n ⊤) g := by
  obtain ⟨K, hK⟩ := hg
  have hG := m1_gen_lev_atEveryPrime Z n ⊤
  have h1 := m1_Le_gauss (Z.Q1.up _ hG g _ (le_max_right K 0) (HLe_mono hK (le_max_left _ _)))
  by_contra h
  refine g0 (coordSubst_injective Z.Q1.l_zero Z.Q1.l_one ?_)
  rw [eq_zero_of_Le (fun i => (Z.Q1.ρ_pos i _ (hG i)).1) (not_lt.1 h) h1, ← coordSubstHom_apply Z.Q1.l_zero, map_zero]

theorem nabla_br_smul_atEveryPrime (W : Z.M0) (a : Fin Z.M.h → ℤ_[p]) (ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) :
    W.na Z.B.wt ⊤ ((ik (br (zb ⊤ Z.β) a) : LeafSeriesFractionField m Z.G.CC) • ψ) = (ik (br (zb ⊤ Z.β) a) : LeafSeriesFractionField m Z.G.CC) •
      ((ik (C (Z.β 0 a)) : LeafSeriesFractionField m Z.G.CC) • ψ + W.na Z.B.wt ⊤ ψ) := by
  have e : WeightedEulerOperator Z.B.wt (br (zb ⊤ Z.β) a) = C (Z.β 0 a) * X 0 * br (zb ⊤ Z.β) a := by
    rw [br, euler_exponential, Fin.sum_univ_succ]
    simp [zb, LatticeWithFormBasis.wt]
  funext l
  have hs : sK m Z.G.CC ≠ 0 := sK_ne
  simp only [LeafModuleData.na, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fractionEuler_mul, fractionEuler_toFraction, e,
    map_mul, ← fractionCoord_eq_X_zero]
  field_simp
  ring

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.DiscBasis
