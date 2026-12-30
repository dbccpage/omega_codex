import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DiscBasis.LineBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.Substitution

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.DiscBasis
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1 AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

section
variable {CC : Type} [NontriviallyNormedField CC] (O : Subring (PS m CC))

def subringFractionField : Subfield (LeafSeriesFractionField m CC) := Subfield.closure (O.map ik : Subring (LeafSeriesFractionField m CC))

theorem toFraction_mem_levelFractions {f : PS m CC} (hf : f ∈ O) : (ik f : LeafSeriesFractionField m CC) ∈ subringFractionField O := Subfield.subset_closure ⟨f, hf, rfl⟩

theorem exists_fraction_of_mem_subringFractionField {x : LeafSeriesFractionField m CC} (hx : x ∈ subringFractionField O) : ∃ f ∈ O, ∃ g ∈ O, g ≠ 0 ∧ x * ik g = ik f := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
  rw [Subring.closure_eq] at hy hz
  obtain ⟨f, hf, rfl⟩ := hy
  obtain ⟨g, hg, rfl⟩ := hz
  by_cases h : g = 0
  · exact ⟨0, O.zero_mem, 1, O.one_mem, one_ne_zero, by simp [h]⟩
  · exact ⟨f, hf, g, hg, h, div_mul_cancel₀ _ (toFraction_ne_zero h)⟩

theorem F_den {ι : Type} [Fintype ι] (x : ι → LeafSeriesFractionField m CC) (h : ∀ i, x i ∈ subringFractionField O) :
    ∃ g : PS m CC, g ≠ 0 ∧ ∃ f : ι → PS m CC, ∀ i, f i ∈ O ∧ x i * ik g = ik (f i) := by
  classical
  choose f hf g hg g0 e using fun i => exists_fraction_of_mem_subringFractionField O (h i)
  refine ⟨∏ i, g i, Finset.prod_ne_zero_iff.2 fun i _ => g0 i, fun i => f i * ∏ j ∈ Finset.univ.erase i, g j,
    fun i => ⟨O.mul_mem (hf i) (O.prod_mem fun j _ => hg j), ?_⟩⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, map_mul, ← mul_assoc, e]

theorem fractionEuler_mem_levelFractions (w : Fin (m + 1) → ℤ) (hE : ∀ f ∈ O, WeightedEulerOperator w f ∈ O) {x : LeafSeriesFractionField m CC} (hx : x ∈ subringFractionField O) :
    EulerDerivationFractionField w x ∈ subringFractionField O := by
  obtain ⟨f, hf, g, hg, g0, e⟩ := exists_fraction_of_mem_subringFractionField O hx
  rw [fractionEuler_eq_quotient_rule w x f g g0 e]
  exact div_mem (sub_mem (mul_mem (toFraction_mem_levelFractions O (hE f hf)) (toFraction_mem_levelFractions O hg)) (mul_mem (toFraction_mem_levelFractions O hf)
    (toFraction_mem_levelFractions O (hE g hg)))) (pow_mem (toFraction_mem_levelFractions O hg) 2)
end

variable (Z : LeafData₂ p m) (n : ℕ)

def levelHolomorphicRing : Subring (PS m Z.G.CC) :=
  holomorphicSubringOfExpAdd (lev Z.j Z.β) (rd p Z.R Z.δ n ⊤) (m0_Gen_nn (m1_gen Z n ⊤)) expSeries_mul_expSeries (levelExponent_map_add Z)

theorem coeff_eq_zero_of_sum_character_mul (hC : ComparisonStatement p) (c : Fin Z.Nx → LeafSeriesFractionField m Z.G.CC) (hc : ∀ i, c i ∈ subringFractionField (levelHolomorphicRing Z n))
    (h : ∑ i, ik (br (zb ⊤ Z.β) (Z.ξ i)) * c i = 0) (i : Fin Z.Nx) : c i = 0 := by
  obtain ⟨g, g0, f, hf⟩ := F_den _ c hc
  have h1 : f = 0 := (hC m Z n ⊤ fun _ => Or.inl rfl).1 f (fun i => (hf i).1) (toFraction_injective₂ (by
    have h2 := congrArg (· * (ik g : LeafSeriesFractionField m Z.G.CC)) h
    simp only [Finset.sum_mul, mul_assoc, (hf _).2, zero_mul] at h2
    simp only [map_sum, map_mul, map_zero, h2]))
  have h3 := (hf i).2
  rw [h1, Pi.zero_apply, map_zero] at h3
  exact (mul_eq_zero.1 h3).resolve_right (toFraction_ne_zero g0)

def characterCombinationMap : (Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) →ₗ[LeafSeriesFractionField m Z.G.CC] (Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) where
  toFun := Z.sm ⊤
  map_add' x y := by funext l; simp [LeafData₂.sm, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by funext l; simp [LeafData₂.sm, Finset.mul_sum, mul_left_comm]

theorem characterCombinationMap_injOn_fractions (hC : ComparisonStatement p) {x y : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC} (hx : ∀ i, x i ∈ subringFractionField (levelHolomorphicRing Z n))
    (hy : ∀ i, y i ∈ subringFractionField (levelHolomorphicRing Z n)) (h : characterCombinationMap Z x = characterCombinationMap Z y) : x = y := by
  funext I
  obtain ⟨⟨l, i⟩, rfl⟩ := finProdFinEquiv.surjective I
  have h1 : characterCombinationMap Z (x - y) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.1 (coeff_eq_zero_of_sum_character_mul Z n hC (fun i => (x - y) (finProdFinEquiv (l, i)))
    (fun i => sub_mem (hx _) (hy _)) (congrFun h1 l) i)

theorem specialisation_top_mem_Oj {f : PS m Z.G.CC} (hf : f ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β)) : sp ⊤ f ∈ levelHolomorphicRing Z n := by
  obtain ⟨K, T, g, hT, rfl, hg⟩ := hf _ (m1_gen Z n ⊤)
  rw [← specializeRingHom_apply, map_sum]
  refine (levelHolomorphicRing Z n).sum_mem fun a ha => ?_
  obtain ⟨a', ha'⟩ := hT a ha
  have e : (br (zb ⊤ Z.β) a : PS m Z.G.CC) =
      ex fun i => lev Z.j Z.β i ((Fin.cons a' 0 : Fin (m + 1) → Fin Z.M.h → ℤ_[p]) i) := by
    refine congrArg ex (funext fun i => Fin.cases ha' (fun i => ?_) i)
    simp [zb, lev, additiveForm_apply_zero (m1_add Z)]
  rw [specializeRingHom_apply, specialize_mul, specialisation_bracket_eq_bracket_zb, e]
  exact ⟨K, HLe_ex _ (polydiscBound_specialize (m0_Gen_nn (m1_gen Z n ⊤)) ⊤ (hg a ha))⟩

theorem mulVec_mem_subringFractionField (W : Z.M1) (M : Matrix (Fin (Z.M.R * Z.Nx)) (Fin (Z.M.R * Z.Nx)) (PS m Z.G.CC))
    (hM : ∀ i j, M i j ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β)) {x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC}
    (hx : ∀ i, x i ∈ subringFractionField (levelHolomorphicRing Z n)) (i : Fin (Z.M.R * Z.Nx)) : (W.mK ⊤ M).mulVec x i ∈ subringFractionField (levelHolomorphicRing Z n) := by
  let D := genericCharacterSumSubring Z.β (PowerDivisibleExponents Z.j Z.β) (m1_add Z) (zero_mem_powerDivisibleExponents (m1_add Z) _) (add_mem_powerDivisibleExponents (m1_add Z) _)
  have hq : Z.q ∈ D := D.mul_mem (X_mem_genericCharacterSums (m1_add Z) (zero_mem_powerDivisibleExponents (m1_add Z) _) 0)
    (D.sub_mem (character_mem_genericCharacterSums (prime_pow_smul_mem_powerDivisibleExponents Z _)) D.one_mem)
  show ∑ j, ik (sp ⊤ (M i j)) / ik (sp ⊤ Z.q) ^ W.N * x j ∈ _
  exact sum_mem fun j _ => mul_mem (div_mem (toFraction_mem_levelFractions _ (specialisation_top_mem_Oj Z n (hM i j)))
    (pow_mem (toFraction_mem_levelFractions _ (specialisation_top_mem_Oj Z n hq)) _)) (hx j)

theorem connection_mem_subringFractionField (W : Z.M1) {x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC} (hx : ∀ i, x i ∈ subringFractionField (levelHolomorphicRing Z n))
    (i : Fin (Z.M.R * Z.Nx)) : W.na Z.B.wt ⊤ x i ∈ subringFractionField (levelHolomorphicRing Z n) := by
  have hr := m0_Gen_nn (m1_gen Z n ⊤)
  refine add_mem (mul_mem (inv_mem (toFraction_mem_levelFractions _ ⟨_, HLe_X (additiveForm_apply_zero (levelExponent_map_add Z)) hr 0⟩))
    (fractionEuler_mem_levelFractions _ _ (fun f hf => ?_) (hx i))) (mulVec_mem_subringFractionField Z n W W.A W.A_mem hx i)
  exact seriesEuler_mem_Hl Z.tan.1 (fun i => ((lev_lin Z).2 i).2) hr _ hf

theorem character_mul_holomorphic_specialize (i : Fin Z.Nx) {f : PS m Z.G.CC} (hf : f ∈ HolomorphicFunctions Z.β (rd p Z.R Z.δ n ⊤)) (hs : sp ⊤ f = f) :
    br (zb ⊤ Z.β) (Z.ξ i) * f ∈ HolomorphicFunctions Z.β (rd p Z.R Z.δ n ⊤) ∧
      sp ⊤ (br (zb ⊤ Z.β) (Z.ξ i) * f) = br (zb ⊤ Z.β) (Z.ξ i) * f := by
  refine ⟨(holomorphicSubringOfExpAdd Z.β _ (m0_Gen_nn (m1_gen Z n ⊤)) expSeries_mul_expSeries (m1_add Z)).mul_mem ?_ hf, ?_⟩
  · have e : (br (zb ⊤ Z.β) (Z.ξ i) : PS m Z.G.CC) =
        ex fun k => Z.β k ((Fin.cons (Z.ξ i) 0 : Fin (m + 1) → Fin Z.M.h → ℤ_[p]) k) := by
      refine congrArg ex (funext fun k => Fin.cases rfl (fun k => ?_) k)
      simp [zb, additiveForm_apply_zero (m1_add Z)]
    rw [e]
    exact ⟨1, HLe_ex_one _⟩
  · rw [specialize_mul, hs, ← specialisation_bracket_eq_bracket_zb, specialize_specialize]

theorem levelCoordinateNorm_pos {g : PS m Z.G.CC} (hg : g ∈ HolomorphicFunctions (lev Z.j Z.β) (rd p Z.R Z.δ n ⊤)) (g0 : g ≠ 0) :
    0 < Z.Q1.nu (rd p Z.R Z.δ n ⊤) g := by
  obtain ⟨K, hK⟩ := hg
  have hG := m1_gen_lev Z n ⊤
  have h1 := m1_Le_gauss (Z.Q1.up _ hG g _ (le_max_right K 0) (HLe_mono hK (le_max_left _ _)))
  by_contra h
  refine g0 (coordSubst_injective Z.Q1.l_zero Z.Q1.l_one ?_)
  rw [eq_zero_of_Le (fun i => (Z.Q1.ρ_pos i _ (hG i)).1) (not_lt.1 h) h1, ← coordSubstHom_apply Z.Q1.l_zero, map_zero]

theorem nabla_br_smul (W : Z.M0) (a : Fin Z.M.h → ℤ_[p]) (ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) :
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
