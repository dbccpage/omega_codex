import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.CommutatorFunctionals.LipschitzFunctions

namespace AbsoluteGrothendieck.DepthThreeToAllJets.CommutatorFunctionals
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F}
set_option linter.unusedSectionVars false

variable (ρ) in
def FunctionalHasOrder (L : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (a b : ℕ) : Prop := ∀ n : ℕ, ∃ C : ℝ, ∀ k : ℕ,
  ∀ ψ ∈ piecewisePolynomials ρ V k (TotalAndWeightOneDegreeBelow n b), ∀ B : ℝ, 0 ≤ B → (∀ w : V, ‖ψ w‖ ≤ B) → ‖L ψ‖ ≤ C * (p : ℝ) ^ (a * k) * B
variable (ρ) in
def FunctionalVanishesToOrder (L : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (n b : ℕ) : Prop := ∀ k : ℕ, ∀ ψ ∈ piecewisePolynomials ρ V k (TotalAndWeightOneDegreeBelow n b), L ψ = 0

variable {L : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {a b : ℕ}

theorem functional_mul_comp_eq_of_equivariant (hv : FunctionalVanishesToOrder ρ L a b) {k : ℕ} {c h : V → ℂ_[p]} (hc : IsLevelInvariant k c) (hh : h ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (a + 1) b))
    (u : V → V) (hu : ∀ m : V, (m : F) ∈ st_M p V k → ∀ w, u (m * w) = m * u w) :
    L (c * fun w => h (u w)) = L (c * h) := by
  rw [← sub_eq_zero, ← map_sub]
  exact hv k _ (mul_comp_sub_mul_mem_piecewisePolynomials hc hh u hu)

theorem exists_norm_functional_mul_le_on_level (hC : Ctx p ρ) (hV : IsOpen (V : Set F)) (hb : FunctionalHasOrder ρ L a b) {e : ℕ × ℕ} {m : V → ℂ_[p]}
    (hm : m ∈ Mon p ρ V e) (he : e.2 < b) (i : ℕ) (hi : e.1 + e.2 = a + i) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (c : V → ℂ_[p]) (B : ℝ),
      IsLevelInvariant k c → 0 ≤ B → (∀ w, ‖c w‖ ≤ B) → ‖L (c * fun w => m (levelPart₂ p V k w))‖ ≤ C * B * invPrimePow p k ^ i := by
  obtain ⟨C, h1⟩ := hb (a + i + 1)
  obtain ⟨C2, g0, g1⟩ := exists_norm_monomial_le_on_level hC hV hm
  refine ⟨|C| * C2, by positivity, fun k c B hc hB hcB => ?_⟩
  have t0 := invPrimePow_nonneg (p := p) k
  have := h1 k _ (mul_comp_mem_piecewisePolynomials (isLowerSet_bidegree_bound _ b) hc (monomial_mem_bidegreeSpan p ρ V (D := TotalAndWeightOneDegreeBelow (a + i + 1) b) ⟨by omega, he⟩ hm) _ levelPart_mul_left)
    (B * (C2 * invPrimePow p k ^ (a + i))) (by positivity) fun w => by
      rw [Pi.mul_apply, norm_mul, ← hi]
      exact mul_le_mul (hcB w) (g1 k _ (levelPart_mem k w)) (norm_nonneg _) hB
  refine this.trans ?_
  have e1 : C * (p : ℝ) ^ (a * k) * (B * (C2 * invPrimePow p k ^ (a + i))) =
      C * (C2 * B * invPrimePow p k ^ i) * ((p : ℝ) ^ (a * k) * invPrimePow p k ^ a) := by ring
  rw [e1, pow_mul_invPrimePow_pow, mul_one]
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans_eq (by ring)

theorem tendsto_functional_levelPart_zero (hC : Ctx p ρ) (hV : IsOpen (V : Set F)) (hb : FunctionalHasOrder ρ L a b) {e : ℕ × ℕ} {m : V → ℂ_[p]}
    (hm : m ∈ Mon p ρ V e) (he : e.2 < b) (hi : a < e.1 + e.2) {P : V → ℂ_[p]} (hP : P ∈ boundedLipschitzAlgebra p V) :
    Tendsto (fun k => L ((fun w => P (levelCosetRep p V k w)) * fun w => m (levelPart₂ p V k w))) atTop (𝓝 0) := by
  obtain ⟨i, hi⟩ : ∃ i, e.1 + e.2 = a + (i + 1) := ⟨e.1 + e.2 - a - 1, by omega⟩
  obtain ⟨C, -, h1⟩ := exists_norm_functional_mul_le_on_level hC hV hb hm he _ hi
  obtain ⟨B, g0, g1, -⟩ := hP
  refine squeeze_zero_norm (fun k => h1 k _ B (isLevelInvariant_comp_levelCosetRep k P) g0 fun w => g1 _) ?_
  simpa using ((tendsto_invPrimePow_zero (p := p)).pow (i + 1)).const_mul (C * B)

theorem exists_norm_functional_mul_le (hC : Ctx p ρ) (hV : IsOpen (V : Set F)) (hb : FunctionalHasOrder ρ L a b) (hv : FunctionalVanishesToOrder ρ L a b) {h : V → ℂ_[p]}
    (hh : h ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (a + 1) b)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (c : V → ℂ_[p]) (B : ℝ),
      IsLevelInvariant k c → 0 ≤ B → (∀ w, ‖c w‖ ≤ B) → ‖L (c * h)‖ ≤ C * B := by
  induction hh using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨e, he, hm⟩ := hm
    by_cases h1 : e.1 + e.2 = a
    · obtain ⟨C, h0, h2⟩ := exists_norm_functional_mul_le_on_level hC hV hb hm he.2 0 h1
      refine ⟨C, h0, fun k c B hc hB hcB => ?_⟩
      rw [← functional_mul_comp_eq_of_equivariant hv hc (monomial_mem_bidegreeSpan p ρ V he hm) _ levelPart_mul_left]
      simpa using h2 k c B hc hB hcB
    · refine ⟨0, le_rfl, fun k c B hc _ _ => ?_⟩
      have := he.1
      rw [hv k (c * m) (mul_comp_mem_piecewisePolynomials (isLowerSet_bidegree_bound _ b) hc (monomial_mem_bidegreeSpan p ρ V (D := TotalAndWeightOneDegreeBelow a b) ⟨by omega, he.2⟩ hm) id fun _ _ _ => rfl)]
      simp
  | zero => exact ⟨0, le_rfl, fun _ _ _ _ _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨C, h0, h1⟩ := hx
    obtain ⟨C2, g0, g1⟩ := hy
    refine ⟨C + C2, add_nonneg h0 g0, fun k c B hc hB hcB => ?_⟩
    rw [mul_add, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h1 k c B hc hB hcB) (g1 k c B hc hB hcB))
  | smul s x _ hx =>
    obtain ⟨C, h0, h1⟩ := hx
    refine ⟨‖s‖ * C, by positivity, fun k c B hc hB hcB => ?_⟩
    rw [mul_smul_comm, map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 k c B hc hB hcB) (norm_nonneg _)

theorem exists_linearMap_tendsto {E : Type} [AddCommGroup E] [Module ℂ_[p] E] (S : Submodule ℂ_[p] E) (l : ℕ → E →ₗ[ℂ_[p]] ℂ_[p])
    (h : ∀ x ∈ S, ∃ z, Tendsto (fun k => l k x) atTop (𝓝 z)) :
    ∃ ν : E →ₗ[ℂ_[p]] ℂ_[p], ∀ x ∈ S, Tendsto (fun k => l k x) atTop (𝓝 (ν x)) := by
  choose z hz using h
  let f : S →ₗ[ℂ_[p]] ℂ_[p] :=
    { toFun := fun x => z x x.2
      map_add' := fun x y => tendsto_nhds_unique (hz _ _) (by simpa using (hz x x.2).add (hz y y.2))
      map_smul' := fun c x => tendsto_nhds_unique (hz _ _) (by simpa using (hz x x.2).const_mul c) }
  obtain ⟨ν, hν⟩ := LinearMap.exists_extend f
  exact ⟨ν, fun x hx => (LinearMap.congr_fun hν ⟨x, hx⟩).symm ▸ hz x hx⟩

theorem exists_limit_measure_translation (hC : Ctx p ρ) (hV : IsOpen (V : Set F)) (hb : FunctionalHasOrder ρ L a b) (hv : FunctionalVanishesToOrder ρ L a b) {h : V → ℂ_[p]}
    (hh : h ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (a + 1) b)) : ∃ ν : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ P ∈ boundedLipschitzAlgebra p V,
      Tendsto (fun k => L ((fun w => P (levelCosetRep p V k w)) * h)) atTop (𝓝 (ν P)) ∧
      ∀ g : V, Tendsto (fun k => L (rightTranslationEnd g ((fun w => P (levelCosetRep p V k w)) * h))) atTop (𝓝 (ν (rightTranslationEnd g P))) := by
  obtain ⟨C, h0, h1⟩ := exists_norm_functional_mul_le hC hV hb hv hh
  have hA : ∀ (P : V → ℂ_[p]) (B : ℝ), (∀ (k : ℕ) (m : V), (m : F) ∈ st_M p V k → ∀ w, ‖P (m * w) - P w‖ ≤ B * invPrimePow p k) →
      ∀ k w g, ‖P (w * g) - P (levelCosetRep p V k w * g)‖ ≤ B * invPrimePow p k := fun P B hP k w g => by
    have := hP k _ (levelPart_mem k w) (levelCosetRep p V k w * g)
    rwa [← mul_assoc, levelPart_mul_levelCosetRep] at this
  obtain ⟨ν, hν⟩ := exists_linearMap_tendsto (boundedLipschitzAlgebra p V).toSubmodule
    (fun k => L ∘ₗ LinearMap.mulRight ℂ_[p] h ∘ₗ LinearMap.funLeft ℂ_[p] ℂ_[p] (levelCosetRep p V k)) (by
      rintro P ⟨B, g0, -, g2⟩
      refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (fun N => C * (2 * (B * invPrimePow p N)))
        (fun n m N hn hm => ?_) (by simpa using (((tendsto_invPrimePow_zero (p := p)).const_mul B).const_mul 2).const_mul C))
      rw [dist_eq_norm]
      show ‖L ((fun w => P (levelCosetRep p V n w)) * h) - L ((fun w => P (levelCosetRep p V m w)) * h)‖ ≤ _
      rw [← map_sub, ← sub_mul]
      refine h1 (max n m) _ _ (fun z hz w => ?_) (mul_nonneg zero_le_two (mul_nonneg g0 (invPrimePow_nonneg N))) fun w => ?_
      · simp only [Pi.sub_apply, levelCosetRep_mul_left (level_subgroup_antitone (le_max_left n m) hz), levelCosetRep_mul_left (level_subgroup_antitone (le_max_right n m) hz)]
      · have a1 := hA P B g2 n w 1
        have a2 := hA P B g2 m w 1
        simp only [mul_one] at a1 a2
        have a3 := mul_le_mul_of_nonneg_left (invPrimePow_antitone (p := p) hn) g0
        have a4 := mul_le_mul_of_nonneg_left (invPrimePow_antitone (p := p) hm) g0
        have a5 := norm_sub_le (P w - P (levelCosetRep p V m w)) (P w - P (levelCosetRep p V n w))
        rw [sub_sub_sub_cancel_left] at a5
        rw [Pi.sub_apply]
        linarith)
  refine ⟨ν, fun P hP => ⟨hν P hP, fun g => ?_⟩⟩
  have a0 := hν _ (rightTranslationEnd_mem_boundedLipschitzAlgebra hP g)
  obtain ⟨B, g0, -, g2⟩ := hP
  have a1 : ∀ k, IsLevelInvariant k fun w => P (levelCosetRep p V k (w * g)) := fun k m hm w => by simp only [mul_assoc, levelCosetRep_mul_left hm]
  have a2 : Tendsto (fun k => L (((fun w => P (levelCosetRep p V k (w * g))) - fun w => P (levelCosetRep p V k w * g)) * h)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => h1 k _ (2 * (B * invPrimePow p k)) (fun z hz w => ?_)
      (mul_nonneg zero_le_two (mul_nonneg g0 (invPrimePow_nonneg k))) fun w => ?_)
      (by simpa using (((tendsto_invPrimePow_zero (p := p)).const_mul B).const_mul 2).const_mul C)
    · simp only [Pi.sub_apply, mul_assoc, levelCosetRep_mul_left hz]
    · have b1 := hA P B g2 k w g
      have b2 := hA P B g2 k (w * g) 1
      simp only [mul_one] at b2
      have b3 := norm_sub_le (P (w * g) - P (levelCosetRep p V k w * g)) (P (w * g) - P (levelCosetRep p V k (w * g)))
      rw [sub_sub_sub_cancel_left] at b3
      rw [Pi.sub_apply]
      linarith
  have a3 := a2.add a0
  rw [zero_add] at a3
  refine a3.congr fun k => ?_
  rw [sub_mul, map_sub, ← functional_mul_comp_eq_of_equivariant hv (a1 k) hh (fun w => w * g) fun _ _ _ => mul_assoc _ _ _]
  exact sub_add_cancel _ _

theorem taylor_functional_prod_eq_sum_limits {J : Type} [Fintype J] [DecidableEq J] (y : J → V → ℂ_[p]) (hy : ∀ i, y i ∈ HomsKillingCusps p V) (τ : Finset J → ℂ_[p])
    (h : ∀ S : Finset J, Tendsto (fun k => L ((fun w => (∏ i ∈ Sᶜ, y i) (levelCosetRep p V k w)) *
      fun w => (∏ i ∈ S, y i) (levelPart₂ p V k w))) atTop (𝓝 (τ S))) : L (∏ i, y i) = ∑ S, τ S := by
  refine tendsto_nhds_unique tendsto_const_nhds ((tendsto_finsetSum _ fun S _ => h S).congr fun k => ?_)
  rw [← map_sum]
  congr 1
  funext w
  simp only [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]
  rw [Finset.prod_congr rfl fun i _ => show y i w = y i (levelPart₂ p V k w) + y i (levelCosetRep p V k w) by
    rw [← (hy i).1.2, levelPart_mul_levelCosetRep], Fintype.prod_add]
  exact Finset.sum_congr rfl fun S _ => mul_comm _ _
end
end AbsoluteGrothendieck.DepthThreeToAllJets.CommutatorFunctionals
