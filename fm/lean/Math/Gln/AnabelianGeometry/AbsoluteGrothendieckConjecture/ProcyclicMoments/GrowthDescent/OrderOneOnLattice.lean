import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.OrderOneBoundStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PadicFourierExpansion.FourierExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.OrbitSums.LatticeOrbitBound

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.D AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {ι : Type} [Fintype ι]

theorem norm_form_sub_le_of_mem_cell (s : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k : ℕ) (y y' : Lat p ι)
    (h : y' ∈ cell p k y) : ‖s y' - s y‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  classical
  have hr : (0 : ℝ) ≤ (p : ℝ) ^ (-(k : ℤ)) := by positivity
  rw [← map_sub, LinearMap.pi_apply_eq_sum_univ s (y' - y)]
  refine padicInt_norm_sum_le p _ _ hr fun i _ => ?_
  rw [smul_eq_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans (h i)

theorem norm_natCast_mul_div_pow_le_one (b : ℤ_[p]) (k : ℕ) (hb : ‖b‖ ≤ (p : ℝ) ^ (-(k : ℤ))) (d : ℕ) :
    ‖(d : ℚ_[p]) * ((b : ℚ_[p]) / (p : ℚ_[p]) ^ k)‖ ≤ 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hd : ‖(d : ℚ_[p])‖ ≤ 1 := by
    have : ((d : ℤ_[p]) : ℚ_[p]) = (d : ℚ_[p]) := by simp
    rw [← this]; exact (d : ℤ_[p]).2
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hd).trans ?_
  rw [norm_div, Padic.norm_p_pow, div_le_one (zpow_pos hpR _)]
  exact hb

variable {e : ℚ_[p] → ℂ_[p]}

def lat1Chi (e : ℚ_[p] → ℂ_[p]) (s : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k d : ℕ) (y : Lat p ι) :
    ℂ_[p] :=
  e ((d : ℚ_[p]) * (((s y - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ k))

theorem lat1Chi_const (he : IsAddCharWithIntegerKernel p e) (s : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k d : ℕ) (y y' : Lat p ι)
    (h : y' ∈ cell p k y) : lat1Chi p e s k d y' = lat1Chi p e s k d y := by
  unfold lat1Chi
  have hsplit : (d : ℚ_[p]) * (((s y' - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ k) =
      (d : ℚ_[p]) * (((s y - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ k) +
      (d : ℚ_[p]) * (((s y' - s y : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ k) := by
    push_cast; ring
  rw [hsplit, he.1, (he.2 _).2 (norm_natCast_mul_div_pow_le_one p _ k (norm_form_sub_le_of_mem_cell p s k y y' h) d), mul_one]

def formCharacterLocallyConstant (he : IsAddCharWithIntegerKernel p e) (s : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k d : ℕ) :
    LocallyConstant (Lat p ι) ℂ_[p] where
  toFun := lat1Chi p e s k d
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    have hy : y ∈ cell p k y := fun i => by simp
    filter_upwards [(orb_cell_clopen p k y).isOpen.mem_nhds hy] with y' hy'
    exact lat1Chi_const p he s k d y y' hy'

theorem formCharacterLocallyConstant_apply (he : IsAddCharWithIntegerKernel p e) (s : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k d : ℕ) (y : Lat p ι) :
    formCharacterLocallyConstant p he s k d y = lat1Chi p e s k d y := rfl

open Classical in
theorem sum_formCharacterLocallyConstant (he : IsAddCharWithIntegerKernel p e) (s : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k : ℕ) (y : Lat p ι) :
    ∑ d ∈ Finset.range (p ^ k), formCharacterLocallyConstant p he s k d y =
      if y ∈ FormCongruentOneSet p s k then ((p ^ k : ℕ) : ℂ_[p]) else 0 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : (p : ℚ_[p]) ^ k ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  simp only [formCharacterLocallyConstant_apply, lat1Chi]
  have h1 : ‖(p : ℚ_[p]) ^ k * (((s y - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ k)‖ ≤ 1 := by
    rw [mul_div_cancel₀ _ hp0]; exact (s y - 1).2
  rw [(addCharIntegerKernelFacts_holds (p := p) e he).2.2.2.2 k _ h1]
  have hiff : ‖((s y - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ k‖ ≤ 1 ↔ y ∈ FormCongruentOneSet p s k := by
    rw [norm_div, Padic.norm_p_pow, div_le_one (zpow_pos hpR _)]
    rfl
  by_cases h : y ∈ FormCongruentOneSet p s k
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

end

theorem latticeOrderOneBound_holds : LatticeOrderOneBound p := by
  intro hO ι _ μ s k j hFTZ hOrd x f hf
  classical
  obtain ⟨e, he⟩ := (d_D1_thm : D1_Cut p)
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set ν : Dist p (Lat p ι) := ∑ d ∈ Finset.range (p ^ k), res p μ (formCharacterLocallyConstant p he s k d) with hν
  have hνapp : ∀ g, ν g = ∑ d ∈ Finset.range (p ^ k), μ (formCharacterLocallyConstant p he s k d * g) := by
    intro g
    rw [hν, LinearMap.sum_apply]
    rfl
  have hpk : ‖((p ^ k : ℕ) : ℂ_[p])‖ = (p : ℝ) ^ (-(k : ℤ)) := by
    rw [orb_norm_nat, Nat.cast_pow, Padic.norm_p_pow]
  have hFT : FT p ν 1 := by
    intro ψ hψ0 hψ
    rw [hνapp]
    refine orb_norm_sum_le p _ _ _ zero_le_one fun d _ => ?_
    set c : ℂ_[p] := e ((d : ℚ_[p]) * (1 / (p : ℚ_[p]) ^ k)) with hc
    let ψ' : LocallyConstant (Lat p ι) ℂ_[p] := c • (formCharacterLocallyConstant p he s k d * ψ)
    have hψ'0 : ψ' 0 = 1 := by
      show c * (lat1Chi p e s k d 0 * ψ 0) = 1
      rw [hψ0, mul_one, hc, lat1Chi, map_zero, ← he.1]
      have : (d : ℚ_[p]) * (1 / (p : ℚ_[p]) ^ k) +
          (d : ℚ_[p]) * ((((0 : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ k) = 0 := by
        push_cast; ring
      rw [this]; exact (he.2 0).2 (by simp)
    have hψ' : ∀ a b, ψ' (a + b) = ψ' a * ψ' b := by
      intro a b
      show c * (lat1Chi p e s k d (a + b) * ψ (a + b)) =
        c * (lat1Chi p e s k d a * ψ a) * (c * (lat1Chi p e s k d b * ψ b))
      rw [hψ]
      have hsum : c * lat1Chi p e s k d (a + b) =
          c * lat1Chi p e s k d a * (c * lat1Chi p e s k d b) := by
        simp only [hc, lat1Chi, ← he.1]
        congr 1
        rw [map_add]; push_cast; ring
      linear_combination (ψ a * ψ b) * hsum
    have hI := hFTZ ψ' hψ'0 hψ'
    obtain ⟨zz, hzz⟩ := hI
    have hn1 : ‖μ ψ'‖ ≤ 1 := by
      rw [hzz, norm_algebraMap']; exact zz.2
    have hcn : ‖c‖ = 1 := d_e_norm he _
    have : μ ψ' = c * μ (formCharacterLocallyConstant p he s k d * ψ) := by
      show μ (c • (formCharacterLocallyConstant p he s k d * ψ)) = _
      rw [map_smul, smul_eq_mul]
    rw [this, norm_mul, hcn, one_mul] at hn1
    exact hn1
  have hgrow : ∃ (C : ℝ) (n₁ : ℕ), ∀ n ≥ n₁, ∀ a g, IsInd p g (cell p n a) →
      ‖ν g‖ ≤ C * (p : ℝ) ^ (j * n) := by
    obtain ⟨C, n₁, hC⟩ := hOrd
    refine ⟨max C 0, max n₁ k, fun n hn a g hg => ?_⟩
    have hkn : k ≤ n := le_of_max_le_right hn
    have hloc : ∀ d, formCharacterLocallyConstant p he s k d * g = formCharacterLocallyConstant p he s k d a • g := by
      intro d
      ext y
      simp only [LocallyConstant.coe_mul, LocallyConstant.coe_smul, Pi.mul_apply, Pi.smul_apply,
        smul_eq_mul]
      by_cases hy : y ∈ cell p n a
      · rw [formCharacterLocallyConstant_apply, formCharacterLocallyConstant_apply,
          lat1Chi_const p he s k d a y (cell_subset_cell_of_le p hkn a hy)]
      · rw [(hg y).2 hy, mul_zero, mul_zero]
    have hνg : ν g = (∑ d ∈ Finset.range (p ^ k), formCharacterLocallyConstant p he s k d a) * μ g := by
      rw [hνapp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hloc, map_smul, smul_eq_mul]
    rw [hνg, sum_formCharacterLocallyConstant]
    have hpos : 0 ≤ max C 0 * (p : ℝ) ^ (j * n) := by positivity
    by_cases ha : a ∈ FormCongruentOneSet p s k
    · rw [if_pos ha, norm_mul, hpk]
      have h2 := hC n (le_of_max_le_left hn) a ha g hg
      calc (p : ℝ) ^ (-(k : ℤ)) * ‖μ g‖ ≤ 1 * ‖μ g‖ :=
            mul_le_mul_of_nonneg_right (zpow_le_one_of_nonpos₀
              (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by simp)) (norm_nonneg _)
        _ ≤ max C 0 * (p : ℝ) ^ (j * n) := by
            rw [one_mul]
            exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · rw [if_neg ha, zero_mul, norm_zero]; exact hpos
  let g : LocallyConstant (Lat p ι) ℂ_[p] := LocallyConstant.charFn ℂ_[p] (orb_cell_clopen p 1 x)
  have hg : IsInd p g (cell p 1 x) := fun y => by
    simp only [g, LocallyConstant.coe_charFn, Set.indicator_apply]
    constructor
    · intro hy; rw [if_pos hy]; rfl
    · intro hy; rw [if_neg hy]
  have hOb := hO ι ν j hFT hgrow x g hg
  have hsumfun : (∑ d ∈ Finset.range (p ^ k), formCharacterLocallyConstant p he s k d * g) =
      ((p ^ k : ℕ) : ℂ_[p]) • f := by
    have hcoe : ((∑ d ∈ Finset.range (p ^ k), formCharacterLocallyConstant p he s k d * g :
        LocallyConstant (Lat p ι) ℂ_[p]) : Lat p ι → ℂ_[p]) =
        ∑ d ∈ Finset.range (p ^ k), ((formCharacterLocallyConstant p he s k d * g : LocallyConstant (Lat p ι) ℂ_[p]) :
          Lat p ι → ℂ_[p]) :=
      map_sum (LocallyConstant.coeFnAddMonoidHom (X := Lat p ι) (Y := ℂ_[p])) _ _
    ext y
    rw [hcoe, Finset.sum_apply]
    simp only [LocallyConstant.coe_mul, Pi.mul_apply, LocallyConstant.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [← Finset.sum_mul, sum_formCharacterLocallyConstant]
    by_cases hU : y ∈ FormCongruentOneSet p s k
    · by_cases hc : y ∈ cell p 1 x
      · rw [if_pos hU, (hg y).1 hc, (hf y).1 ⟨hU, hc⟩]
      · rw [(hg y).2 hc, (hf y).2 (fun h => hc h.2), mul_zero, mul_zero]
    · rw [if_neg hU, zero_mul, (hf y).2 (fun h => hU h.1), mul_zero]
  have hνg : ν g = ((p ^ k : ℕ) : ℂ_[p]) * μ f := by
    rw [hνapp, ← map_sum, hsumfun, map_smul, smul_eq_mul]
  rw [hνg, norm_mul, hpk] at hOb
  have hp' : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := by positivity
  calc ‖μ f‖ = (p : ℝ) ^ k * ((p : ℝ) ^ (-(k : ℤ)) * ‖μ f‖) := by
        rw [← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ (p : ℝ) ^ k * (p : ℝ) ^ (2 * j) := mul_le_mul_of_nonneg_left hOb (by positivity)
    _ = (p : ℝ) ^ (k + 2 * j) := by rw [pow_add]

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
