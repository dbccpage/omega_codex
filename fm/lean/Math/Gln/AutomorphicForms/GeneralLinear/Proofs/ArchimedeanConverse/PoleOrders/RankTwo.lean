import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ReducedGammaFactors

open Complex MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoleOrdersRankTwo
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanConverse

theorem hd : dd ℝ = 1 := by simp [dd]

theorem weight_parity_succ (i : ℤ) : (wt ℝ i = 0 ∧ wt ℝ (i + 1) = 1) ∨ (wt ℝ i = 1 ∧ wt ℝ (i + 1) = 0) := by
  simp only [wt, hd, if_true]
  rcases Int.emod_two_eq_zero_or_one i with h | h
  · left; have : (i + 1) % 2 = 1 := by omega
    rw [h, this]; exact ⟨rfl, rfl⟩
  · right; have : (i + 1) % 2 = 0 := by omega
    rw [h, this]; exact ⟨rfl, rfl⟩

theorem iLL (i : ℤ) (u : ℂ) : iL ℝ (i, u) * iL ℝ (i + 1, u) = (Gammaℂ u)⁻¹ := by
  simp only [iL, hd, if_true]
  rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
  rcases weight_parity_succ i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; simp
  · rw [h1, h2]; simp [mul_comm]

theorem iRR (i : ℤ) (u : ℂ) : iR ℝ (i, u) * iR ℝ (i + 1, u) = I ^ (-1 : ℤ) * (Gammaℂ (1 - u))⁻¹ := by
  unfold iR
  simp only
  have e : iL ℝ (-i, 1 - u) * iL ℝ (-(i + 1), 1 - u) = (Gammaℂ (1 - u))⁻¹ := by
    have := iLL (-(i + 1)) (1 - u)
    have h2 : -(i + 1) + 1 = -i := by ring
    rw [h2] at this
    rw [mul_comm]; exact this
  have w : I ^ (-(wt ℝ i : ℤ)) * I ^ (-(wt ℝ (i + 1) : ℤ)) = I ^ (-1 : ℤ) := by
    rw [← zpow_add₀ I_ne_zero]
    congr 1
    rcases weight_parity_succ i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp
  calc _ = (I ^ (-(wt ℝ i : ℤ)) * I ^ (-(wt ℝ (i + 1) : ℤ))) * (iL ℝ (-i, 1 - u) * iL ℝ (-(i + 1), 1 - u)) := by ring
    _ = _ := by rw [w, e]

theorem fL (L : Multiset CharacterEntry) (z : ℂ) : pL ℝ L z * pL ℝ (L.map (· + (1, 0))) z = rg (L.map Prod.snd) z := by
  unfold pL rg
  rw [Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp, Prod.fst_add, Prod.snd_add, add_zero]
  exact iLL x.1 (z + x.2)

theorem fR (L : Multiset CharacterEntry) (z : ℂ) : reducedGammaFactorProd ℝ L z * reducedGammaFactorProd ℝ (L.map (· + (1, 0))) z = (I ^ (-1 : ℤ)) ^ L.card * rg (L.map fun x => 1 - x.2) (-z) := by
  unfold reducedGammaFactorProd rg
  rw [Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul]
  have : (L.map fun x => iR ℝ (x.1, z + x.2) * ((fun x : CharacterEntry => iR ℝ (x.1, z + x.2)) ∘ fun x => x + (1, 0)) x) = L.map fun x => I ^ (-1 : ℤ) * ((fun p => (Gammaℂ (-z + p))⁻¹) ∘ fun x : CharacterEntry => 1 - x.2) x := by
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp, Prod.fst_add, Prod.snd_add, add_zero]
    rw [iRR]; congr 3; ring
  rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]

theorem main : ConverseTheoremPreliminaries.FiniteOrderInStripsRules → ArchimedeanConverse.St_two := by
  intro hfo L s
  obtain ⟨_, _, _, hrg, _⟩ := hfo
  constructor
  · have : (fun z => pL ℝ L z * pL ℝ (L.map (· + (1, 0))) z) = rg (L.map Prod.snd) := funext (fL L)
    rw [this, (hrg _).2 s]
  · have : (fun z => reducedGammaFactorProd ℝ L z * reducedGammaFactorProd ℝ (L.map (· + (1, 0))) z) = fun z => (fun _ : ℂ => (I ^ (-1 : ℤ)) ^ L.card) z * (rg (L.map fun x => 1 - x.2) ∘ fun z => -z) z := funext (fR L)
    rw [this]
    have hc : (I ^ (-1 : ℤ)) ^ L.card ≠ (0 : ℂ) := pow_ne_zero _ (zpow_ne_zero _ I_ne_zero)
    have a1 : AnalyticAt ℂ (fun _ : ℂ => (I ^ (-1 : ℤ)) ^ L.card) s := analyticAt_const
    have hn : AnalyticAt ℂ (fun z : ℂ => -z) s := analyticAt_id.neg
    have a2 : AnalyticAt ℂ (rg (L.map fun x => 1 - x.2) ∘ fun z => -z) s := ((hrg _).1.analyticAt _).comp hn
    have hm := analyticOrderAt_mul a1 a2
    have hm' : analyticOrderAt (fun z => (fun _ : ℂ => (I ^ (-1 : ℤ)) ^ L.card) z * (rg (L.map fun x => 1 - x.2) ∘ fun z => -z) z) s = _ := hm
    rw [hm', a1.analyticOrderAt_eq_zero.2 hc, zero_add, analyticOrderAt_comp_of_deriv_ne_zero hn (by simp), (hrg _).2]
    congr 1
    rw [Multiset.filter_map, Multiset.filter_map, Multiset.card_map, Multiset.card_map]
    congr 1
    refine Multiset.filter_congr fun x _ => ?_
    simp only [Function.comp]
    constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, by linear_combination -hj⟩

end GeneralLinearForms.Proofs₂.PoleOrdersRankTwo
