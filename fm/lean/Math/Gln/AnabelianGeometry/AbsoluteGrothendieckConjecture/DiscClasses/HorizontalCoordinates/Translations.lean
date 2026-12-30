import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.HorizontalCoordinates.Orders
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.ExponentialSmallDisc

namespace AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h q : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  {χ : Fin q → AddChar (Fin h → ℤ_[p]) CC} {τ : Fin q → LeafSeriesFractionField m CC → LeafSeriesFractionField m CC}
  (G : Rg β r) (hT : Tau β r χ τ) (t : Fin q)
include G hT

theorem seriesTranslation_zero : τ t 0 = 0 := by
  have := hT.add t 0 0 (localizationAwaySSubring G).zero_mem (localizationAwaySSubring G).zero_mem
  rw [add_zero] at this
  linear_combination -this

theorem seriesTranslation_sub {x y : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) (hy : MemLocalizationAwayS β r y) : τ t (x - y) = τ t x - τ t y := by
  have := hT.add t (x - y) y ((localizationAwaySSubring G).sub_mem hx hy) hy
  rw [sub_add_cancel] at this
  linear_combination -this

theorem seriesTranslation_sum {ι : Type} (s : Finset ι) (F : ι → LeafSeriesFractionField m CC) (hF : ∀ j ∈ s, MemLocalizationAwayS β r (F j)) :
    τ t (∑ j ∈ s, F j) = ∑ j ∈ s, τ t (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using seriesTranslation_zero G hT t
  | insert a s ha ih =>
    have h1 : ∀ j ∈ s, MemLocalizationAwayS β r (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hT.add t _ _ (hF a (Finset.mem_insert_self _ _))
      ((localizationAwaySSubring G).sum_mem h1), ih h1]

theorem tau_Le {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) : τ t (ik g) = ik g := by
  have e : br β 0 = 1 := by
    have : (fun i => β i ((0 : Fin (m + 1) → Fin h → ℤ_[p]) i)) = 0 := funext fun i => additiveForm_apply_zero G.add i
    rw [br, this, expSeries_zero₂]
  have := hT.val t 0 g hg.1
  simpa [e] using this

theorem tau_s : τ t (sK m CC) = sK m CC := tau_Le G hT t (gaussLe_X (radius_nonneg_of_Rg G) 0)

theorem seriesTranslation_one : τ t 1 = 1 := by simpa using tau_Le G hT t (gaussLe_one₂ r)

theorem seriesTranslation_inv_s : τ t (sK m CC)⁻¹ = (sK m CC)⁻¹ := by
  have := hT.mul t _ _ (OS_sK G) (OS_sK_inv G)
  rw [mul_inv_cancel₀ sK_ne, seriesTranslation_one G hT, tau_s G hT] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem seriesTranslation_pow {x : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) (n : ℕ) : τ t (x ^ n) = τ t x ^ n := by
  induction n with
  | zero => simpa using seriesTranslation_one G hT t
  | succ n ih => rw [pow_succ, pow_succ, hT.mul t _ _ ((localizationAwaySSubring G).pow_mem hx n) hx, ih]

theorem tau_zpow (a : ℤ) : τ t (sK m CC ^ a) = sK m CC ^ a := by
  obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
  · rw [zpow_natCast, seriesTranslation_pow G hT t (OS_sK G), tau_s G hT]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, seriesTranslation_pow G hT t (OS_sK_inv G), seriesTranslation_inv_s G hT]

theorem seriesTranslation_sum_mul_eq_character_twist (T : Finset (Fin (m + 1) → Fin h → ℤ_[p])) (g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC)
    (hg : ∀ a ∈ T, MvPowerSeries.IsRestricted r (g a)) :
    τ t (ik (∑ a ∈ T, br β a * g a)) = ik (∑ a ∈ T, C (χ t (a 0)) * (br β a * g a)) := by
  rw [map_sum, map_sum, seriesTranslation_sum G hT t]
  · exact Finset.sum_congr rfl fun a ha => hT.val t a _ (hg a ha)
  · intro a ha
    obtain ⟨K, _, hK⟩ := Le_of_restr (hg a ha)
    exact ⟨K, NLe_of_HLe (HLe_ex a hK)⟩

theorem exists_translate_ik_eq_of_holomorphic {y : PS m CC} (hy : y ∈ HolomorphicFunctions β r) : ∃ g, τ t (ik y) = ik g := by
  obtain ⟨K, T, g, rfl, hg⟩ := hy
  exact ⟨_, seriesTranslation_sum_mul_eq_character_twist G hT t T g fun a ha => (hg a ha).1⟩

theorem tau_In {ι : Type} [Fintype ι] (x : ι → LeafSeriesFractionField m CC) (hx : ∀ j, MemLocalizationAwayS β r (x j)) :
    ∃ a, ∀ j, memZPowMulSeries (τ t (x j)) a := by
  choose n hn using fun j => eventually_memPowerMulHolomorphic G (hT.os t _ (hx j))
  refine ⟨-((∑ j, n j : ℕ) : ℤ), fun j => ?_⟩
  obtain ⟨y, _, e⟩ := hn j _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  exact ⟨y, e⟩

end
end AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
