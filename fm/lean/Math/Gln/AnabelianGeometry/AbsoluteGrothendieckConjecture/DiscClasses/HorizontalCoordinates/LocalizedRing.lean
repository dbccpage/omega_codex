import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.HorizontalCoordinates.Projection

namespace AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}

theorem radius_nonneg_of_Rg (G : Rg β r) (i : Fin (m + 1)) : 0 ≤ r i := (G.gen i).1.le

theorem eq_zero_of_localizedNormLe_neg (G : Rg β r) {x : LeafSeriesFractionField m CC} {K : ℝ} (hK : K < 0) (hx : NLe β r x K) : x = 0 := by
  obtain ⟨a, g, e, T, F, rfl, hF⟩ := hx
  have hT : ∑ b ∈ T, ex (fun i => β i (b i)) * F b = 0 := Finset.sum_eq_zero fun b hb =>
    absurd (Le_nonneg (radius_nonneg_of_Rg G) (hF b hb)) (not_le.2 (mul_neg_of_neg_of_pos hK (pow_pos (G.gen 0).1 a)))
  rw [hT, map_zero] at e
  exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero _ sK_ne)

theorem NLe_up (G : Rg β r) {x : LeafSeriesFractionField m CC} {C C' K : ℝ} (h0 : 0 < C) (h1 : C ≤ C') (hx : NLe β r x (C * K)) :
    NLe β r x (C' * K) := by
  rcases lt_or_ge K 0 with hK | hK
  · rw [eq_zero_of_localizedNormLe_neg G (mul_neg_of_pos_of_neg h0 hK) hx]; exact NLe_zero
  · exact NLe_mono (radius_nonneg_of_Rg G 0) hx (mul_le_mul_of_nonneg_right h1 hK)

theorem exists_uniform_localizedNormLe (G : Rg β r) {ι : Type} [Fintype ι] (x : ι → LeafSeriesFractionField m CC) (hx : ∀ i, MemLocalizationAwayS β r (x i)) :
    ∃ K, 0 ≤ K ∧ ∀ i, NLe β r (x i) K := by
  choose K hK using hx
  refine ⟨∑ i, |K i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i => NLe_mono (radius_nonneg_of_Rg G 0) (hK i) ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i))

theorem OS_ik_of_mem_Hl {g : PS m CC} (hg : g ∈ HolomorphicFunctions β r) : MemLocalizationAwayS β r (ik g) := by
  obtain ⟨K, hK⟩ := hg
  exact ⟨K, NLe_of_HLe hK⟩

variable [IsUltrametricDist CC]

theorem localizedNormLe_sum (G : Rg β r) {ι : Type} (s : Finset ι) (F : ι → LeafSeriesFractionField m CC) (K : ℝ)
    (hF : ∀ i ∈ s, NLe β r (F i) K) : NLe β r (∑ i ∈ s, F i) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using NLe_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simpa using NLe_add (radius_nonneg_of_Rg G) (hF a (Finset.mem_insert_self _ _))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem localizedNormLe_add (G : Rg β r) {x y : LeafSeriesFractionField m CC} {K : ℝ} (hx : NLe β r x K) (hy : NLe β r y K) :
    NLe β r (x + y) K := by simpa using NLe_add (radius_nonneg_of_Rg G) hx hy

theorem localizedNormLe_sub (G : Rg β r) {x y : LeafSeriesFractionField m CC} {K : ℝ} (hx : NLe β r x K) (hy : NLe β r y K) :
    NLe β r (x - y) K := by simpa using NLe_sub (radius_nonneg_of_Rg G) hx hy

variable [CharZero CC]

theorem exists_NLe_EK (G : Rg β r) (w : Fin (m + 1) → ℤ) (hw : w 0 = 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x K, NLe β r x K → NLe β r (EulerDerivationFractionField w x) (C * K) := by
  obtain ⟨D, hD⟩ := G.bdd
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 0)
  have hB : ∀ i a, ‖(w i : CC) * β i a‖ * r i ≤ D * ∑ j, r j := fun i a => by
    refine mul_le_mul ?_ (Finset.single_le_sum (fun j _ => radius_nonneg_of_Rg G j) (Finset.mem_univ i)) (radius_nonneg_of_Rg G i) hD0
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one CC _)).trans (hD i a)
  refine ⟨max (D * ∑ j, r j) 1, le_max_right _ _, fun x K hx => ?_⟩
  rcases lt_or_ge K 0 with hK | hK
  · rw [eq_zero_of_localizedNormLe_neg G hK hx, fractionEuler_zero]; exact NLe_zero
  obtain ⟨a, g, e, hg⟩ := hx
  have h0 : 0 ≤ K * r 0 ^ a := mul_nonneg hK (pow_nonneg (radius_nonneg_of_Rg G 0) a)
  refine ⟨a, WeightedEulerOperator w g - C (a : CC) * g, ?_, ?_⟩
  · have := congrArg (EulerDerivationFractionField w) e
    rw [fractionEuler_mul, fractionEuler_sK_pow w hw, fractionEuler_toFraction] at this
    rw [map_sub, map_mul, map_natCast, map_natCast, ← this, ← e]
    ring
  · refine HLe_mono (HLe_sub (radius_nonneg_of_Rg G) (hle_seriesEuler_max_mul (radius_nonneg_of_Rg G) w hB hg) (HLe_C_mul (radius_nonneg_of_Rg G) _ hg))
      (max_le (le_of_eq (by ring)) ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right ((IsUltrametricDist.norm_natCast_le_one CC a).trans (le_max_right _ _)) h0

def localizationAwaySSubring (G : Rg β r) : Subring (LeafSeriesFractionField m CC) where
  carrier := {x | MemLocalizationAwayS β r x}
  zero_mem' := ⟨0, NLe_zero⟩
  one_mem' := by simpa using OS_ik_of_mem_Hl (thickLeafHolomorphicSubring β r (radius_nonneg_of_Rg G) G.add).one_mem
  add_mem' := fun ⟨_, hK⟩ ⟨_, hL⟩ => ⟨_, NLe_add (radius_nonneg_of_Rg G) hK hL⟩
  mul_mem' := fun ⟨_, hK⟩ ⟨_, hL⟩ => ⟨_, NLe_mul (radius_nonneg_of_Rg G) G.add hK hL⟩
  neg_mem' := fun ⟨K, hK⟩ => ⟨K, NLe_neg hK⟩

theorem OS_ik_of_Le (G : Rg β r) {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) : MemLocalizationAwayS β r (ik g) :=
  ⟨K, NLe_of_HLe (HLe_of_Le (additiveForm_apply_zero G.add) hg)⟩

theorem OS_sK (G : Rg β r) : MemLocalizationAwayS β r (sK m CC) := OS_ik_of_Le G (gaussLe_X (radius_nonneg_of_Rg G) 0)

theorem OS_sK_inv (G : Rg β r) : MemLocalizationAwayS β r (sK m CC)⁻¹ := by
  obtain ⟨K, hK⟩ := (localizationAwaySSubring G).one_mem
  exact ⟨_, by simpa using NLe_sK_inv_mul (G.gen 0).1 hK⟩

theorem OS_sK_zpow (G : Rg β r) (a : ℤ) : MemLocalizationAwayS β r (sK m CC ^ a) := by
  obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
  · rw [zpow_natCast]; exact (localizationAwaySSubring G).pow_mem (OS_sK G) n
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact (localizationAwaySSubring G).pow_mem (OS_sK_inv G) n

theorem memLocalization_euler (G : Rg β r) (w : Fin (m + 1) → ℤ) (hw : w 0 = 1) {x : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) :
    MemLocalizationAwayS β r (EulerDerivationFractionField w x) := by
  obtain ⟨C, _, hC⟩ := exists_NLe_EK G w hw
  obtain ⟨K, hK⟩ := hx
  exact ⟨_, hC x K hK⟩

theorem memLocalization_of_HO (G : Rg β r) {x : LeafSeriesFractionField m CC} {a : ℤ} (hx : MemPowerMulHolomorphic β r x a) : MemLocalizationAwayS β r x := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact (localizationAwaySSubring G).mul_mem (OS_sK_zpow G a) (OS_ik_of_mem_Hl hy)

theorem eventually_memPowerMulHolomorphic (G : Rg β r) {x : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) : ∃ n : ℕ, ∀ n' : ℕ, n ≤ n' → MemPowerMulHolomorphic β r x (-n') := by
  obtain ⟨K, n, g, e, hg⟩ := hx
  refine ⟨n, fun n' hn => ?_⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨e1, h1⟩ := NLe_shift (radius_nonneg_of_Rg G) e hg c
  refine ⟨_, ⟨_, h1⟩, ?_⟩
  rw [← e1, zpow_neg, zpow_natCast, mul_comm x, inv_mul_cancel_left₀ (pow_ne_zero _ sK_ne)]

end
end AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
