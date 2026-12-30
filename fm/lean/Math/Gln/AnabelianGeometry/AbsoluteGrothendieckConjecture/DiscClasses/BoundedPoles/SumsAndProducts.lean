import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.BoundedPoles.OrderProperties

set_option autoImplicit false

namespace AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ} {x y : LeafSeriesFractionField m CC} {a b : ℤ} {i : ℕ}
  {K K' : ℝ}

theorem add_mem_holomorphic (hR : Rg β r) {f g : PS m CC} (hf : f ∈ HolomorphicFunctions β r) (hg : g ∈ HolomorphicFunctions β r) : f + g ∈ HolomorphicFunctions β r := by
  obtain ⟨K, hf⟩ := hf; obtain ⟨K', hg⟩ := hg
  exact ⟨_, HLe_add (additiveBoundedGenericRadii_radius_nonneg hR) hf hg⟩
theorem mul_mem_holomorphic (hR : Rg β r) {f g : PS m CC} (hf : f ∈ HolomorphicFunctions β r) (hg : g ∈ HolomorphicFunctions β r) : f * g ∈ HolomorphicFunctions β r := by
  obtain ⟨K, hf⟩ := hf; obtain ⟨K', hg⟩ := hg
  exact ⟨_, HLe_mul (additiveBoundedGenericRadii_radius_nonneg hR) hR.add hf hg⟩
theorem C_mem_holomorphic (hR : Rg β r) (c : CC) : (MvPowerSeries.C c : PS m CC) ∈ HolomorphicFunctions β r := ⟨_, HLe_C (additiveBoundedGenericRadii_form_zero hR) c⟩
theorem X_mem_holomorphic (hR : Rg β r) (j : Fin (m + 1)) : (MvPowerSeries.X j : PS m CC) ∈ HolomorphicFunctions β r :=
  ⟨_, HLe_X (additiveBoundedGenericRadii_form_zero hR) (additiveBoundedGenericRadii_radius_nonneg hR) j⟩
theorem one_mem_holomorphic (hR : Rg β r) : (1 : PS m CC) ∈ HolomorphicFunctions β r := by simpa using C_mem_holomorphic hR (1 : CC)

theorem add_memLocalization (hR : Rg β r) (hx : MemLocalizationAwayS β r x) (hy : MemLocalizationAwayS β r y) : MemLocalizationAwayS β r (x + y) := by
  obtain ⟨K, hx⟩ := hx; obtain ⟨K', hy⟩ := hy
  exact ⟨_, NLe_add (additiveBoundedGenericRadii_radius_nonneg hR) hx hy⟩
theorem sub_memLocalization (hR : Rg β r) (hx : MemLocalizationAwayS β r x) (hy : MemLocalizationAwayS β r y) : MemLocalizationAwayS β r (x - y) := by
  rw [sub_eq_add_neg]; exact add_memLocalization hR hx (memLocalization_neg hy)
theorem mul_memLocalization (hR : Rg β r) (hx : MemLocalizationAwayS β r x) (hy : MemLocalizationAwayS β r y) : MemLocalizationAwayS β r (x * y) := by
  obtain ⟨K, hx⟩ := hx; obtain ⟨K', hy⟩ := hy
  exact ⟨_, NLe_mul (additiveBoundedGenericRadii_radius_nonneg hR) hR.add hx hy⟩
theorem sum_memLocalization {ι : Type} (hR : Rg β r) (s : Finset ι) (F : ι → LeafSeriesFractionField m CC) (hF : ∀ k ∈ s, MemLocalizationAwayS β r (F k)) :
    MemLocalizationAwayS β r (∑ k ∈ s, F k) :=
  Finset.sum_induction F (MemLocalizationAwayS β r) (fun _ _ => add_memLocalization hR) memLocalization_zero hF
theorem localizedNormLe_s_zpow (hR : Rg β r) (k : ℤ) : NLe β r (sK m CC ^ k) (r 0 ^ k) := by
  have h1 : HLe β r (1 : PS m CC) 1 := by simpa using HLe_C (r := r) (additiveBoundedGenericRadii_form_zero hR) (1 : CC)
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have := NLe_of_HLe (HLe_X_pow_mul (additiveBoundedGenericRadii_radius_nonneg hR) 0 k h1)
    rw [mul_one, mul_one, map_pow, ← fractionCoord_eq_algebraMap_X] at this
    simpa using this
  · have := fractionCoord_ne_zero (m := m) (CC := CC)
    have := (additiveBoundedGenericRadii_radius_pos hR 0).ne'
    refine ⟨k, 1, by rw [zpow_neg, zpow_natCast, map_one]; field_simp, ?_⟩
    rwa [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ this)]
theorem s_zpow_memLocalization (hR : Rg β r) (k : ℤ) : MemLocalizationAwayS β r (sK m CC ^ k) := ⟨_, localizedNormLe_s_zpow hR k⟩
theorem inv_s_memLocalization (hR : Rg β r) : MemLocalizationAwayS β r (sK m CC)⁻¹ := by simpa using s_zpow_memLocalization hR (-1)
theorem HO_imp_memLocalization (hR : Rg β r) (hx : MemPowerMulHolomorphic β r x a) : MemLocalizationAwayS β r x := by
  obtain ⟨g, hg, rfl⟩ := hx
  exact mul_memLocalization hR (s_zpow_memLocalization hR a) (memLocalization_ik_of_holomorphic hg)

theorem memPowerMulHolomorphic_add (hR : Rg β r) (hx : MemPowerMulHolomorphic β r x a) (hy : MemPowerMulHolomorphic β r y a) : MemPowerMulHolomorphic β r (x + y) a := by
  obtain ⟨g, hg, rfl⟩ := hx; obtain ⟨g', hg', rfl⟩ := hy
  exact ⟨g + g', add_mem_holomorphic hR hg hg', by rw [map_add, mul_add]⟩
theorem memPowerMulHolomorphic_sub (hR : Rg β r) (hx : MemPowerMulHolomorphic β r x a) (hy : MemPowerMulHolomorphic β r y a) : MemPowerMulHolomorphic β r (x - y) a := by
  rw [sub_eq_add_neg]; exact memPowerMulHolomorphic_add hR hx (memPowerMulHolomorphic_neg hy)
theorem memPowerMulHolomorphic_mul (hR : Rg β r) (hx : MemPowerMulHolomorphic β r x a) (hy : MemPowerMulHolomorphic β r y b) : MemPowerMulHolomorphic β r (x * y) (a + b) := by
  obtain ⟨g, hg, rfl⟩ := hx; obtain ⟨g', hg', rfl⟩ := hy
  exact ⟨g * g', mul_mem_holomorphic hR hg hg', by rw [map_mul, zpow_add₀ fractionCoord_ne_zero]; ring⟩
theorem memPowerMulHolomorphic_sum {ι : Type} (hR : Rg β r) (s : Finset ι) (F : ι → LeafSeriesFractionField m CC) (hF : ∀ k ∈ s, MemPowerMulHolomorphic β r (F k) a) :
    MemPowerMulHolomorphic β r (∑ k ∈ s, F k) a :=
  Finset.sum_induction F (fun z => MemPowerMulHolomorphic β r z a) (fun _ _ => memPowerMulHolomorphic_add hR) memPowerMulHolomorphic_zero hF
theorem memPowerMulHolomorphic_of_le (hR : Rg β r) (hx : MemPowerMulHolomorphic β r x a) (hb : b ≤ a) : MemPowerMulHolomorphic β r x b := by
  obtain ⟨g, ⟨K, hg⟩, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := Int.le.dest hb
  exact ⟨_, ⟨_, HLe_X_pow_mul (additiveBoundedGenericRadii_radius_nonneg hR) 0 k hg⟩, by
    rw [zpow_add₀ fractionCoord_ne_zero, zpow_natCast, map_mul, map_pow, ← fractionCoord_eq_algebraMap_X, mul_assoc]⟩

theorem memLocalizedIdealPower_add (hR : Rg β r) (hx : MemLocalizedIdealPower β r x i) (hy : MemLocalizedIdealPower β r y i) : MemLocalizedIdealPower β r (x + y) i :=
  ⟨add_memLocalization hR hx.1 hy.1, fun a => ord_add_of_ord (hx.2 a) (hy.2 a)⟩
theorem memLocalizedIdealPower_sub (hR : Rg β r) (hx : MemLocalizedIdealPower β r x i) (hy : MemLocalizedIdealPower β r y i) : MemLocalizedIdealPower β r (x - y) i :=
  ⟨sub_memLocalization hR hx.1 hy.1, fun a => ord_sub_of_ord (hx.2 a) (hy.2 a)⟩
theorem memLocalizedIdealPower_mul_left (hR : Rg β r) (hx : MemLocalizationAwayS β r x) (hy : MemLocalizedIdealPower β r y i) : MemLocalizedIdealPower β r (x * y) i := by
  refine ⟨mul_memLocalization hR hx hy.1, fun a => ?_⟩
  obtain ⟨b, hb⟩ := exists_order_of_memLocalization hx
  simpa using ord_mul_add (hb i) (hy.2 (a - b))
theorem memLocalizedIdealPower_sum {ι : Type} (hR : Rg β r) (s : Finset ι) (F : ι → LeafSeriesFractionField m CC) (hF : ∀ k ∈ s, MemLocalizedIdealPower β r (F k) i) :
    MemLocalizedIdealPower β r (∑ k ∈ s, F k) i :=
  Finset.sum_induction F (fun z => MemLocalizedIdealPower β r z i) (fun _ _ => memLocalizedIdealPower_add hR) memLocalizedIdealPower_zero hF

theorem GO_imp_memLocalization (hR : Rg β r) (hx : MemPowerMulHolomorphicModIdeal β r x a i) : MemLocalizationAwayS β r x := by
  obtain ⟨z, hz, hx⟩ := hx
  simpa using add_memLocalization hR (HO_imp_memLocalization hR hx) hz.1
theorem memPowerMulHolomorphicModIdeal_add (hR : Rg β r) (hx : MemPowerMulHolomorphicModIdeal β r x a i) (hy : MemPowerMulHolomorphicModIdeal β r y a i) : MemPowerMulHolomorphicModIdeal β r (x + y) a i := by
  obtain ⟨z, hz, hx⟩ := hx; obtain ⟨z', hz', hy⟩ := hy
  exact ⟨z + z', memLocalizedIdealPower_add hR hz hz', by have := memPowerMulHolomorphic_add hR hx hy; rwa [← add_sub_add_comm] at this⟩
theorem memPowerMulHolomorphicModIdeal_sub (hR : Rg β r) (hx : MemPowerMulHolomorphicModIdeal β r x a i) (hy : MemPowerMulHolomorphicModIdeal β r y a i) : MemPowerMulHolomorphicModIdeal β r (x - y) a i := by
  rw [sub_eq_add_neg]; exact memPowerMulHolomorphicModIdeal_add hR hx (memPowerMulHolomorphicModIdeal_neg hy)
theorem memPowerMulHolomorphicModIdeal_sum {ι : Type} (hR : Rg β r) (s : Finset ι) (F : ι → LeafSeriesFractionField m CC) (hF : ∀ k ∈ s, MemPowerMulHolomorphicModIdeal β r (F k) a i) :
    MemPowerMulHolomorphicModIdeal β r (∑ k ∈ s, F k) a i :=
  Finset.sum_induction F (fun z => MemPowerMulHolomorphicModIdeal β r z a i) (fun _ _ => memPowerMulHolomorphicModIdeal_add hR) (memPowerMulHolomorphicModIdeal_of_memPowerMulHolomorphic memPowerMulHolomorphic_zero i) hF
theorem memPowerMulHolomorphicModIdeal_of_order_le (hR : Rg β r) (hx : MemPowerMulHolomorphicModIdeal β r x a i) (hb : b ≤ a) : MemPowerMulHolomorphicModIdeal β r x b i :=
  hx.imp fun _ hz => ⟨hz.1, memPowerMulHolomorphic_of_le hR hz.2 hb⟩
theorem memPowerMulHolomorphicModIdeal_mul_left (hR : Rg β r) (hx : MemPowerMulHolomorphic β r x a) (hy : MemPowerMulHolomorphicModIdeal β r y b i) : MemPowerMulHolomorphicModIdeal β r (x * y) (a + b) i := by
  obtain ⟨z, hz, hy⟩ := hy
  exact ⟨x * z, memLocalizedIdealPower_mul_left hR (HO_imp_memLocalization hR hx) hz, by rw [← mul_sub]; exact memPowerMulHolomorphic_mul hR hx hy⟩

theorem memLocalization_of_NLeT (hR : Rg β r) (hx : NormLeModIdealPower β r i x K) : MemLocalizationAwayS β r x := by
  obtain ⟨z, hz, hx⟩ := hx
  simpa using add_memLocalization hR ⟨_, hx⟩ hz.1
theorem NLeT_add (hR : Rg β r) (hx : NormLeModIdealPower β r i x K) (hy : NormLeModIdealPower β r i y K) : NormLeModIdealPower β r i (x + y) K := by
  obtain ⟨z, hz, hx⟩ := hx; obtain ⟨z', hz', hy⟩ := hy
  exact ⟨z + z', memLocalizedIdealPower_add hR hz hz', by
    have := NLe_add (additiveBoundedGenericRadii_radius_nonneg hR) hx hy; rwa [← add_sub_add_comm, max_self] at this⟩
theorem NLeT_sub (hR : Rg β r) (hx : NormLeModIdealPower β r i x K) (hy : NormLeModIdealPower β r i y K) : NormLeModIdealPower β r i (x - y) K := by
  rw [sub_eq_add_neg]; exact NLeT_add hR hx (NLeT_neg hy)
theorem NLeT_sum {ι : Type} (hR : Rg β r) (s : Finset ι) (F : ι → LeafSeriesFractionField m CC)
    (hF : ∀ k ∈ s, NormLeModIdealPower β r i (F k) K) : NormLeModIdealPower β r i (∑ k ∈ s, F k) K :=
  Finset.sum_induction F (fun z => NormLeModIdealPower β r i z K) (fun _ _ => NLeT_add hR) (normLeModIdeal_of_memLocalizedIdealPower memLocalizedIdealPower_zero K) hF
theorem NLeT_mul (hR : Rg β r) (hx : NLe β r x K) (hy : NormLeModIdealPower β r i y K') : NormLeModIdealPower β r i (x * y) (K * K') := by
  obtain ⟨z, hz, hy⟩ := hy
  exact ⟨x * z, memLocalizedIdealPower_mul_left hR ⟨_, hx⟩ hz, by rw [← mul_sub]; exact NLe_mul (additiveBoundedGenericRadii_radius_nonneg hR) hR.add hx hy⟩

end
end AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
