import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.BoundedPoles.WeightFiltration

set_option autoImplicit false

namespace AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ} {x y : LeafSeriesFractionField m CC} {a b : ℤ} {i i' : ℕ}

theorem pi_single_zero_one_apply_zero : (Pi.single 0 1 : Fin (m + 1) → ℤ) 0 = 1 := Pi.single_eq_same _ _

theorem ord_of_le₂ (hx : Ord x a i) (h : b ≤ a) : Ord x b i :=
  Ord_iff_Van.2 (weightVanishing_of_le (Ord_iff_Van.1 hx) h)
theorem Ord_mono_i (hx : Ord x a i) (h : i' ≤ i) : Ord x a i' :=
  Ord_iff_Van.2 (Van_mono_i (Ord_iff_Van.1 hx) h)
theorem ord_zero_element : Ord (0 : LeafSeriesFractionField m CC) a i := Ord_iff_Van.2 weightVanishing_zero
theorem ord_neg_of_ord (hx : Ord x a i) : Ord (-x) a i := Ord_iff_Van.2 (Van_neg (Ord_iff_Van.1 hx))
theorem ord_add_of_ord (hx : Ord x a i) (hy : Ord y a i) : Ord (x + y) a i :=
  Ord_iff_Van.2 (weightVanishing_add pi_single_zero_one_apply_zero (Ord_iff_Van.1 hx) (Ord_iff_Van.1 hy))
theorem ord_sub_of_ord (hx : Ord x a i) (hy : Ord y a i) : Ord (x - y) a i :=
  Ord_iff_Van.2 (weightVanishing_sub pi_single_zero_one_apply_zero (Ord_iff_Van.1 hx) (Ord_iff_Van.1 hy))
theorem ord_finset_sum₂ {ι : Type} (s : Finset ι) (F : ι → LeafSeriesFractionField m CC) (hF : ∀ k ∈ s, Ord (F k) a i) :
    Ord (∑ k ∈ s, F k) a i :=
  Ord_iff_Van.2 (weightVanishing_sum pi_single_zero_one_apply_zero s F fun k hk => Ord_iff_Van.1 (hF k hk))
theorem ord_mul_add (hx : Ord x a i) (hy : Ord y b i) : Ord (x * y) (a + b) i :=
  Ord_iff_Van.2 (weightVanishing_mul (Ord_iff_Van.1 hx) (Ord_iff_Van.1 hy))
theorem boundedPoles_Ord_zpow_mul (k : ℤ) (hx : Ord x a i) : Ord (sK m CC ^ k * x) (a + k) i :=
  Ord_iff_Van.2 (Van_zpow_mul pi_single_zero_one_apply_zero k (Ord_iff_Van.1 hx))
theorem Ord_zpow_iff (k : ℤ) : Ord (sK m CC ^ k * x) (a + k) i ↔ Ord x a i := by
  rw [Ord_iff_Van, Ord_iff_Van, Van_zpow_iff pi_single_zero_one_apply_zero]
theorem Ord_inv_mul (hx : Ord x a i) : Ord ((sK m CC)⁻¹ * x) (a - 1) i :=
  Ord_iff_Van.2 (Van_inv_mul pi_single_zero_one_apply_zero (Ord_iff_Van.1 hx))
theorem order_euler (w : Fin (m + 1) → ℤ) (hx : Ord x a i) : Ord (EulerDerivationFractionField w x) a i :=
  Ord_iff_Van.2 (Van_euler w (Ord_iff_Van.1 hx))

theorem Ord_of_eq {A : ℕ} {g : PS m CC} (e : x * sK m CC ^ A = ik g) (i : ℕ) : Ord x (-A) i :=
  ⟨A, g, e, fun I _ h => absurd h (by omega)⟩
theorem order_ik_zero (g : PS m CC) (i : ℕ) : Ord (ik g : LeafSeriesFractionField m CC) 0 i := by
  simpa using Ord_of_eq (x := ik g) (A := 0) (g := g) (by simp) i
theorem ord_one_zero : Ord (1 : LeafSeriesFractionField m CC) 0 i := by simpa using order_ik_zero (1 : PS m CC) i
theorem order_ik_mul (g : PS m CC) (hx : Ord x a i) : Ord (ik g * x) a i := by
  simpa using ord_mul_add (order_ik_zero g i) hx
theorem ord_s_zpow (k : ℤ) (i : ℕ) : Ord (sK m CC ^ k) k i := by
  simpa using boundedPoles_Ord_zpow_mul k (ord_one_zero (m := m) (CC := CC) (i := i))

theorem eq_zero_of_Ord (hx : ∀ (a : ℤ) (i : ℕ), Ord x a i) : x = 0 := by
  obtain ⟨B, g, e, -⟩ := hx 0 0
  have hg : g = 0 := by
    ext I
    have := (ord_iff_coeff_eq_zero e).mp (hx ((I 0 : ℤ) - B + 1) (dg I + 1)) I (Nat.lt_succ_self _) (by linarith)
    simpa using this
  rw [hg, map_zero] at e
  exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ fractionCoord_ne_zero)

theorem Ord_line {z : LeafSeriesFractionField 0 CC} (hz : Ord z a 1) (i : ℕ) : Ord z a i := by
  obtain ⟨B, g, e, h⟩ := hz
  exact ⟨B, g, e, fun I _ h2 => h I (by simp [dg]) h2⟩

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem eq_zero_of_memLocalizedIdealPower_one_line {β : Fin 1 → (Fin h → ℤ_[p]) → CC} {r : Fin 1 → ℝ} {z : LeafSeriesFractionField 0 CC} (hz : MemLocalizedIdealPower β r z 1) :
    z = 0 := eq_zero_of_Ord fun a i => Ord_line (hz.2 a) i

variable {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ} {K K' : ℝ}

theorem eq_zero_of_forall_memLocalizedIdealPower (hx : ∀ i, MemLocalizedIdealPower β r x i) : x = 0 := eq_zero_of_Ord fun a i => (hx i).2 a
theorem additiveBoundedGenericRadii_radius_pos (hR : Rg β r) (j : Fin (m + 1)) : 0 < r j := (hR.gen j).1
theorem additiveBoundedGenericRadii_radius_nonneg (hR : Rg β r) (j : Fin (m + 1)) : 0 ≤ r j := (hR.gen j).1.le
theorem additiveBoundedGenericRadii_form_zero (hR : Rg β r) (j : Fin (m + 1)) : β j 0 = 0 := additiveForm_apply_zero hR.add j
theorem exists_order_of_memLocalization (hx : MemLocalizationAwayS β r x) : ∃ a : ℤ, ∀ i, Ord x a i := by
  obtain ⟨K, A, g, e, -⟩ := hx
  exact ⟨_, Ord_of_eq e⟩
theorem memLocalization_zero : MemLocalizationAwayS β r (0 : LeafSeriesFractionField m CC) := ⟨0, NLe_zero⟩
theorem memLocalization_neg (hx : MemLocalizationAwayS β r x) : MemLocalizationAwayS β r (-x) := hx.imp fun _ => NLe_neg
theorem memLocalization_ik_of_holomorphic {g : PS m CC} (hg : g ∈ HolomorphicFunctions β r) : MemLocalizationAwayS β r (ik g) := hg.imp fun _ => NLe_of_HLe
theorem ord_of_memPowerMulHolomorphic (hx : MemPowerMulHolomorphic β r x a) (i : ℕ) : Ord x a i := by
  obtain ⟨g, -, rfl⟩ := hx
  simpa using boundedPoles_Ord_zpow_mul a (order_ik_zero g i)
theorem memPowerMulHolomorphic_zero : MemPowerMulHolomorphic β r (0 : LeafSeriesFractionField m CC) a := ⟨0, ⟨0, HLe_zero⟩, by simp⟩
theorem memPowerMulHolomorphic_neg (hx : MemPowerMulHolomorphic β r x a) : MemPowerMulHolomorphic β r (-x) a := by
  obtain ⟨g, ⟨K, hg⟩, rfl⟩ := hx
  exact ⟨-g, ⟨K, HLe_neg hg⟩, by simp⟩
theorem HO_ik_zero_of_holomorphic {g : PS m CC} (hg : g ∈ HolomorphicFunctions β r) : MemPowerMulHolomorphic β r (ik g) 0 := ⟨g, hg, by simp⟩
theorem memPowerMulHolomorphic_zpow_mul_add (k : ℤ) (hx : MemPowerMulHolomorphic β r x a) : MemPowerMulHolomorphic β r (sK m CC ^ k * x) (a + k) := by
  obtain ⟨g, hg, rfl⟩ := hx
  exact ⟨g, hg, by rw [add_comm a, zpow_add₀ fractionCoord_ne_zero, mul_assoc]⟩
theorem exists_HO_of_memLocalization (hx : MemLocalizationAwayS β r x) : ∃ a : ℤ, MemPowerMulHolomorphic β r x a := by
  obtain ⟨K, A, g, e, hg⟩ := hx
  refine ⟨-A, g, ⟨_, hg⟩, ?_⟩
  have := fractionCoord_ne_zero (m := m) (CC := CC)
  rw [← e, zpow_neg, zpow_natCast]; field_simp
theorem memLocalizedIdealPower_zero : MemLocalizedIdealPower β r (0 : LeafSeriesFractionField m CC) i := ⟨memLocalization_zero, fun _ => ord_zero_element⟩
theorem memLocalizedIdealPower_neg (hx : MemLocalizedIdealPower β r x i) : MemLocalizedIdealPower β r (-x) i := ⟨memLocalization_neg hx.1, fun a => ord_neg_of_ord (hx.2 a)⟩
theorem memLocalizedIdealPower_of_le (hx : MemLocalizedIdealPower β r x i) (h : i' ≤ i) : MemLocalizedIdealPower β r x i' :=
  ⟨hx.1, fun a => Ord_mono_i (hx.2 a) h⟩
theorem memPowerMulHolomorphicModIdeal_of_memPowerMulHolomorphic (hx : MemPowerMulHolomorphic β r x a) (i : ℕ) : MemPowerMulHolomorphicModIdeal β r x a i := ⟨0, memLocalizedIdealPower_zero, by simpa using hx⟩
theorem memPowerMulHolomorphicModIdeal_of_memLocalizedIdealPower (hx : MemLocalizedIdealPower β r x i) (a : ℤ) : MemPowerMulHolomorphicModIdeal β r x a i := ⟨x, hx, by simpa using memPowerMulHolomorphic_zero⟩
theorem ord_of_memPowerMulHolomorphicModIdeal (hx : MemPowerMulHolomorphicModIdeal β r x a i) : Ord x a i := by
  obtain ⟨z, hz, hx⟩ := hx
  simpa using ord_add_of_ord (ord_of_memPowerMulHolomorphic hx i) (hz.2 a)
theorem memPowerMulHolomorphicModIdeal_neg (hx : MemPowerMulHolomorphicModIdeal β r x a i) : MemPowerMulHolomorphicModIdeal β r (-x) a i := by
  obtain ⟨z, hz, hx⟩ := hx
  exact ⟨-z, memLocalizedIdealPower_neg hz, by have := memPowerMulHolomorphic_neg hx; rwa [neg_sub'] at this⟩
theorem memPowerMulHolomorphicModIdeal_of_ideal_pow_le (hx : MemPowerMulHolomorphicModIdeal β r x a i) (h : i' ≤ i) : MemPowerMulHolomorphicModIdeal β r x a i' :=
  hx.imp fun _ hz => ⟨memLocalizedIdealPower_of_le hz.1 h, hz.2⟩
theorem NLeT_of_NLe (hx : NLe β r x K) (i : ℕ) : NormLeModIdealPower β r i x K := ⟨0, memLocalizedIdealPower_zero, by simpa using hx⟩
theorem normLeModIdeal_of_memLocalizedIdealPower (hx : MemLocalizedIdealPower β r x i) (K : ℝ) : NormLeModIdealPower β r i x K := ⟨x, hx, by simpa using NLe_zero⟩
theorem NLeT_neg (hx : NormLeModIdealPower β r i x K) : NormLeModIdealPower β r i (-x) K := by
  obtain ⟨z, hz, hx⟩ := hx
  exact ⟨-z, memLocalizedIdealPower_neg hz, by have := NLe_neg hx; rwa [neg_sub'] at this⟩
theorem NLeT_mono (hR : Rg β r) (hx : NormLeModIdealPower β r i x K) (h : K ≤ K') : NormLeModIdealPower β r i x K' :=
  hx.imp fun _ hz => ⟨hz.1, NLe_mono (additiveBoundedGenericRadii_radius_nonneg hR 0) hz.2 h⟩

end
end AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
