import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.HorizontalCoordinates.LocalizedRing

namespace AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

def memZPowMulSeries (x : LeafSeriesFractionField m CC) (a : ℤ) : Prop := ∃ g : PS m CC, x = sK m CC ^ a * ik g

theorem dg_le_of_le {I J : Fin (m + 1) →₀ ℕ} (hJ : J ≤ I) : dg J ≤ dg I := Finset.sum_le_sum fun j _ => hJ j.succ

theorem ik_X_zero_pow (c : ℕ) : (ik (X 0 ^ c) : LeafSeriesFractionField m CC) = sK m CC ^ c := by rw [map_pow]; rfl

theorem coeff_X_pow_mul_eq_zero_of_lt {g : PS m CC} {b : ℤ} {i : ℕ} (c : ℕ)
    (hg : ∀ I : Fin (m + 1) →₀ ℕ, dg I < i → (I 0 : ℤ) < b → coeff I g = 0) :
    ∀ I : Fin (m + 1) →₀ ℕ, dg I < i → (I 0 : ℤ) < b + c → coeff I (X 0 ^ c * g) = 0 := by
  intro I h1 h2
  classical
  rw [X_pow_eq, coeff_monomial_mul]
  split_ifs with hle
  · rw [hg _ ((dg_le_of_le tsub_le_self).trans_lt h1) ?_, mul_zero]
    have := hle 0
    simp only [Finsupp.single_eq_same, Finsupp.coe_tsub, Pi.sub_apply] at this ⊢
    omega
  · rfl

theorem Ord_ik_mul (g : PS m CC) {x : LeafSeriesFractionField m CC} {a : ℤ} {i : ℕ} (hx : Ord x a i) : Ord (ik g * x) a i := by
  obtain ⟨B, g', e, hg⟩ := hx
  refine ⟨B, g * g', by rw [mul_assoc, e, map_mul], fun I h1 h2 => ?_⟩
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hle : x.2 ≤ I := by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx]; exact le_add_self
  rw [hg x.2 ((dg_le_of_le hle).trans_lt h1) (lt_of_le_of_lt (by exact_mod_cast hle 0) h2), mul_zero]

theorem ord_of_le_exponent {x : LeafSeriesFractionField m CC} {a b : ℤ} {i : ℕ} (hx : Ord x a i) (hb : b ≤ a) : Ord x b i := by
  obtain ⟨B, g, e, hg⟩ := hx
  exact ⟨B, g, e, fun I h1 h2 => hg I h1 (by omega)⟩

theorem ord_zpow_mul (b : ℤ) {x : LeafSeriesFractionField m CC} {a : ℤ} {i : ℕ} (hx : Ord x a i) : Ord (sK m CC ^ b * x) (b + a) i := by
  obtain ⟨B, g, e, hg⟩ := hx
  obtain ⟨n, rfl | rfl⟩ := b.eq_nat_or_neg
  · refine ⟨B, X 0 ^ n * g, ?_, fun I h1 h2 => coeff_X_pow_mul_eq_zero_of_lt n hg I h1 (by omega)⟩
    rw [map_mul, ik_X_zero_pow, zpow_natCast, mul_assoc, e]
  · refine ⟨n + B, g, ?_, fun I h1 h2 => hg I h1 (by push_cast at h2; omega)⟩
    rw [zpow_neg, zpow_natCast, pow_add, ← e]
    linear_combination (x * sK m CC ^ B) * inv_mul_cancel₀ (pow_ne_zero n (sK_ne (m := m) (CC := CC)))

theorem ord_zero_fraction (a : ℤ) (i : ℕ) : Ord (0 : LeafSeriesFractionField m CC) a i := ⟨0, 0, by simp, fun _ _ _ => by simp⟩

theorem ord_add_fraction {x y : LeafSeriesFractionField m CC} {a : ℤ} {i : ℕ} (hx : Ord x a i) (hy : Ord y a i) : Ord (x + y) a i := by
  obtain ⟨B, g, e, hg⟩ := hx
  obtain ⟨B', g', e', hg'⟩ := hy
  refine ⟨B + B', X 0 ^ B' * g + X 0 ^ B * g', ?_, fun I h1 h2 => ?_⟩
  · rw [map_add, map_mul, map_mul, ik_X_zero_pow, ik_X_zero_pow, ← e, ← e']; ring
  · push_cast at h2
    rw [map_add, coeff_X_pow_mul_eq_zero_of_lt B' hg I h1 (by omega), coeff_X_pow_mul_eq_zero_of_lt B hg' I h1 (by omega), add_zero]

theorem ord_finset_sum {ι : Type} (s : Finset ι) (F : ι → LeafSeriesFractionField m CC) {a : ℤ} {i : ℕ} (hF : ∀ j ∈ s, Ord (F j) a i) :
    Ord (∑ j ∈ s, F j) a i :=
  Finset.sum_induction F (fun x => Ord x a i) (fun _ _ => ord_add_fraction) (ord_zero_fraction a i) hF

theorem Ord_In {z x : LeafSeriesFractionField m CC} {a b c : ℤ} {i : ℕ} (hz : memZPowMulSeries z b) (hx : Ord x a i) (hc : c ≤ b + a) :
    Ord (x * z) c i := by
  obtain ⟨g, rfl⟩ := hz
  rw [mul_comm, mul_assoc]
  exact ord_of_le_exponent (ord_zpow_mul b (Ord_ik_mul g hx)) hc

theorem memZPowMulSeries_of_le {x : LeafSeriesFractionField m CC} {a b : ℤ} (hx : memZPowMulSeries x a) (hb : b ≤ a) : memZPowMulSeries x b := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := Int.le.dest hb
  exact ⟨X 0 ^ c * g, by rw [map_mul, ik_X_zero_pow, zpow_add₀ sK_ne, zpow_natCast, mul_assoc]⟩

theorem In_ik_zero (g : PS m CC) : memZPowMulSeries (ik g : LeafSeriesFractionField m CC) 0 := ⟨g, by simp⟩

theorem In_zpow (a : ℤ) : memZPowMulSeries (sK m CC ^ a) a := ⟨1, by simp⟩

theorem memZPowMulSeries_inv : memZPowMulSeries (sK m CC)⁻¹ (-1) := ⟨1, by simp⟩

theorem memZPowMulSeries_mul {x y : LeafSeriesFractionField m CC} {a b c : ℤ} (hx : memZPowMulSeries x a) (hy : memZPowMulSeries y b) (hc : c ≤ a + b) :
    memZPowMulSeries (x * y) c := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact memZPowMulSeries_of_le ⟨g * g', by rw [map_mul, zpow_add₀ sK_ne]; ring⟩ hc

theorem memZPowMulSeries_add {x y : LeafSeriesFractionField m CC} {a : ℤ} (hx : memZPowMulSeries x a) (hy : memZPowMulSeries y a) : memZPowMulSeries (x + y) a := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g + g', by rw [map_add, mul_add]⟩

theorem memZPowMulSeries_sub {x y : LeafSeriesFractionField m CC} {a : ℤ} (hx : memZPowMulSeries x a) (hy : memZPowMulSeries y a) : memZPowMulSeries (x - y) a := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g - g', by rw [map_sub, mul_sub]⟩

theorem memZPowMulSeries_sum {ι : Type} (s : Finset ι) (F : ι → LeafSeriesFractionField m CC) {a : ℤ} (hF : ∀ j ∈ s, memZPowMulSeries (F j) a) :
    memZPowMulSeries (∑ j ∈ s, F j) a :=
  Finset.sum_induction F (fun x => memZPowMulSeries x a) (fun _ _ => memZPowMulSeries_add) ⟨0, by simp⟩ hF

theorem EK_sK_zpow (w : Fin (m + 1) → ℤ) (hw : w 0 = 1) (a : ℤ) :
    EulerDerivationFractionField w (sK m CC ^ a) = (a : LeafSeriesFractionField m CC) * sK m CC ^ a := by
  obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
  · rw [zpow_natCast, fractionEuler_sK_pow w hw, Int.cast_natCast]
  · have := pow_ne_zero n (sK_ne (m := m) (CC := CC))
    rw [zpow_neg, zpow_natCast, fractionEuler_inv, fractionEuler_sK_pow w hw, Int.cast_neg, Int.cast_natCast]
    field_simp

end
end AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
