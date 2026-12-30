import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.DivisorPlaces
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k]

theorem denominator_le (Sd : Finset (RamanujanSelberg.Pl k)) (e n r L₀ R : ℕ) (hr : 2 * r ≤ 2 * n + 1) (hrR : r ≤ R) (hL : 0 < L₀)
    (t : ValuationSlice k) (hF2 : ∀ v : (places k).V, ‖(L₀ : v.1.adicCompletion k)‖ ^ (2 * r) ≤ RamanujanSelberg.q v.1 ^ SliceDeterminantExponent Sd e n r t v) :
    (Lzf Sd e n r L₀ t : ℝ) ≤ (L₀ : ℝ) ^ (2 * R) * DivisorPlacesNormProduct (k := k) L₀ R hL * (∏ u ∈ Sd, RamanujanSelberg.q u ^ e) ^ (2 * R ^ 2) *
      max 1 (t.Q * (∏ u ∈ Sd, RamanujanSelberg.q u ^ e) ^ (-((r : ℝ) * (2 * n + 1 - r)))) ^ 2 := by
  set T' := ∏ u ∈ Sd, RamanujanSelberg.q u ^ e with hT'
  have hT1 : 1 ≤ T' := by
    calc (1 : ℝ) = ∏ _u ∈ Sd, (1 : ℝ) := by simp
      _ ≤ T' := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun u _ => one_le_pow₀ (q_one' u)
  have hT0 : 0 < T' := lt_of_lt_of_le one_pos hT1
  set W := t.support ∪ Sd.image vOf with hW
  set f : (places k).V → ℝ := fun v =>
    RamanujanSelberg.q v.1 ^ (2 * (yv' Sd e n r t v + (e : ℤ) * r ^ 2 * cv Sd v)) / ‖(L₀ : v.1.adicCompletion k)‖ ^ (4 * r) with hf
  have hfb : ∀ v, RamanujanSelberg.q v.1 ^ ((SliceDeterminantExponent Sd e n r t v).toNat : ℤ) ≤ f v ∧ 1 ≤ f v := fun v =>
    fac_bound Sd e n r L₀ t v (hF2 v) (l_pos hL v.1) (l_le_one L₀ v.1)
  have hcast : (Lzf Sd e n r L₀ t : ℝ) = (L₀ : ℝ) ^ (2 * r) * ∏ v ∈ t.support, RamanujanSelberg.q v.1 ^ ((SliceDeterminantExponent Sd e n r t v).toNat : ℤ) := by
    unfold Lzf
    push_cast
    congr 1
  have h1 : ∏ v ∈ t.support, RamanujanSelberg.q v.1 ^ ((SliceDeterminantExponent Sd e n r t v).toNat : ℤ) ≤ ∏ v ∈ W, f v := by
    calc ∏ v ∈ t.support, RamanujanSelberg.q v.1 ^ ((SliceDeterminantExponent Sd e n r t v).toNat : ℤ) ≤ ∏ v ∈ t.support, f v :=
          Finset.prod_le_prod₀ (fun v _ => zpow_nonneg (q_pos' _).le _) fun v _ => (hfb v).1
      _ ≤ ∏ v ∈ W, f v := by
          rw [← Finset.prod_sdiff (Finset.subset_union_left : t.support ⊆ W)]
          have h0 : 0 ≤ ∏ v ∈ t.support, f v := Finset.prod_nonneg fun v _ => le_trans zero_le_one (hfb v).2
          nlinarith [Finset.one_le_prod₀ (s := W \ t.support) (f := f) (fun v _ => (hfb v).2)]
  have h2 : ∏ v ∈ W, f v = (t.Q * T' ^ (-((r : ℤ) * ((2 * n + 1 - r : ℕ) : ℤ)))) ^ 2 * T' ^ (2 * r ^ 2) /
      ∏ v ∈ W, ‖(L₀ : v.1.adicCompletion k)‖ ^ (4 * r) := by
    rw [hf, Finset.prod_div_distrib]
    congr 1
    have e1 : ∀ v ∈ W, RamanujanSelberg.q v.1 ^ (2 * (yv' Sd e n r t v + (e : ℤ) * r ^ 2 * cv Sd v)) =
        (RamanujanSelberg.q v.1 ^ yv' Sd e n r t v) ^ 2 * RamanujanSelberg.q v.1 ^ ((2 : ℤ) * ((e : ℤ) * r ^ 2 * cv Sd v)) := by
      intro v _
      rw [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (q_pos' v.1).ne']
      congr 1; push_cast; ring
    rw [Finset.prod_congr rfl e1, Finset.prod_mul_distrib, Finset.prod_pow,
      prod_y Sd e n r t W Finset.subset_union_left Finset.subset_union_right,
      prod_e Sd e r W Finset.subset_union_right]
  have hlW := prod_l hL r R hrR W
  have hlpos : 0 < ∏ v ∈ W, ‖(L₀ : v.1.adicCompletion k)‖ ^ (4 * r) := Finset.prod_pos fun v _ => pow_pos (l_pos hL v.1) _
  set Q' := t.Q * T' ^ (-((r : ℤ) * ((2 * n + 1 - r : ℕ) : ℤ))) with hQ'
  have hQr : t.Q * T' ^ (-((r : ℝ) * (2 * n + 1 - r))) = Q' := by
    rw [hQ', ← Real.rpow_intCast]
    congr 2
    push_cast
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  rw [hQr, hcast]
  have hKL0 : 0 ≤ DivisorPlacesNormProduct (k := k) L₀ R hL := le_trans (inv_nonneg.2 hlpos.le) hlW
  have hL1 : (1 : ℝ) ≤ L₀ := by exact_mod_cast hL
  have hA : (L₀ : ℝ) ^ (2 * r) ≤ (L₀ : ℝ) ^ (2 * R) := pow_le_pow_right₀ hL1 (by omega)
  have hB : T' ^ (2 * r ^ 2) ≤ T' ^ (2 * R ^ 2) := pow_le_pow_right₀ hT1 (by nlinarith)
  have htQ : 0 < t.Q := by
    unfold ValuationSlice.Q Finsupp.prod
    exact Finset.prod_pos fun v _ => zpow_pos (q_pos' _) _
  have hQ0 : 0 ≤ Q' := (mul_pos htQ (zpow_pos hT0 _)).le
  have hC : Q' ^ 2 ≤ max 1 Q' ^ 2 := pow_le_pow_left₀ hQ0 (le_max_right _ _) 2
  have hP0 : 0 ≤ ∏ v ∈ t.support, RamanujanSelberg.q v.1 ^ ((SliceDeterminantExponent Sd e n r t v).toNat : ℤ) :=
    Finset.prod_nonneg fun v _ => zpow_nonneg (q_pos' _).le _
  have hL0 : (0 : ℝ) ≤ (L₀ : ℝ) ^ (2 * r) := pow_nonneg (Nat.cast_nonneg _) _
  calc (L₀ : ℝ) ^ (2 * r) * ∏ v ∈ t.support, RamanujanSelberg.q v.1 ^ ((SliceDeterminantExponent Sd e n r t v).toNat : ℤ)
      ≤ (L₀ : ℝ) ^ (2 * r) * (Q' ^ 2 * T' ^ (2 * r ^ 2) / ∏ v ∈ W, ‖(L₀ : v.1.adicCompletion k)‖ ^ (4 * r)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2.le) hL0
    _ = (L₀ : ℝ) ^ (2 * r) * (Q' ^ 2 * T' ^ (2 * r ^ 2)) * (∏ v ∈ W, ‖(L₀ : v.1.adicCompletion k)‖ ^ (4 * r))⁻¹ := by
        rw [div_eq_mul_inv]; ring
    _ ≤ (L₀ : ℝ) ^ (2 * R) * (max 1 Q' ^ 2 * T' ^ (2 * R ^ 2)) * DivisorPlacesNormProduct (k := k) L₀ R hL :=
        mul_le_mul (mul_le_mul hA (mul_le_mul hC hB (pow_nonneg hT0.le _) (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (pow_nonneg hT0.le _)) (pow_nonneg (Nat.cast_nonneg _) _)) hlW
          (inv_nonneg.2 hlpos.le) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (mul_nonneg (sq_nonneg _) (pow_nonneg hT0.le _)))
    _ = _ := by ring

end ArtinGaloisProofs.SliceLevelBound
