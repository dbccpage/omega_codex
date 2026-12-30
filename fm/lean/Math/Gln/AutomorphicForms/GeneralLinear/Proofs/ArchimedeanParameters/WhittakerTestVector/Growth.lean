import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RamifiedCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.GaugeLastFactor
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Iwasawa.CompactSetEmbedding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTestVectorGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant GeneralLinearForms.Proofs₂.TestFunctionGauge

section ring
variable {R : Type} [CommRing R] {m n : ℕ}
def sq (n : ℕ) (s : Fin m → Rˣ) : Fin n → Rˣ := fun i => if hi : i.val < m then s ⟨i, hi⟩ else 1

theorem up_dg' (hmat : St_mat) (h : m ≤ n) (s : Fin m → Rˣ) : up h (dg s) = dg (sq n s) := by
  apply Units.ext; ext i j
  rw [((hmat R n).up m h _).2.2.2.2 i j, diagonalGL_val₇, diagonalGL_val₇]
  by_cases e : i.val < m ∧ j.val < m
  · rw [dif_pos e]
    by_cases e' : i = j
    · subst e'; simp [sq, e.1]
    · have : (⟨i.val, e.1⟩ : Fin m) ≠ ⟨j.val, e.2⟩ := fun q => e' (Fin.ext (Fin.mk.inj_iff.1 q))
      simp [Matrix.diagonal_apply_ne _ this, Matrix.diagonal_apply_ne _ e']
  · rw [dif_neg e]
    by_cases e' : i = j
    · subst e'
      have : ¬ i.val < m := fun q => e ⟨q, q⟩
      simp [sq, this]
    · simp [e']

theorem rt_sq_castLE (h : m ≤ n) (s : Fin m → Rˣ) (i : Fin m) : rt (sq n s) (Fin.castLE h i) = rt s i := by
  have h2 : (Fin.castLE h i).val < m := i.2
  by_cases hm : i.val + 1 < m
  · have h1 : (Fin.castLE h i).val + 1 < n := lt_of_lt_of_le hm h
    have h3 : (⟨(Fin.castLE h i).val + 1, h1⟩ : Fin n).val < m := hm
    unfold rt sq
    rw [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos hm]
    rfl
  · by_cases h1 : (Fin.castLE h i).val + 1 < n
    · have h3 : ¬ (⟨(Fin.castLE h i).val + 1, h1⟩ : Fin n).val < m := hm
      unfold rt sq
      rw [dif_pos h1, dif_pos h2, dif_neg h3, dif_neg hm]
      rfl
    · unfold rt sq
      rw [dif_neg h1, dif_pos h2, dif_neg hm]
      rfl
end ring

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem gz_le_of_eq_integral_mul (N : ℕ) (M M' : (Ad k)ˣ) (z : Ad k) (hz : IsIntegralAdele₂ z) (he : M'.val = z * M.val) (a : Ad k) : gz N M a ≤ gz N M' a := by
  by_cases h : IsIntegralAdele₂ (M.val * a)
  · have h2 : IsIntegralAdele₂ (M'.val * a) := by rw [he, mul_assoc]; exact isIntegralAdele_mul hz h
    unfold gz; rw [if_pos h, if_pos h2]
  · unfold gz; rw [if_neg h]; exact decayWeight_nonneg₃ _ _ _

theorem key (hb : AdeleComponentProperties k) (h : m ≤ n) (hm : 0 < m) (Mk : (Ad k)ˣ) (hMk : IsIntegralAdele₂ Mk.val) (N : ℕ) (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (p : ℕ) (hp : p < m) (y o : G k m) (s : Fin m → (Ad k)ˣ) (hy : Uni y) (ho : o ∈ BoundedEntriesSet₂ C)
    (hc : m = n → (∀ j, IsIntegralAdele₂ (lastRow₄ (y * dg s * o) j)) ∧ ∀ j, ‖pinf (lastRow₄ (y * dg s * o) j)‖ ≤ R) :
    ∏ i : Fin m with p ≤ i.val ∧ i.val + 1 < n, gz N Mk (rt s i).val ≤
      (1 + m * (R * C)) ^ N * ∏ i : Fin m with p ≤ i.val ∧ i.val < m, gz N Mk (rt s i).val := by
  have h1 : (1 : ℝ) ≤ (1 + m * (R * C)) ^ N := one_le_pow₀ (by
    have : 0 ≤ (m : ℝ) * (R * C) := by positivity
    linarith)
  have nn' : 0 ≤ ∏ i : Fin m with p ≤ i.val ∧ i.val + 1 < n, gz N Mk (rt s i).val := Finset.prod_nonneg fun _ _ => decayWeight_nonneg₃ _ _ _
  by_cases hmn : m = n
  · have lf := last_fac hb hm Mk hMk N R C y o s hy ho (hc hmn).1 (hc hmn).2
    have hset : (Finset.univ.filter fun i : Fin m => p ≤ i.val ∧ i.val < m) =
        insert ⟨m - 1, by omega⟩ (Finset.univ.filter fun i : Fin m => p ≤ i.val ∧ i.val + 1 < n) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      have := i.2
      omega
    rw [hset, Finset.prod_insert (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega)]
    calc _ = (∏ i : Fin m with p ≤ i.val ∧ i.val + 1 < n, gz N Mk (rt s i).val) * 1 := (mul_one _).symm
      _ ≤ (∏ i : Fin m with p ≤ i.val ∧ i.val + 1 < n, gz N Mk (rt s i).val) *
          ((1 + m * (R * C)) ^ N * gz N Mk (rt s ⟨m - 1, by omega⟩).val) := mul_le_mul_of_nonneg_left lf nn'
      _ = _ := by ring
  · have hset : (Finset.univ.filter fun i : Fin m => p ≤ i.val ∧ i.val < m) =
        Finset.univ.filter fun i : Fin m => p ≤ i.val ∧ i.val + 1 < n := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := i.2
      omega
    rw [hset]
    exact le_mul_of_one_le_left nn' h1

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_dif → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_red → MirabolicExpansion.St_co1 → RankinSelbergIntegrals.FourierCoefficientGaugeBound → St_wGa := by
  intro hbas _ hdif hmat _ hred _ hfmG k _ _ _ m n h w M₂ Mc r P C R hm hQ hS hI hL hr hcase
  obtain ⟨D, hD⟩ := hdif k
  have hC1 : 1 ≤ cR k m := (hred k m).1
  obtain ⟨M₀', HG⟩ := norm_coefficient_le_prod_gauge hfmG n (1 : k) D (max (cR k m) ‖pinf (1 : Ad k)‖) one_ne_zero hD
  choose N' B hB HB using HG
  obtain ⟨N₀, hN₀, c1⟩ := (hbas k).den (M₀'⁻¹).val
  have hMk : IsIntegralAdele₂ (natCastIdele k N₀ hN₀ * M₂).val := by
    rw [Units.val_mul, natCastIdele_val]; exact isIntegralAdele_mul (integralAdele_natCast₂ (hbas k) _) hI
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hr 0)
  have hB' : ∀ N, 0 ≤ B N * (‖w‖ + pN (N' N) w) := fun N => mul_nonneg (hB N) (add_nonneg (norm_nonneg _) (smoothSeminorm_nonneg _ _))
  have H1 : ∀ (N p : ℕ) (y o : G k m) (s : Fin m → (Ad k)ˣ), Uni y → o ∈ BoundedEntriesSet₂ (cR k m) → ‖co 1 p w (up h (y * dg s * o))‖ ≤
      B N * (‖w‖ + pN (N' N) w) * ∏ i : Fin m with p ≤ i.val ∧ i.val + 1 < n, gz N (natCastIdele k N₀ hN₀ * M₂) (rt s i).val := by
    intro N p y o s hy ho
    rw [map_mul, map_mul, up_dg' hmat]
    have hy' : Uni (up h y) := ((hmat _ n).z0 _).2.1.2 (((hmat _ n).up m h _).2.2.1 0 (((hmat _ m).z0 _).2.1.1 hy))
    refine (HB N w M₂ p _ _ _ hQ hS hI hL hy' (GeneralLinearForms.Proofs₂.AdelicIwasawaDecomposition₅.blockEmbedding_mem_compactSet (hmat _ n) h o ho)).trans
      (mul_le_mul_of_nonneg_left ?_ (hB' N))
    refine (prod_pad h (fun i => gz N (M₀' * M₂) (rt (sq n s) i).val) (fun j => p ≤ j ∧ j + 1 < n)
      (fun _ => decayWeight_nonneg₃ _ _ _) (fun _ => gauge_gz_le_one _ _ _)).trans ?_
    refine Finset.prod_le_prod₀ (fun _ _ => decayWeight_nonneg₃ _ _ _) fun i _ => ?_
    rw [rt_sq_castLE]
    refine gz_le_of_eq_integral_mul N _ _ _ c1 ?_ _
    rw [Units.val_mul, Units.val_mul, natCastIdele_val, mul_assoc, ← mul_assoc (M₀'⁻¹).val, Units.inv_mul, one_mul]
  have G1 : ∀ p < m, ∀ N, Ga p N (natCastIdele k N₀ hN₀ * M₂) (C * (B N * (‖w‖ + pN (N' N) w)) * (1 + m * (max R 0 * cR k m)) ^ N)
      (cutoffCoefficient h w r P p) := by
    intro p hp N y s o hy ho
    have nnP : 0 ≤ ∏ i : Fin m with p ≤ i.val ∧ i.val < m, gz N (natCastIdele k N₀ hN₀ * M₂) (rt s i).val :=
      Finset.prod_nonneg fun _ _ => decayWeight_nonneg₃ _ _ _
    have nnE : 0 ≤ (1 + m * (max R 0 * cR k m)) ^ N := by
      have : 0 ≤ (m : ℝ) * (max R 0 * cR k m) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (le_max_right _ _) (zero_le_one.trans hC1))
      exact pow_nonneg (by linarith) N
    have nn := mul_nonneg (mul_nonneg (mul_nonneg hC0 (hB' N)) nnE) nnP
    unfold cutoffCoefficient
    split_ifs with hP
    swap
    · rw [norm_zero]; exact nn
    by_cases h0 : r (pinf ∘ lastRow₄ (y * dg s * o)) = 0
    · rw [h0, zero_mul, norm_zero]; exact nn
    have kk := key (hbas k) h hm _ hMk N (max R 0) (cR k m) (le_max_right _ _) (zero_le_one.trans hC1) p hp y o s hy ho
      (fun hmn => ⟨integral_adele_apply_of_cut_of_pos (hbas k) hm Mc (hcase hmn).1 _ ((hcase hmn).2.1 _ hP), fun j =>
        ((norm_le_pi_norm (pinf ∘ lastRow₄ (y * dg s * o)) j).trans ((hcase hmn).2.2 _ h0)).trans (le_max_left _ _)⟩)
    rw [norm_mul]
    calc _ ≤ C * (B N * (‖w‖ + pN (N' N) w) * ∏ i : Fin m with p ≤ i.val ∧ i.val + 1 < n, gz N (natCastIdele k N₀ hN₀ * M₂) (rt s i).val) :=
          mul_le_mul (hr _) (H1 N p y o s hy ho) (norm_nonneg _) hC0
      _ ≤ C * (B N * (‖w‖ + pN (N' N) w) * ((1 + m * (max R 0 * cR k m)) ^ N *
            ∏ i : Fin m with p ≤ i.val ∧ i.val < m, gz N (natCastIdele k N₀ hN₀ * M₂) (rt s i).val)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left kk (hB' N)) hC0
      _ = _ := by ring
  exact ⟨fun p hp N => ⟨_, _, G1 p hp N⟩, _, _, fun N => G1 0 hm N⟩

end GeneralLinearForms.Proofs₂.WhittakerTestVectorGrowth
