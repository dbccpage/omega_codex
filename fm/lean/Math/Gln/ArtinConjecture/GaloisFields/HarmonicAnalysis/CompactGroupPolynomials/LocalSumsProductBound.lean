import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.ProductBasisSupBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.CompactGroupHaarGrading

def PowerQuarterSeries (D : ℕ) : ℝ := ∑' m : ℕ, (m : ℝ) ^ D * (1 / 4 : ℝ) ^ m

lemma summable_pow_mul_quarter_pow (D : ℕ) : Summable fun m : ℕ => (m : ℝ) ^ D * (1 / 4 : ℝ) ^ m :=
  summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) D (r := 1 / 4) (by norm_num)

def LocalSumConstant (D : ℕ) : ℝ := 4 * 2 ^ D * PowerQuarterSeries D

lemma zero_le_CD (D : ℕ) : 0 ≤ LocalSumConstant D :=
  mul_nonneg (by positivity) (tsum_nonneg fun m => by positivity)

theorem loc_bound {X : Type} (D : ℕ) (q : ℕ) (hq : 2 ≤ q) (d : ℕ) (e : Fin d → X → ℂ) (j : Fin d → ℕ) (L : ℕ)
    (hj : ∀ b, j b ≤ L)
    (hlay : ∀ k x, ∑ b ∈ Finset.univ.filter (j · = k), ‖e b x‖ ^ 2 = (Finset.univ.filter (j · = k)).card)
    (hcnt : ∀ k, ((Finset.univ.filter (j · = k)).card : ℝ) ≤ (k + 1) ^ D)
    (hc0 : ((Finset.univ.filter (j · = 0)).card : ℝ) ≤ 1) (x : X) :
    ∑ b, ‖e b x‖ ^ 2 / ((q : ℝ) ^ j b) ^ 2 ≤ 1 + LocalSumConstant D / (q : ℝ) ^ 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set c : ℕ → ℝ := fun k => ((Finset.univ.filter (j · = k)).card : ℝ) with hc
  have h1 : ∑ b, ‖e b x‖ ^ 2 / ((q : ℝ) ^ j b) ^ 2 = ∑ k ∈ Finset.range (L + 1), c k / ((q : ℝ) ^ k) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (L + 1)) (g := j)
      (fun b _ => Finset.mem_range.2 (Nat.lt_succ_of_le (hj b)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    show _ = ((Finset.univ.filter (j · = k)).card : ℝ) / _
    rw [← hlay k x, Finset.sum_div]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [(Finset.mem_filter.1 hb).2]
  rw [h1, Finset.sum_range_succ']
  have h2 : c 0 / ((q : ℝ) ^ 0) ^ 2 ≤ 1 := by simpa [hc] using hc0
  have hg : ∀ k : ℕ, c (k + 1) / ((q : ℝ) ^ (k + 1)) ^ 2 ≤
      (1 / (q : ℝ) ^ 2) * (4 * 2 ^ D * (((k + 1 : ℕ) : ℝ) ^ D * (1 / 4 : ℝ) ^ (k + 1))) := fun k => by
    have hck : c (k + 1) ≤ ((k : ℝ) + 2) ^ D := by
      have := hcnt (k + 1); push_cast at this
      rw [show (k : ℝ) + 1 + 1 = k + 2 by ring] at this; exact this
    have hk2 : ((k : ℝ) + 2) ^ D ≤ 2 ^ D * ((k : ℝ) + 1) ^ D := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) D
    have hqk : (4 : ℝ) ^ k ≤ ((q : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) k
    have e1 : c (k + 1) / ((q : ℝ) ^ (k + 1)) ^ 2 = c (k + 1) / (((q : ℝ) ^ k) ^ 2 * (q : ℝ) ^ 2) := by
      ring
    rw [e1]
    have hpos : (0 : ℝ) < ((q : ℝ) ^ k) ^ 2 := by positivity
    have hc0' : 0 ≤ c (k + 1) := by positivity
    calc c (k + 1) / (((q : ℝ) ^ k) ^ 2 * (q : ℝ) ^ 2) ≤ c (k + 1) / ((4 : ℝ) ^ k * (q : ℝ) ^ 2) := by
          apply div_le_div_of_nonneg_left hc0' (by positivity)
          exact mul_le_mul_of_nonneg_right hqk (by positivity)
      _ ≤ (2 ^ D * ((k : ℝ) + 1) ^ D) / ((4 : ℝ) ^ k * (q : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (hck.trans hk2) (by positivity)
      _ = _ := by
          rw [one_div_pow]
          push_cast
          field_simp
          ring
  have h3 : ∑ k ∈ Finset.range L, c (k + 1) / ((q : ℝ) ^ (k + 1)) ^ 2 ≤ LocalSumConstant D / (q : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum fun k _ => hg k).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hs := summable_pow_mul_quarter_pow D
    have h4 : ∑ k ∈ Finset.range L, (((k + 1 : ℕ) : ℝ) ^ D * (1 / 4 : ℝ) ^ (k + 1)) ≤
        ∑ m ∈ Finset.range (L + 1), (m : ℝ) ^ D * (1 / 4 : ℝ) ^ m := by
      rw [Finset.sum_range_succ' (fun m : ℕ => (m : ℝ) ^ D * (1 / 4 : ℝ) ^ m)]
      have : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ D * (1 / 4 : ℝ) ^ 0 := by positivity
      linarith
    have h5 := h4.trans (hs.sum_le_tsum _ fun m _ => by positivity)
    calc 1 / (q : ℝ) ^ 2 * (4 * 2 ^ D * ∑ k ∈ Finset.range L, (((k + 1 : ℕ) : ℝ) ^ D * (1 / 4 : ℝ) ^ (k + 1)))
        ≤ 1 / (q : ℝ) ^ 2 * (4 * 2 ^ D * PowerQuarterSeries D) := by
          gcongr
          exact h5
      _ = LocalSumConstant D / (q : ℝ) ^ 2 := by rw [LocalSumConstant]; ring
  linarith

theorem prod_bound (C : ℝ) (hC : 0 ≤ C) (ι : Type) (s : Finset ι) (q : ι → ℕ) (hq : ∀ v, 2 ≤ q v) (T : ℝ)
    (hT : ∑ v ∈ s, 1 / (q v : ℝ) ^ 2 ≤ T) : ∏ v ∈ s, (1 + C / (q v : ℝ) ^ 2) ≤ Real.exp (C * T) := by
  calc ∏ v ∈ s, (1 + C / (q v : ℝ) ^ 2) ≤ ∏ v ∈ s, Real.exp (C / (q v : ℝ) ^ 2) :=
        Finset.prod_le_prod₀ (fun v _ => by positivity) fun v _ => by
          have := Real.add_one_le_exp (C / (q v : ℝ) ^ 2); linarith
    _ = Real.exp (∑ v ∈ s, C / (q v : ℝ) ^ 2) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (C * T) := by
        apply Real.exp_le_exp.2
        have : ∑ v ∈ s, C / (q v : ℝ) ^ 2 = C * ∑ v ∈ s, 1 / (q v : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hT hC

end ArtinGaloisProofs.CompactGroupHaarGrading
