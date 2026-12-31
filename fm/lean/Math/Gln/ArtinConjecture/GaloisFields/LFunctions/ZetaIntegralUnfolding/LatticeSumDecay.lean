import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.DecayAtInfinity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaPullback.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open Matrix Complex ArtinSoluble.Z.K Filter Topology
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

section lat
variable {J : Type} [Fintype J] [DecidableEq J]

def gT (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) (l : J → ℂ) : ℂ :=
  α l (Matrix.of H *ᵥ star l) * cexp (-herm (Matrix.of H) l l) *
    (Matrix.of fun i => Matrix.of (A i) *ᵥ star l).det

lemma summable_norm_inv_pow_lattice_coset (Λ : Submodule ℤ (J → ℂ)) [DiscreteTopology Λ] (x : J → ℂ) (m : ℕ)
    (hm : Module.finrank ℤ Λ < m) : Summable fun l : J → ℂ => if l - x ∈ Λ then ‖l‖⁻¹ ^ m else 0 := by
  have hinj : Function.Injective (fun z : Λ => (z : J → ℂ) + x) := fun a b h =>
    Subtype.ext (add_right_cancel h)
  rw [← hinj.summable_iff (f := fun l : J → ℂ => if l - x ∈ Λ then ‖l‖⁻¹ ^ m else 0)]
  · refine (ZLattice.summable_norm_sub_inv_pow Λ m hm (-x)).congr fun z => ?_
    simp only [Function.comp_apply, add_sub_cancel_right, SetLike.coe_mem, if_true, sub_neg_eq_add]
  · intro l hl
    rw [if_neg]
    exact fun h => hl ⟨⟨l - x, h⟩, by simp⟩

lemma one_add_pow_mul_inv_pow_le (k e : ℕ) (hke : k ≤ e) (y : ℝ) (hy : 0 ≤ y) :
    (1 + y) ^ k * y⁻¹ ^ e ≤ 2 ^ k * (y⁻¹ ^ e + y⁻¹ ^ (e - k)) := by
  rcases le_total y 1 with h | h
  · have h1 : (1 + y) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    have h2 : 0 ≤ y⁻¹ ^ (e - k) := by positivity
    have h3 : 0 ≤ (2:ℝ) ^ k * y⁻¹ ^ (e - k) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ y⁻¹ ^ e)]
  · have hy0 : 0 < y := by linarith
    have h1 : (1 + y) ^ k ≤ 2 ^ k * y ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) k
    have h3 : y ^ k * y⁻¹ ^ e = y⁻¹ ^ (e - k) := by
      rw [show e = (e - k) + k by omega, pow_add, inv_pow y k]
      rw [show e - k + k - k = e - k by omega]
      field_simp
    have h2 : 0 ≤ y⁻¹ ^ e := by positivity
    calc (1 + y) ^ k * y⁻¹ ^ e ≤ 2 ^ k * y ^ k * y⁻¹ ^ e := mul_le_mul_of_nonneg_right h1 h2
      _ = 2 ^ k * y⁻¹ ^ (e - k) := by rw [mul_assoc, h3]
      _ ≤ 2 ^ k * (y⁻¹ ^ e + y⁻¹ ^ (e - k)) := by gcongr; linarith

lemma summable_one_add_norm_pow_mul_inv_pow_lattice_coset (Λ : Submodule ℤ (J → ℂ)) [DiscreteTopology Λ] (x : J → ℂ) (k e : ℕ)
    (he : Module.finrank ℤ Λ + k < e) :
    Summable fun l : J → ℂ => if l - x ∈ Λ then (1 + ‖l‖) ^ k * ‖l‖⁻¹ ^ e else 0 := by
  have s1 := summable_norm_inv_pow_lattice_coset Λ x e (by omega)
  have s2 := summable_norm_inv_pow_lattice_coset Λ x (e - k) (by omega)
  refine Summable.of_nonneg_of_le (fun l => by split_ifs <;> positivity) (fun l => ?_)
    ((s1.add s2).mul_left (2 ^ k))
  split_ifs with h
  · exact one_add_pow_mul_inv_pow_le k e (by omega) _ (norm_nonneg _)
  · simp
end lat

section lat2
variable {J : Type} [Fintype J] [DecidableEq J]

lemma exp_le (M : ℕ) (z : ℝ) (hz : 0 < z) : Real.exp (-z) ≤ M.factorial * (z ^ M)⁻¹ := by
  have h := Real.pow_div_factorial_le_exp z hz.le M
  have h2 := inv_anti₀ (by positivity) h
  rw [inv_div] at h2
  rw [Real.exp_neg]
  exact h2.trans (le_of_eq (div_eq_mul_inv _ _))

lemma norm_star_le (y : J → ℂ) : ‖star y‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    rw [Pi.star_apply, norm_star]; exact norm_le_pi_norm y i

lemma main_lat (α : Frac J) (hα : Good α) {CH : Set (J → J → ℂ)} (hCH : CH ⊆ Dom J)
    (hc : IsCompact CH) (B : ℝ) (hB : 0 ≤ B) :
    ∃ p M0 : ℕ, ∀ M, M0 ≤ M → ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ H ∈ CH, ∀ t : ℝ, 0 < t →
      ∀ A : J → J → J → ℂ, (∀ i j m, ‖A i j m‖ ≤ B * (1 + t)) →
      ∑' y : J → ℂ, (if y = 0 then 0 else ‖gT α (t • H) A y‖ₑ) ≤
        ENNReal.ofReal (Cst * (1 + t) ^ p * (t ^ M)⁻¹) := by
  obtain ⟨Λ, hd, hl, n, x, P, hP⟩ := hα
  choose K d hK hb using fun i => ArtinGaloisProofs.ThetaWeightBound.eval_bound (P i)
  obtain ⟨c, hc0, hcb⟩ := ArtinGaloisProofs.ThetaWeightBound.exists_pos hCH hc
  obtain ⟨BH0, hBH0⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  set BH := max BH0 0 with hBHdef
  have hBH : ∀ H ∈ CH, ‖H‖ ≤ BH := fun H hH => (hBH0 H hH).trans (le_max_left _ _)
  have hBH' : 0 ≤ BH := le_max_right _ _
  set KK := ∑ i, K i with hKK
  set dd := ∑ i, d i with hdd
  have hKK0 : 0 ≤ KK := Finset.sum_nonneg fun i _ => hK i
  set cJ := Fintype.card J with hcJ
  set w : (J → ℂ) → ℝ := fun l => ∑ i, if l - x i ∈ Λ then 1 else 0 with hw
  have hw0 : ∀ l, 0 ≤ w l := fun l => Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hαb : ∀ l u, ‖α l u‖ ≤ KK * (1 + ‖u‖ + ‖l‖) ^ dd * w l := by
    intro l u
    rw [hP, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs
    · rw [mul_one]
      have hu := norm_nonneg u
      have hl := norm_nonneg l
      refine (hb i _).trans (mul_le_mul (Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)) ?_
        (by positivity) hKK0)
      refine (pow_le_pow_left₀ (by positivity) ?_ _).trans
        (pow_le_pow_right₀ (by linarith) (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)))
      rw [add_assoc, add_le_add_iff_left]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      cases j with
      | inl a => simpa using (norm_le_pi_norm u a).trans (le_add_of_nonneg_right hl)
      | inr a => simpa using (norm_le_pi_norm l a).trans (le_add_of_nonneg_left hu)
    · simp
  refine ⟨dd + cJ, Module.finrank ℤ Λ + dd + cJ + 1, fun M hM => ?_⟩
  set k := dd + cJ with hk
  set g : (J → ℂ) → ℝ := fun l => ∑ i, if l - x i ∈ Λ then (1 + ‖l‖) ^ k * ‖l‖⁻¹ ^ (2 * M) else 0 with hg
  have hgs : Summable g := summable_sum fun i _ => summable_one_add_norm_pow_mul_inv_pow_lattice_coset Λ (x i) k (2 * M) (by omega)
  have hg0 : ∀ l, 0 ≤ g l := fun l => Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hwg : ∀ l, w l * ((1 + ‖l‖) ^ k * ‖l‖⁻¹ ^ (2 * M)) = g l := by
    intro l; simp only [w, g, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  set Const : ℝ := KK * (1 + cJ * BH) ^ dd * (M.factorial * (c ^ M)⁻¹) * (cJ.factorial * (cJ * B) ^ cJ)
    with hConst
  have hC0 : 0 ≤ Const := by positivity
  refine ⟨Const * ∑' l, g l, mul_nonneg hC0 (tsum_nonneg hg0), fun H hH t ht A hA => ?_⟩
  have hpt : ∀ y : J → ℂ, y ≠ 0 → ‖gT α (t • H) A y‖ ≤ Const * (1 + t) ^ k * (t ^ M)⁻¹ * g y := by
    intro y hy
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    set u := Matrix.of (t • H) *ᵥ star y with hu
    have hun : ‖u‖ ≤ cJ * (t * BH) * ‖y‖ := by
      refine (ArtinGaloisProofs.ThetaWeightBound.norm_of_mulVec_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      have := hBH H hH
      have := norm_star_le y
      gcongr
    have F1 : ‖α y u‖ ≤ KK * ((1 + cJ * BH) * (1 + t) * (1 + ‖y‖)) ^ dd * w y := by
      refine (hαb y u).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ?_ dd) hKK0) (hw0 y))
      · have h1 : 0 ≤ (cJ : ℝ) * BH := by positivity
        nlinarith [mul_nonneg h1 ht.le, mul_nonneg (mul_nonneg h1 ht.le) hy0.le, mul_nonneg h1 hy0.le,
          mul_nonneg ht.le hy0.le]
    have F2 : ‖cexp (-herm (Matrix.of (t • H)) y y)‖ ≤
        M.factorial * (c ^ M)⁻¹ * (t ^ M)⁻¹ * (‖y‖⁻¹) ^ (2 * M) := by
      rw [Complex.norm_exp, ArtinGaloisProofs.ThetaWeightBound.herm_smul_left]
      have hre : (-((t : ℂ) * herm (Matrix.of H) y y)).re = -(t * (herm (Matrix.of H) y y).re) := by
        simp [Complex.mul_re]
      rw [hre]
      have h1 := hcb H hH y
      have hz : 0 < t * (c * ‖y‖ ^ 2) := by positivity
      calc Real.exp (-(t * (herm (Matrix.of H) y y).re)) ≤ Real.exp (-(t * (c * ‖y‖ ^ 2))) := by
            gcongr
        _ ≤ M.factorial * ((t * (c * ‖y‖ ^ 2)) ^ M)⁻¹ := exp_le M _ hz
        _ = M.factorial * (c ^ M)⁻¹ * (t ^ M)⁻¹ * (‖y‖⁻¹) ^ (2 * M) := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_inv, mul_inv, inv_pow, mul_comm 2 M]; ring
    have F3 : ‖(Matrix.of fun i => Matrix.of (A i) *ᵥ star y).det‖ ≤
        cJ.factorial * (cJ * B) ^ cJ * (1 + t) ^ cJ * (1 + ‖y‖) ^ cJ := by
      have hent : ∀ i j, ‖(Matrix.of fun i => Matrix.of (A i) *ᵥ star y) i j‖ ≤ cJ * (B * (1 + t)) * ‖y‖ := by
        intro i j
        rw [Matrix.of_apply]
        refine (norm_le_pi_norm _ j).trans ((ArtinGaloisProofs.ThetaWeightBound.norm_of_mulVec_le _ _).trans ?_)
        have hAi : ‖A i‖ ≤ B * (1 + t) :=
          (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
            (pi_norm_le_iff_of_nonneg (by positivity)).2 fun m => hA i j m
        have := norm_star_le y
        gcongr
      refine (ArtinGaloisProofs.z6pull.norm_det_le _ _ hent).trans ?_
      have : ‖y‖ ≤ 1 + ‖y‖ := by linarith
      calc (cJ.factorial : ℝ) * (cJ * (B * (1 + t)) * ‖y‖) ^ cJ ≤
          cJ.factorial * (cJ * (B * (1 + t)) * (1 + ‖y‖)) ^ cJ := by gcongr
        _ = _ := by rw [mul_pow, mul_pow, mul_pow]; ring
    unfold gT
    rw [norm_mul, norm_mul]
    calc ‖α y u‖ * ‖cexp (-herm (Matrix.of (t • H)) y y)‖ * ‖(Matrix.of fun i => Matrix.of (A i) *ᵥ star y).det‖
        ≤ (KK * ((1 + cJ * BH) * (1 + t) * (1 + ‖y‖)) ^ dd * w y) *
          (M.factorial * (c ^ M)⁻¹ * (t ^ M)⁻¹ * (‖y‖⁻¹) ^ (2 * M)) *
          (cJ.factorial * (cJ * B) ^ cJ * (1 + t) ^ cJ * (1 + ‖y‖) ^ cJ) := by
          gcongr
      _ = Const * (1 + t) ^ k * (t ^ M)⁻¹ * (w y * ((1 + ‖y‖) ^ k * ‖y‖⁻¹ ^ (2 * M))) := by
          rw [hConst, hk, mul_pow, mul_pow, pow_add, pow_add]; ring
      _ = Const * (1 + t) ^ k * (t ^ M)⁻¹ * g y := by rw [hwg]
  have hCt : 0 ≤ Const * (1 + t) ^ k * (t ^ M)⁻¹ := by positivity
  calc ∑' y : J → ℂ, (if y = 0 then 0 else ‖gT α (t • H) A y‖ₑ)
      ≤ ∑' y, ENNReal.ofReal (Const * (1 + t) ^ k * (t ^ M)⁻¹ * g y) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        split_ifs with hy
        · exact bot_le
        · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpt y hy)
    _ = ENNReal.ofReal (∑' y, Const * (1 + t) ^ k * (t ^ M)⁻¹ * g y) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg hCt (hg0 y)) (hgs.mul_left _)).symm
    _ = ENNReal.ofReal ((Const * ∑' l, g l) * (1 + t) ^ k * (t ^ M)⁻¹) := by
        rw [tsum_mul_left]; congr 1; ring
end lat2
end ArtinGaloisProofs.ThetaIntegralUnfolding
