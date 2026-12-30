import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GrowthSpaceSplitting.CoordinateOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplittingStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplitting.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SchwarzLemma.PolynomialValueNorms

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial Matrix
noncomputable section

section Coord
variable {CC : Type} [NontriviallyNormedField CC] {Ψ : Type} [NontriviallyNormedField Ψ]
  [NormedAlgebra CC Ψ] {m r : ℕ}

def spl_Φ (b : Fin m → Fin r → Ψ) (c : Fin m → Ψ) : Fin r → Ψ := ∑ i, c i • b i

theorem spl_Φ_add (b : Fin m → Fin r → Ψ) (c d : Fin m → Ψ) :
    spl_Φ b (c + d) = spl_Φ b c + spl_Φ b d := by
  simp [spl_Φ, add_smul, Finset.sum_add_distrib]

theorem spl_Φ_sub (b : Fin m → Fin r → Ψ) (c d : Fin m → Ψ) :
    spl_Φ b (c - d) = spl_Φ b c - spl_Φ b d := by
  simp [spl_Φ, sub_smul, Finset.sum_sub_distrib]

theorem spl_Φ_smul (b : Fin m → Fin r → Ψ) (a : CC) (c : Fin m → Ψ) :
    spl_Φ b (a • c) = a • spl_Φ b c := by
  simp [spl_Φ, Finset.smul_sum, smul_assoc]

theorem spl_Φ_zero (b : Fin m → Fin r → Ψ) : spl_Φ b 0 = 0 := by
  simp [spl_Φ]

theorem spl_Φ_le (b : Fin m → Fin r → Ψ) (c : Fin m → Ψ) : ‖spl_Φ b c‖ ≤ (∑ i, ‖b i‖) * ‖c‖ := by
  unfold spl_Φ
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm c i) (norm_nonneg _)

theorem spl_E_apply (D : Derivation CC Ψ Ψ) (l : CC) (v : Fin m → Ψ) (i : Fin m) :
    spl_E D l v i = l⁻¹ • D (v i) := rfl
end Coord

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

theorem spl_root_le (P0 : CC[X]) [IsUltrametricDist CC] (hm : P0.Monic) (hc : ∀ k, ‖P0.coeff k‖ ≤ 1)
    (a : CC) (ha : P0.IsRoot a) : ‖a‖ ≤ 1 := by
  by_contra h
  rw [not_le] at h
  have e : P0.eval a = ∑ k ∈ Finset.range P0.natDegree, P0.coeff k * a ^ k + a ^ P0.natDegree := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul]
  have h0 : ∑ k ∈ Finset.range P0.natDegree, P0.coeff k * a ^ k + a ^ P0.natDegree = 0 := by
    rw [← e]; exact ha
  have h1 : a ^ P0.natDegree = -∑ k ∈ Finset.range P0.natDegree, P0.coeff k * a ^ k := by
    linear_combination h0
  rcases Nat.eq_zero_or_pos P0.natDegree with hn | hn
  · rw [hn] at h1; simp at h1
  · have h2 : ‖a ^ P0.natDegree‖ ≤ ‖a‖ ^ (P0.natDegree - 1) := by
      rw [h1, norm_neg]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
      rw [norm_mul, norm_pow]
      refine (mul_le_of_le_one_left (by positivity) (hc k)).trans
        (pow_le_pow_right₀ h.le (by have := Finset.mem_range.1 hk; omega))
    rw [norm_pow] at h2
    have : ‖a‖ ^ (P0.natDegree - 1) < ‖a‖ ^ P0.natDegree := pow_lt_pow_right₀ h (by omega)
    linarith

section Pt
variable (y : Point CC μ0 r)

theorem spl_sh_apply (x : CC) (v : Fin r → y.Ψ) : y.sh x v = y.na v - x • v := by
  simp only [Point.sh, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]

theorem point_nabla_smul (f : y.Ψ) (w : Fin r → y.Ψ) : y.na (f • w) = y.D f • w + f • y.na w := by
  funext i
  simp only [Point.na, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_smul, Derivation.leibniz]
  ring

theorem spl_sh_smul (x : CC) (f : y.Ψ) (w : Fin r → y.Ψ) :
    y.sh x (f • w) = y.D f • w + f • y.sh x w := by
  rw [spl_sh_apply, spl_sh_apply, point_nabla_smul, smul_sub, smul_comm x f w]
  abel

theorem spl_sh_add (x x' : CC) (v : Fin r → y.Ψ) : y.sh (x + x') v = y.sh x v - x' • v := by
  rw [spl_sh_apply, spl_sh_apply, add_smul]
  abel

variable {m : ℕ} (x l : CC) (hl : l ≠ 0) (b : Fin m → Fin r → y.Ψ) (U : Matrix (Fin m) (Fin m) y.Ψ)
  (hsh : ∀ j, y.sh x (b j) = l • ∑ i, U i j • b i) (hb : ∀ v, ‖scaledDerivationAddMulVec y.D l U v‖ ≤ ‖v‖)
include hl hsh

theorem spl_inter (c : Fin m → y.Ψ) : l • spl_Φ b (spl_T y.D l U hb c) = y.sh x (spl_Φ b c) := by
  have h1 : ∀ i, l • (spl_T y.D l U hb c i • b i) =
      y.D (c i) • b i + ∑ j, l • ((U i j * c j) • b i) := by
    intro i
    rw [spl_T_apply, Pi.add_apply, add_smul, smul_add, ← smul_assoc, spl_E_apply, smul_inv_smul₀ hl]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum]
  have h2 : ∀ j, y.sh x (c j • b j) = y.D (c j) • b j + ∑ i, l • ((U i j * c j) • b i) := by
    intro j
    rw [spl_sh_smul, hsh, smul_comm (c j) l, Finset.smul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_comm (c j)]
  unfold spl_Φ
  rw [Finset.smul_sum, map_sum, Finset.sum_congr rfl (fun i _ => h1 i),
    Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_comm]

theorem spl_sub_inter (α : CC) (c : Fin m → y.Ψ) :
    y.sh (x + l * α) (spl_Φ b c) = l • spl_Φ b (AbsoluteGrothendieck.subScalarContinuousLinearMap (spl_T y.D l U hb) α c) := by
  have hS : AbsoluteGrothendieck.subScalarContinuousLinearMap (spl_T y.D l U hb) α c = spl_T y.D l U hb c - α • c := by
    simp [AbsoluteGrothendieck.subScalarContinuousLinearMap, Algebra.algebraMap_eq_smul_one]
  rw [hS, spl_Φ_sub, spl_Φ_smul, smul_sub, spl_inter y x l hl b U hsh hb c, spl_sh_add, mul_smul]

theorem spl_pow_inter (α : CC) (k : ℕ) (c : Fin m → y.Ψ) :
    (y.sh (x + l * α) ^ k) (spl_Φ b c) =
      l ^ k • spl_Φ b (((AbsoluteGrothendieck.subScalarContinuousLinearMap (spl_T y.D l U hb) α) ^ k) c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (y.sh (x + l * α)) k, Module.End.mul_apply, ih, map_smul,
      spl_sub_inter y x l hl b U hsh hb α, smul_smul, ← pow_succ, pow_succ' (AbsoluteGrothendieck.subScalarContinuousLinearMap (spl_T y.D l U hb) α) k,
      ContinuousLinearMap.mul_apply]

theorem spl_slow_gr (α : CC) (ρ q : ℝ) (hρ : ρ ≤ q) (c : Fin m → y.Ψ)
    (hc : c ∈ AbsoluteGrothendieck.limsupGrowthLeSubspace (spl_T y.D l U hb) α ρ) : spl_Φ b c ∈ y.GrowthSpace₂ (x + l * α) (q * ‖l‖) := by
  have hc' : ∀ s : ℝ, ρ < s → ∃ C : ℝ, ∀ n : ℕ,
      ‖((AbsoluteGrothendieck.subScalarContinuousLinearMap (spl_T y.D l U hb) α) ^ n) c‖ ≤ C * s ^ n := hc
  simp only [Point.GrowthSpace₂, Set.mem_setOf_eq]
  intro s hs
  have hlpos : 0 < ‖l‖ := norm_pos_iff.mpr hl
  have hl' : ‖l‖ ≠ 0 := hlpos.ne'
  obtain ⟨C, hC⟩ := hc' (s / ‖l‖) (hρ.trans_lt ((lt_div_iff₀ hlpos).2 hs))
  refine ⟨(∑ i, ‖b i‖) * C, fun k => ?_⟩
  rw [spl_pow_inter y x l hl b U hsh hb α k c, norm_smul, norm_pow]
  calc ‖l‖ ^ k * ‖spl_Φ b (((AbsoluteGrothendieck.subScalarContinuousLinearMap (spl_T y.D l U hb) α) ^ k) c)‖
      ≤ ‖l‖ ^ k * ((∑ i, ‖b i‖) * (C * (s / ‖l‖) ^ k)) := by
        refine mul_le_mul_of_nonneg_left ((spl_Φ_le b _).trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hC k) (Finset.sum_nonneg fun i _ => norm_nonneg _)
    _ = (∑ i, ‖b i‖) * C * s ^ k := by
        rw [div_pow]; field_simp

end Pt

end
end AbsoluteGrothendieck.DifferentialModuleFamily
