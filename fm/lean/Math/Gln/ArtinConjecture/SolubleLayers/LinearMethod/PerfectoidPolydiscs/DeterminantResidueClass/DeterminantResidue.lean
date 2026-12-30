import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Capelli
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

namespace Res
open CayleyIdentity MvPolynomial

theorem op_coPoly (𝒱 : Weight N) (u v : 𝒱.d) (k l : ℕ) :
    (𝒱.fact (k + 1 - 𝒱.low) : ℂ_[p]) • op (coPoly p 𝒱 u v * genericDet p N ^ l) (CayleyIdentity.ker _ N (N + k + Finset.univ.sup 𝒱.hw + l)) =
      rename Prod.swap ((𝒱.poly u v).map (Int.castRingHom _) * genericDet p N ^ k) := by
  obtain ⟨P, h, e⟩ := exists_coPoly ℂ_[p] 𝒱 u v k
  obtain rfl : P = coPoly p 𝒱 u v := eq_of_eval_eq_on_gl fun g => (h g).trans (eval_coPoly 𝒱 u v g).symm
  rw [op_mul, op_det_pow_ker (pos 𝒱), CayleyIdentity.ker, if_pos (by omega), add_assoc N, Nat.add_sub_cancel_left, e]

theorem norm_gam {m : ℕ} (h : N ≤ m) : ‖(gam N (m - N) : ℂ_[p])⁻¹‖ ≤ (p ^ m) ^ N := by
  rw [gam, Nat.cast_prod, ← Finset.prod_inv_distrib, norm_prod, Finset.pow_eq_prod_const _ N]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
  rw [norm_inv, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]
  simpa using pow_le_pow_right₀ (Nat.one_le_cast (α := ℝ).2 (Fact.out : p.Prime).one_le)
    ((padicValNat_factorial_le p (m - N + i)).trans (show _ ≤ m by have := Finset.mem_range.1 hi; omega))

variable {ι : Type} [Fintype ι]

theorem blocks_eq (f : ι → MvPolynomial (Fin N × Fin N) ℂ_[p]) : blocks f = blk f := rfl

variable (p N ι) in
def res (m : ℕ) : MvPolynomial (ι × Fin N × Fin N) ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p] where
  toFun f := (op f (blk fun _ => CayleyIdentity.ker ℂ_[p] N m)).coeff 0
  map_add' := by simp
  map_smul' := by simp

theorem res_apply (m : ℕ) (f) : res p N ι m f = (op f (blk fun _ => CayleyIdentity.ker ℂ_[p] N m)).coeff 0 := rfl

theorem res_blk (m : ℕ) (g f) : res p N ι m (blk g * f) = (op f (blk fun b => op (g b) (CayleyIdentity.ker ℂ_[p] N m))).coeff 0 := by
  rw [res_apply, mul_comm, op_mul, op_blk]

theorem res_of_lt [Nonempty ι] {m : ℕ} (h : m < N) : res p N ι m = 0 := LinearMap.ext fun f => by
  rw [res_apply, CayleyIdentity.ker, if_neg h.not_ge, ← Pi.zero_def, MultilinearMap.map_zero]; simp

theorem res_monomial {m : ℕ} (h : N ≤ m) (e) : res p N ι m (monomial e 1) = (∏ i, ((e i).factorial : ℂ_[p])) *
    ((gam N (m - N) : ℂ_[p])⁻¹ ^ Fintype.card ι * ((blocks fun _ : ι => genericDet p N) ^ (m - N)).coeff e) := by
  rw [res_apply, op_monomial, CayleyIdentity.ker, if_pos h, dp, MultilinearMap.map_smul_univ]
  simp [blk_apply, blocks, Finset.prod_pow]

theorem isResidue [Nonempty ι] (hN : 0 < N) : IsResidue (blocks fun _ : ι => genericDet p N) (res p N ι) where
  zero := res_of_lt hN
  mul m f := by rw [blocks_eq, res_blk, op_det_ker hN, res_apply]
  der m f := by
    classical
    rintro ⟨b, i⟩
    have h := congrArg (MvPolynomial.coeff 0) (op_X_mul f (blk fun _ => CayleyIdentity.ker ℂ_[p] N m) (b, i))
    rw [CompatibilityTheory.MvPolynomial.coeff_add, CompatibilityTheory.MvPolynomial.coeff_X_mul', if_neg (by simp), zero_add] at h
    rw [res_apply, ← h, X_mul_blk, ← smul_op_pderiv_det_ker, MultilinearMap.map_update_smul, LinearMap.map_smul, CompatibilityTheory.MvPolynomial.coeff_smul, smul_eq_mul,
      blocks_eq, pderiv_block_eq_update, res_blk]
    congr 4; funext c
    by_cases hc : c = b <;> simp [hc, op_det_ker hN]
  bound := ⟨(p ^ N) ^ Fintype.card ι, fun m e => by
    obtain h | h := lt_or_ge m N
    · simp [res_of_lt h]; positivity
    have hd : genericDet p N = (Matrix.mvPolynomialX (Fin N) (Fin N) ℤ).det.map (Int.castRingHom _) := by
      rw [RingHom.map_det]; exact congrArg _ (Matrix.ext fun _ _ => by simp)
    have : ‖((blocks fun _ : ι => genericDet p N) ^ (m - N)).coeff e‖ ≤ 1 := by
      simp only [blocks, hd, ← map_rename, ← _root_.map_prod, ← _root_.map_pow, CompatibilityTheory.MvPolynomial.coeff_map]
      exact IsUltrametricDist.norm_intCast_le_one _ _
    rw [res_monomial h, ← Nat.cast_prod, norm_mul, norm_mul, norm_pow]
    grw [this, norm_gam h, IsUltrametricDist.norm_natCast_le_one]
    exact le_of_eq (by ring)⟩
  vanish := ⟨(blocks fun _ : ι => genericDet p N).totalDegree, fun m e he => by
    obtain h | h := lt_or_ge m N
    · simp [res_of_lt h]
    rw [res_monomial h, CompatibilityTheory.MvPolynomial.coeff_eq_zero_of_totalDegree_lt, mul_zero, mul_zero]
    exact ((totalDegree_pow _ _).trans (by rw [mul_comm]; gcongr; omega)).trans_lt he⟩

end Res

variable (p) in
theorem exists_residue (ι : Type) [Fintype ι] [Nonempty ι] (𝒱 : Weight N) : ∃ res, IsResidue (blocks fun _ : ι => genericDet p N) res ∧
    ∀ (k l : ι → ℕ) (m : ℕ) (u v : ι → 𝒱.d) (e : ι × Fin N × Fin N →₀ ℕ), (∀ b, m = N + k b + Finset.univ.sup 𝒱.hw + l b) →
      (∏ b, (𝒱.fact (k b + 1 - 𝒱.low) : ℂ_[p])) *
        res m ((blocks fun b => coPoly p 𝒱 (u b) (v b) * genericDet p N ^ l b) * MvPolynomial.monomial e 1) =
      (∏ i, ((e i).factorial : ℂ_[p])) *
        (blocks fun b => MvPolynomial.rename Prod.swap ((𝒱.poly (u b) (v b)).map (Int.castRingHom _) * genericDet p N ^ k b)).coeff e := by
  refine ⟨_, Res.isResidue (CayleyIdentity.pos 𝒱), fun k l m u v e h => ?_⟩
  have := fun b => Res.op_coPoly (p := p) 𝒱 (u b) (v b) (k b) (l b)
  simp only [← h] at this
  simp only [← this, Res.blocks_eq]
  rw [Res.res_blk, CayleyIdentity.op_monomial, MultilinearMap.map_smul_univ, CompatibilityTheory.MvPolynomial.coeff_smul, smul_eq_mul, mul_left_comm]

end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
