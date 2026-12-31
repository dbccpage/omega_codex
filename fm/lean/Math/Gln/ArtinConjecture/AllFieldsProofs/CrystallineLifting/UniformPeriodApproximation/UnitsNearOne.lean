import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UniformPeriodApproximation.PeriodRings

open Filter Topology
open scoped TensorProduct Matrix

noncomputable section
namespace ArtinAllFieldsProofs.BoundedSuccessiveApproximation
open PadicHodge PadicHodge.Z PadicHodge.G
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] algB bdRPlusPadicIntAlgebra

theorem S0_G : (S0 p).G = G0 (p := p) := rfl
theorem S0_F : (S0 p).F = FB p ℤ_[p] := rfl
theorem algebraMap_bmaxPlus_eq (a : ℤ_[p]) : algebraMap ℤ_[p] (B0 p) a = W.zB p ℤ_[p] a := rfl
theorem algebraMap_bdRPlus_eq (a : ℤ_[p]) : algebraMap ℤ_[p] (BdRPlus p) a = aD p (algebraMap ℤ_[p] (Ainf p) a) := rfl
theorem ainf_mem_deRhamLattice (k : ℕ) (r : Ainf p) : aD p r ∈ (S0 p).G k 0 := by
  rw [S0_G, mem_G0, eD_aD_eq_rD_iR]
  exact ⟨iR p _ r, 0, by rw [mul_zero, add_zero, zpow_zero, Units.val_one, one_mul]⟩
theorem one_G (k : ℕ) : (1 : BdRPlus p) ∈ (S0 p).G k 0 := map_one (aD p) ▸ ainf_mem_deRhamLattice k 1
theorem G_shift (k : ℕ) (a : ℤ) (n : ℕ) (x : BdRPlus p) :
    (p : BdRPlus p) ^ n * x ∈ (S0 p).G k (n + a) ↔ x ∈ (S0 p).G k a := by
  rw [S0_G, mem_G0, mem_G0, map_mul, map_pow, map_natCast, ← coe_pV_eq_natCast (hD0 (p := p)),
    ← Units.val_pow_eq_pow_val, ← zpow_natCast]
  exact pV_zpow_mul_mem_GD_add_iff _ k a n _
theorem F_mul {a b : ℤ} {x y : B0 p} (hx : x ∈ (S0 p).F a) (hy : y ∈ (S0 p).F b) : x * y ∈ (S0 p).F (a + b) := by
  rw [S0_F] at hx hy ⊢
  exact mul_mem_scaledAmaxLattice hx hy
theorem F_one : (1 : B0 p) ∈ (S0 p).F 0 := by
  rw [S0_F]
  exact map_one (algebraMap (AmaxWithCoefficients p ℤ_[p]) (BmaxPlusWithCoefficients p ℤ_[p])) ▸ algebraMap_mem_FB_zero 1
theorem F_z (a : ℤ_[p]) : algebraMap ℤ_[p] (B0 p) a ∈ (S0 p).F 0 := by
  rw [S0_F, algebraMap_bmaxPlus_eq]
  exact algebraMap_mem_FB_zero _

theorem lin : Lin (R := ℤ_[p]) (S0 p) where
  ι a := by
    rw [algebraMap_bmaxPlus_eq, algebraMap_bdRPlus_eq]
    exact ιp_i _
  φ a := by
    rw [algebraMap_bmaxPlus_eq, ← qB_coe_eq_zB]
    exact mor_q _ _
  Fsmul a r x hx := by simpa [Algebra.smul_def] using F_mul (F_z r) hx
  Gsmul k a r x hx := by
    rw [Algebra.smul_def, algebraMap_bdRPlus_eq]
    simpa using (S0 p).Filtration_mul_mem (ainf_mem_deRhamLattice k _) hx

theorem t_mem_maxLattice_zero : tB p ℤ_[p] ∈ (S0 p).F 0 := by
  rw [S0_F]
  exact algebraMap_mem_FB_zero _
theorem frobenius_t_eq_prime_mul : (S0 p).φ (tB p ℤ_[p]) = p * tB p ℤ_[p] := (hM0 (p := p)).t_phi
theorem t_pow_mem_maxLattice_zero (k : ℕ) : tB p ℤ_[p] ^ k ∈ (S0 p).F 0 := by
  induction k with
  | zero => simpa using F_one
  | succ k ih => simpa [pow_succ] using F_mul ih t_mem_maxLattice_zero

theorem iR_padicInt_surjective : Function.Surjective (iR p ℤ_[p]) := fun r => by
  obtain ⟨I, e, c, h, -⟩ := coord_ex (coef_padicInt₂ (p := p))
  have := coord_fin h (Algebra.linearMap ℤ_[p] ℚ_[p]) Subtype.val_injective
  have := Fintype.ofFinite I
  refine ⟨∑ i, c r i * algebraMap _ _ (e i), h.inj (funext fun j => ?_)⟩
  classical
  simp [← aR_alg, h.lin, h.base, Pi.single_apply]

theorem unit_near {x : BdRPlus p} (hx : x - 1 ∈ (S0 p).G 1 1) : IsUnit x := by
  rw [S0_G, mem_G0] at hx
  obtain ⟨r, d, e⟩ := hx
  obtain ⟨d, rfl⟩ := (eD (p := p)).surjective d
  obtain ⟨r, rfl⟩ := iR_padicInt_surjective r
  have e1 : x - 1 = p * aD p r + xiBdRPlus p * d := (eD (p := p)).injective (by
    rw [map_add, map_mul, map_mul, map_natCast, eD_aD_eq_rD_iR,
      eD_xB_eq_xiD]
    refine e.trans ?_
    rw [pow_one, zpow_one, coe_pV_eq_natCast])
  refine (G.D_unit x).2 fun h0 => ?_
  have e2 := congrArg (thD p) e1
  rw [map_sub, map_add, map_mul, map_mul, map_natCast, map_one, h0, thetaBdR_xi, zero_mul, add_zero, thetaBdR_ainfToBdRPlus] at e2
  have e3 := congrArg norm e2
  rw [zero_sub, norm_neg, norm_one, norm_mul] at e3
  have h1 := mul_le_mul_of_nonneg_left ((mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p r).2) (norm_nonneg (p : ℂ_[p]))
  rw [← e3, mul_one] at h1
  exact absurd (h1.trans_lt norm_p_lt) (lt_irrefl 1)

end ArtinAllFieldsProofs.BoundedSuccessiveApproximation
