import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.RankTwoExtensions.Crystallinity

set_option autoImplicit false

open PadicHodge Filter Topology Polynomial
open scoped TensorProduct Matrix

noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline

variable {p : ℕ} [Fact p.Prime]

theorem conj_mem (s : Γ p) {g : Γ p} (hg : g ∈ (K2 p).fixingSubgroup) : s⁻¹ * g * s ∈ (K2 p).fixingSubgroup := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz =>
    have hz' : z ^ (p ^ 2 - 1) = 1 := hz
    have : g (s z) = s z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _
      (IntermediateField.subset_adjoin _ _ (show (s z) ^ (p ^ 2 - 1) = 1 by rw [← map_pow, hz', map_one]))
    show s⁻¹ (g (s z)) = z
    rw [this]
    exact s.symm_apply_apply z
  | algebraMap q => exact AlgEquiv.commutes _ q
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]

theorem eps_mem (g : Γ p) : (epsL g : Qp p) ∈ K2 p := by
  show algebraMap ℤ_[p] (Qp p) _ ∈ K2 p
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  exact (K2 p).algebraMap_mem _

variable {H : Subgroup (Γ p)} {η μ : Γ p → (Qp p)ˣ} {c : Γ p → Qp p}
  {B B' : Matrix (Fin 2) (Fin 2) (ArtinSoluble.P.BdRScalarExtension p)} {R : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)}

theorem pole_col (hBB : B * B' = 1) (hB' : ∀ i j, B' i j ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) (hI : IsExtensionInPeriodBasis H η c B R)
    {M' : Matrix (Fin 2) (Fin 2) (BdR p)} (hB0 : ∀ i j, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (B i j) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p 0)
    (hM : ∀ i j, M' i j ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p 0) (hBM : B.map (ArtinSoluble.P.DeRhamPeriods₂.cp 1) * M' = 1)
    {T T' : ArtinSoluble.P.BdRScalarExtension p} (hT : T ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) (hTT : T * T' = 1)
    (hgT : ∀ g ∈ H, (μ g : Qp p) • ArtinSoluble.P.DeRhamPeriods₂.ga g T = T) {k : ℤ}
    (hf : ArtinSoluble.P.DeRhamPeriods₂.cp 1 T ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-k)) (hf' : ArtinSoluble.P.DeRhamPeriods₂.cp 1 T' ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p k) :
    ∃ x : Fin 2 → ArtinSoluble.P.BdRScalarExtension p, (∀ i, x i ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) ∧
      (∀ g ∈ H, ((μ g * (η g)⁻¹ : (Qp p)ˣ) : Qp p) •
        ((R g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) *ᵥ fun i => ArtinSoluble.P.DeRhamPeriods₂.ga g (x i)) = x) ∧
      (∀ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-k)) ∧ ∃ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∉ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-k + 1) := by
  have eM : M' = B'.map (ArtinSoluble.P.DeRhamPeriods₂.cp 1) := by
    have h1 : B'.map (ArtinSoluble.P.DeRhamPeriods₂.cp 1) * B.map (ArtinSoluble.P.DeRhamPeriods₂.cp 1) = 1 := by
      rw [← Matrix.map_mul, mul_eq_one_comm.1 hBB, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (left_inv_eq_right_inv h1 hBM).symm
  have hM0 : ∀ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (B' i 0) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p 0 := fun i => by
    have := hM i 0
    rwa [eM] at this
  refine ⟨fun i => B' i 0 * T, fun i => mul_mem (hB' i 0) hT, fun g hg => ?_, fun i => ?_, ?_⟩
  · have e : ∀ i, ((R g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) *ᵥ fun i => ArtinSoluble.P.DeRhamPeriods₂.ga g (B' i 0 * T)) i =
        (η g : Qp p) • (B' i 0 * ArtinSoluble.P.DeRhamPeriods₂.ga g T) := fun i => by
      have e := congrFun (congrFun (R_dual hBB hI hg) i) 0
      simp [Matrix.mul_apply, ExtensionMatrixOfCocycle, Fin.sum_univ_two, -Algebra.TensorProduct.algebraMap_apply] at e
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Algebra.smul_def, -Algebra.TensorProduct.algebraMap_apply]
      linear_combination (ArtinSoluble.P.DeRhamPeriods₂.ga g T) * e
    funext i
    rw [Pi.smul_apply, e, smul_smul, ← Units.val_mul, inv_mul_cancel_right, ← mul_smul_comm, hgT g hg]
  · rw [map_mul]
    simpa using ArtinSoluble.P.DeRhamPeriods₂.fil_mul (hM0 i) hf
  · by_contra hc
    push Not at hc
    have h1 : ∀ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (B' i 0) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p 1 := fun i => by
      have := ArtinSoluble.P.DeRhamPeriods₂.fil_mul (hc i) hf'
      rwa [← map_mul, mul_assoc, hTT, mul_one, show -k + 1 + k = 1 by ring] at this
    have e := congrArg (ArtinSoluble.P.DeRhamPeriods₂.cp 1) (congrFun (congrFun hBB 0) 0)
    rw [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul, Matrix.one_apply_eq, map_one] at e
    have h2 : (1 : BdR p) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p 1 := by
      rw [← e]
      refine add_mem ?_ ?_
      · simpa using ArtinSoluble.P.DeRhamPeriods₂.fil_mul (hB0 0 0) (h1 0)
      · simpa using ArtinSoluble.P.DeRhamPeriods₂.fil_mul (hB0 0 1) (h1 1)
    have h3 := (ArtinSoluble.P.DeRhamPeriods₂.leadingTerm_zero_al (1 : Qp p)).le (by simp) (by simpa using h2)
    omega

theorem pow_fil {x : BdR p} {m : ℤ} (h : x ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p m) (n : ℕ) :
    x ^ n ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p ((n : ℤ) * m) := by
  induction n with
  | zero => simpa using (ArtinSoluble.P.DeRhamPeriods₂.leadingTerm_zero_al (1 : Qp p)).mem
  | succ n ih =>
    rw [pow_succ]
    have := ArtinSoluble.P.DeRhamPeriods₂.fil_mul ih h
    rwa [show ((n + 1 : ℕ) : ℤ) * m = n * m + m by push_cast; ring]

theorem period_pow {ν : Γ p → (Qp p)ˣ} {τ τ' : ArtinSoluble.P.BdRScalarExtension p} (hτ' : τ' ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) (h1 : τ * τ' = 1)
    (hg : ∀ g ∈ H, ArtinSoluble.P.DeRhamPeriods₂.ga g τ = (ν g : Qp p) • τ) {Ω : ℂ_[p]} (hΩ : Ω ≠ 0)
    (hl : ArtinSoluble.P.DeRhamPeriods₂.HasLeadingTerm₂ 1 (ArtinSoluble.P.DeRhamPeriods₂.cp 1 τ) Ω) (k : ℤ) (hk : 0 ≤ k) :
    τ' ^ k.toNat * τ ^ k.toNat = 1 ∧ (∀ g ∈ H, ((ν g ^ k : (Qp p)ˣ) : Qp p) • ArtinSoluble.P.DeRhamPeriods₂.ga g (τ' ^ k.toNat) = τ' ^ k.toNat) ∧
      ArtinSoluble.P.DeRhamPeriods₂.cp 1 (τ' ^ k.toNat) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-k) ∧ ArtinSoluble.P.DeRhamPeriods₂.cp 1 (τ ^ k.toNat) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p k := by
  lift k to ℕ using hk
  simp only [Int.toNat_natCast]
  refine ⟨by rw [← mul_pow, mul_comm τ', h1, one_pow], fun g hgH => ?_, ?_, ?_⟩
  · have e : (ν g : Qp p) • ArtinSoluble.P.DeRhamPeriods₂.ga g τ' = τ' := by
      have h2 := congrArg (ArtinSoluble.P.DeRhamPeriods₂.ga g) h1
      rw [map_mul, map_one, hg g hgH, smul_mul_assoc, ← mul_smul_comm] at h2
      exact (left_inv_eq_right_inv (by rw [mul_comm]; exact h1) h2).symm
    rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow, ← _root_.smul_pow, e]
  · obtain ⟨z, hz, hzl⟩ := hl.inv hΩ
    have : ArtinSoluble.P.DeRhamPeriods₂.cp 1 τ' = z := (left_inv_eq_right_inv hz (by rw [← map_mul, h1, map_one])).symm
    rw [map_pow, this]
    simpa using pow_fil hzl.mem k
  · rw [map_pow]
    simpa using pow_fil hl.mem k

end ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline
