import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CoefficientSystem.Defs
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModuleLattice.DominanceNormBound
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel
open scoped Matrix

theorem geom_root (m : ℕ) (hm : m ≠ 0) (e : ℤ) :
    ∑ c : Fin m, (Complex.exp (2 * Real.pi * Complex.I / m) ^ e) ^ (c : ℕ) = if (m : ℤ) ∣ e then (m : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp m hm
  set z := Complex.exp (2 * Real.pi * Complex.I / m) ^ e with hz
  have hzm : z ^ m = 1 := by
    rw [hz, ← zpow_natCast, ← zpow_mul, mul_comm e, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
  rw [Fin.sum_univ_eq_sum_range (fun c => z ^ c)]
  split_ifs with h
  · have : z = 1 := (hζ.zpow_eq_one_iff_dvd e).2 h
    simp [this]
  · have hz1 : z ≠ 1 := fun h1 => h ((hζ.zpow_eq_one_iff_dvd e).1 h1)
    have := geom_sum_mul z m
    rw [hzm, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hz1)

def zm (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

theorem zm_ne_zero (m : ℕ) : zm m ≠ 0 := Complex.exp_ne_zero _

def tt {N : ℕ} (m : ℕ) (κ : Fin N → Fin m) : Fin N → ℂˣ := fun i => Units.mk0 (zm m ^ (κ i : ℕ)) (pow_ne_zero _ (zm_ne_zero m))

theorem pow_zpow_comm (z : ℂ) (c : ℕ) (e : ℤ) : (z ^ c) ^ e = (z ^ e) ^ c := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (z ^ e), ← zpow_mul, mul_comm]

theorem character_inv_mul_character_torsionPoint {N : ℕ} (m : ℕ) (ν a : Fin N → ℤ) (κ : Fin N → Fin m) :
    (UnitaryTraceComparison.Wt.ch a (tt m κ))⁻¹ * UnitaryTraceComparison.Wt.ch ν (tt m κ) = ∏ i, (zm m ^ (ν i - a i)) ^ (κ i : ℕ) := by
  rw [UnitaryTraceComparison.Wt.torusCharacter_apply, UnitaryTraceComparison.Wt.torusCharacter_apply, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [tt, Units.val_mk0]
  rw [← pow_zpow_comm, zpow_sub₀ (pow_ne_zero _ (zm_ne_zero m)), div_eq_mul_inv, mul_comm]

theorem coef_eq {N : ℕ} (m : ℕ) (hm : m ≠ 0) (ν a : Fin N → ℤ) (hb : ∀ i, (ν i - a i).natAbs < m) :
    ((m : ℂ) ^ N)⁻¹ * ∑ κ : Fin N → Fin m, (UnitaryTraceComparison.Wt.ch a (tt m κ))⁻¹ * UnitaryTraceComparison.Wt.ch ν (tt m κ) = if ν = a then 1 else 0 := by
  simp_rw [character_inv_mul_character_torsionPoint]
  rw [← Fintype.prod_sum (fun i (c : Fin m) => (zm m ^ (ν i - a i)) ^ (c : ℕ))]
  simp_rw [zm, geom_root m hm]
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  split_ifs with h
  · subst h
    simp [hm']
  · obtain ⟨i, hi⟩ : ∃ i, ν i ≠ a i := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact h (funext hc)
    have : ¬ (m : ℤ) ∣ ν i - a i := by
      intro hd
      have := Int.natAbs_dvd_natAbs.2 hd
      rw [Int.natAbs_natCast] at this
      have hpos : 0 < (ν i - a i).natAbs := Int.natAbs_pos.2 (sub_ne_zero.2 hi)
      exact absurd (Nat.le_of_dvd hpos this) (not_le.2 (hb i))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg this), mul_zero]

def FiniteTorusWeightedAverage {N d : ℕ} (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (a : Fin N → ℤ) (m : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  ((m : ℂ) ^ N)⁻¹ • ∑ κ : Fin N → Fin m, (UnitaryTraceComparison.Wt.ch a (tt m κ))⁻¹ • ξ (UnitaryTraceComparison.Wt.dg (tt m κ))

theorem weight_mul {N d : ℕ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} {s : Finset (Fin N → ℤ)}
    {A : (Fin N → ℤ) → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ t, ξ (UnitaryTraceComparison.Wt.dg t) = ∑ ν ∈ s, UnitaryTraceComparison.Wt.ch ν t • A ν)
    (ν : Fin N → ℤ) (hν : ν ∈ s) (u : Fin N → ℂˣ) : A ν * ξ (UnitaryTraceComparison.Wt.dg u) = UnitaryTraceComparison.Wt.ch ν u • A ν := by
  ext r c
  have key : ∀ t, ∑ μ ∈ s, UnitaryTraceComparison.Wt.ch μ t • (fun r => (A μ * ξ (UnitaryTraceComparison.Wt.dg u)) r c - UnitaryTraceComparison.Wt.ch μ u * A μ r c) = 0 := by
    intro t
    funext r
    have h1 : (ξ (UnitaryTraceComparison.Wt.dg t) * ξ (UnitaryTraceComparison.Wt.dg u)) r c = ξ (UnitaryTraceComparison.Wt.dg (t * u)) r c := by rw [map_mul, map_mul]
    rw [hA t, hA (t * u)] at h1
    simp only [Finset.sum_mul, smul_mul_assoc, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_mul] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun μ _ => ?_
    ring
  have := congrFun (UnitaryTraceComparison.Wt.torus_characters_linearIndependent s _ key ν hν) r
  simp only [Pi.zero_apply] at this
  rw [Matrix.smul_apply, smul_eq_mul]
  exact sub_eq_zero.1 this

theorem proj_C {N d : ℕ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} {a : Fin N → ℤ} (hξ : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (p : ℕ) (hp : 1 ≤ p) :
    ∃ B : ℕ, ∀ u, FiniteTorusWeightedAverage ξ a (p * B + 1) * ξ (UnitaryTraceComparison.Wt.dg u) = UnitaryTraceComparison.Wt.ch a u • FiniteTorusWeightedAverage ξ a (p * B + 1) := by
  obtain ⟨s, A, hA⟩ := UnitaryTraceComparison.Wt.Alg.torus (show UnitaryTraceComparison.Wt.Alg ξ from hξ.1)
  refine ⟨∑ ν ∈ s, ∑ i, (ν i - a i).natAbs + 1, fun u => ?_⟩
  set m := p * (∑ ν ∈ s, ∑ i, (ν i - a i).natAbs + 1) + 1 with hm
  have hm0 : m ≠ 0 := by omega
  have hb : ∀ ν ∈ s, ∀ i, (ν i - a i).natAbs < m := by
    intro ν hν i
    have h1 : (ν i - a i).natAbs ≤ ∑ i, (ν i - a i).natAbs :=
      Finset.single_le_sum (f := fun i => (ν i - a i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : ∑ i, (ν i - a i).natAbs ≤ ∑ ν ∈ s, ∑ i, (ν i - a i).natAbs :=
      Finset.single_le_sum (f := fun ν => ∑ i, (ν i - a i).natAbs) (fun _ _ => Nat.zero_le _) hν
    have h3 : ∑ ν ∈ s, ∑ i, (ν i - a i).natAbs + 1 ≤ p * (∑ ν ∈ s, ∑ i, (ν i - a i).natAbs + 1) :=
      Nat.le_mul_of_pos_left _ hp
    omega
  have hP : FiniteTorusWeightedAverage ξ a m = ∑ ν ∈ s, (if ν = a then (1 : ℂ) else 0) • A ν := by
    have e1 : FiniteTorusWeightedAverage ξ a m = ∑ ν ∈ s, (((m : ℂ) ^ N)⁻¹ * ∑ κ : Fin N → Fin m,
        (UnitaryTraceComparison.Wt.ch a (tt m κ))⁻¹ * UnitaryTraceComparison.Wt.ch ν (tt m κ)) • A ν := by
      rw [FiniteTorusWeightedAverage]
      simp_rw [hA, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum, Finset.sum_smul]
    rw [e1]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [coef_eq m hm0 ν a (hb ν hν)]
  rw [hP, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [smul_mul_assoc, weight_mul hA ν hν u]
  split_ifs with h
  · subst h
    rw [one_smul, one_smul]
  · simp

section padic
variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_root {y : AutomorphyLiftingStatement.Ql p} {m : ℕ} (hm : m ≠ 0) (h : y ^ m = 1) : ‖y‖ = 1 := by
  have : ‖y‖ ^ m = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).1 this

theorem norm_prime_mul_add_one (B : ℕ) : ‖((p * B + 1 : ℕ) : AutomorphyLiftingStatement.Ql p)‖ = 1 := by
  have hs : ‖((p * B + 1 : ℕ) : AutomorphyLiftingStatement.Ql p) - 1‖ < 1 := by
    push_cast
    rw [add_sub_cancel_right, norm_mul]
    calc ‖(p : AutomorphyLiftingStatement.Ql p)‖ * ‖(B : AutomorphyLiftingStatement.Ql p)‖ ≤ ‖(p : AutomorphyLiftingStatement.Ql p)‖ * 1 :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one _ B) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact DefiniteUnitaryGroup.norm_prime_lt_one₇
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max (((p * B + 1 : ℕ) : AutomorphyLiftingStatement.Ql p) - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le hs.le le_rfl)
  · have := IsUltrametricDist.norm_add_le_max (((p * B + 1 : ℕ) : AutomorphyLiftingStatement.Ql p)) (1 - ((p * B + 1 : ℕ) : AutomorphyLiftingStatement.Ql p))
    rw [add_sub_cancel, norm_one, norm_sub_rev] at this
    rcases le_max_iff.1 this with h | h
    · exact h
    · exact absurd h (not_le.2 hs)

theorem rootOfUnity_pow_eq_one (m : ℕ) (hm : m ≠ 0) : zm m ^ m = 1 := (Complex.isPrimitiveRoot_exp m hm).pow_eq_one

theorem tt_pow {N : ℕ} (m : ℕ) (hm : m ≠ 0) (κ : Fin N → Fin m) : tt m κ ^ m = 1 := by
  funext i
  apply Units.ext
  simp only [tt, Pi.pow_apply, Units.val_pow_eq_pow_val, Units.val_mk0, Pi.one_apply, Units.val_one]
  rw [← pow_mul, mul_comm, pow_mul, rootOfUnity_pow_eq_one m hm, one_pow]

def padicAuxElement (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {N : ℕ} (m : ℕ) (κ : Fin N → Fin m) : GL (Fin N) (AutomorphyLiftingStatement.Ql p) :=
  SymplecticTransfer.dg fun i => Units.map ι.symm.toRingHom.toMonoidHom (tt m κ i)

theorem map_ttp_eq_dg_tt (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {N : ℕ} (m : ℕ) (κ : Fin N → Fin m) :
    Matrix.GeneralLinearGroup.map ι.toRingHom (padicAuxElement ι m κ) = UnitaryTraceComparison.Wt.dg (tt m κ) := by
  apply Units.ext
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, UnitaryTraceComparison.Wt.diagonalGL_val₃]
  simp only [padicAuxElement, SymplecticTransfer.dg, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem norm_ttp_entries_le_one (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {N : ℕ} (m : ℕ) (hm : m ≠ 0) (κ : Fin N → Fin m) (r s : Fin N) :
    ‖(padicAuxElement ι m κ).val r s‖ ≤ 1 ∧ ‖(padicAuxElement ι m κ)⁻¹.val r s‖ ≤ 1 := by
  have hroot : ‖ι.symm (zm m)‖ = 1 := by
    apply norm_root hm
    rw [← map_pow, rootOfUnity_pow_eq_one m hm, map_one]
  constructor
  · simp only [padicAuxElement, SymplecticTransfer.dg, Matrix.diagonal_apply]
    split_ifs
    · simp [tt, hroot]
    · simp
  · show ‖(Matrix.diagonal fun i => ((Units.map ι.symm.toRingHom.toMonoidHom (tt m κ i))⁻¹ : (AutomorphyLiftingStatement.Ql p)ˣ).val) r s‖ ≤ 1
    simp only [Matrix.diagonal_apply]
    split_ifs
    · simp [tt, hroot]
    · simp
end padic

section factor
variable {p : ℕ} [hp : Fact p.Prime]

theorem mu_eq (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {N d : ℕ} (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (X : GL (Fin d) ℂ)
    (h : GL (Fin N) (AutomorphyLiftingStatement.Ql p)) :
    ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι ξ X h = (X.val * ξ (Matrix.GeneralLinearGroup.map ι.toRingHom h) * (X⁻¹ : GL (Fin d) ℂ).val).map ι.symm := by
  ext i j
  rw [ArtinGaloisProofs.CoefficientPlaceEmbedding.mu_apply]
  rfl

theorem mulVec_symm (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    A.map ι.symm *ᵥ (fun r => ι.symm (v r)) = fun r => ι.symm ((A *ᵥ v) r) := by
  funext r
  exact (RingHom.map_mulVec ι.symm.toRingHom A v r).symm

theorem mul_symm (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    A.map ι.symm * B.map ι.symm = (A * B).map ι.symm := by
  ext i j
  exact (RingHom.map_matrix_mul A B i j ι.symm.toRingHom).symm

theorem factor (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {N d : ℕ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} {a : Fin N → ℤ} {X : GL (Fin d) ℂ}
    (hξ : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (hX : ArtinGaloisProofs.CoefficientPlaceEmbedding.WeylLatticeCondition ι ξ a X) :
    ∃ v φ : Fin d → AutomorphyLiftingStatement.Ql p, (∀ r, ‖v r‖ ≤ 1) ∧ (∀ r, ‖φ r‖ ≤ 1) ∧ φ ⬝ᵥ v = 1 ∧
      (∀ b : GL (Fin N) (AutomorphyLiftingStatement.Ql p), b.val.BlockTriangular id →
        ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι ξ X b *ᵥ v = (∏ i, b.val i i ^ a i) • v) ∧
      (∀ g : GL (Fin N) (AutomorphyLiftingStatement.Ql p), (∀ i j, i ≠ j → g.val i j = 0) →
        φ ᵥ* ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι ξ X g = (∏ i, g.val i i ^ a i) • φ) := by
  obtain ⟨v0, hv0, hb0⟩ := hξ.2.2
  have hXX : (X⁻¹ : GL (Fin d) ℂ).val * X.val = 1 := by simp
  have hXX' : X.val * (X⁻¹ : GL (Fin d) ℂ).val = 1 := by simp
  set vc : Fin d → ℂ := X.val *ᵥ v0 with hvc
  have hvc0 : vc ≠ 0 := by
    intro h
    apply hv0
    have : (X⁻¹ : GL (Fin d) ℂ).val *ᵥ vc = v0 := by rw [hvc, Matrix.mulVec_mulVec, hXX, Matrix.one_mulVec]
    rw [← this, h, Matrix.mulVec_zero]
  have eig_c : ∀ bc : GL (Fin N) ℂ, bc.val.BlockTriangular id →
      (X.val * ξ bc * (X⁻¹ : GL (Fin d) ℂ).val) *ᵥ vc = (∏ i, bc.val i i ^ a i) • vc := by
    intro bc hbc
    rw [hvc, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hXX, Matrix.mul_one, ← Matrix.mulVec_mulVec,
      hb0 bc hbc, Matrix.mulVec_smul]
  set V : Fin d → AutomorphyLiftingStatement.Ql p := fun r => ι.symm (vc r) with hV
  have eig_p : ∀ b : GL (Fin N) (AutomorphyLiftingStatement.Ql p), b.val.BlockTriangular id →
      ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι ξ X b *ᵥ V = (∏ i, b.val i i ^ a i) • V := by
    intro b hb
    have hbc : (Matrix.GeneralLinearGroup.map ι.toRingHom b).val.BlockTriangular id := by
      intro i j hij
      rw [Matrix.GeneralLinearGroup.map_apply, hb hij, map_zero]
    rw [mu_eq, hV, mulVec_symm, eig_c _ hbc]
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Matrix.GeneralLinearGroup.map_apply, map_prod, map_zpow₀]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    exact congrArg (· ^ a i) (ι.symm_apply_apply _)
  have hV0 : ∃ r, V r ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not, hV, map_eq_zero_iff _ ι.symm.injective] at hc
    exact hvc0 (funext hc)
  obtain ⟨r1, hr1⟩ := hV0
  have : Nonempty (Fin d) := ⟨r1⟩
  obtain ⟨r0, hr0⟩ := Finite.exists_max (fun r => ‖V r‖)
  have hVr0 : V r0 ≠ 0 := by
    intro h
    have := hr0 r1
    rw [h, norm_zero] at this
    exact hr1 (norm_le_zero_iff.1 this)
  set v : Fin d → AutomorphyLiftingStatement.Ql p := (V r0)⁻¹ • V with hv
  have hvr0 : v r0 = 1 := by simp [hv, hVr0]
  have hvle : ∀ r, ‖v r‖ ≤ 1 := by
    intro r
    simp only [hv, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 hVr0), mul_one]
    exact hr0 r
  obtain ⟨B, hB⟩ := proj_C hξ p hp.out.one_lt.le
  set m := p * B + 1 with hm
  have hm0 : m ≠ 0 := by omega
  set Pt := X.val * FiniteTorusWeightedAverage ξ a m * (X⁻¹ : GL (Fin d) ℂ).val with hPt
  have hdg : ∀ t : Fin N → ℂˣ, ξ (UnitaryTraceComparison.Wt.dg t) *ᵥ v0 = UnitaryTraceComparison.Wt.ch a t • v0 := by
    intro t
    rw [hb0 _ (ArtinGaloisProofs.B3weyl.blockTriangular_diagonal_units t), UnitaryTraceComparison.Wt.torusCharacter_apply]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [UnitaryTraceComparison.Wt.diagonalGL_val₃, Matrix.diagonal_apply_eq]
  have hPc_v : FiniteTorusWeightedAverage ξ a m *ᵥ v0 = v0 := by
    rw [FiniteTorusWeightedAverage, Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec, hdg, smul_smul]
    have : ∀ κ : Fin N → Fin m, (UnitaryTraceComparison.Wt.ch a (tt m κ))⁻¹ * UnitaryTraceComparison.Wt.ch a (tt m κ) = 1 := fun κ =>
      inv_mul_cancel₀ (by rw [UnitaryTraceComparison.Wt.torusCharacter_apply]; exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (Units.ne_zero _))
    simp only [this, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hmN : ((m : ℂ) ^ N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hm0)
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ hmN, one_smul]
  have hPt_v : Pt *ᵥ vc = vc := by
    rw [hPt, hvc, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hXX, Matrix.mul_one, ← Matrix.mulVec_mulVec,
      hPc_v]
  have hPt_mul : ∀ u : Fin N → ℂˣ, Pt * (X.val * ξ (UnitaryTraceComparison.Wt.dg u) * (X⁻¹ : GL (Fin d) ℂ).val) = UnitaryTraceComparison.Wt.ch a u • Pt := by
    intro u
    rw [hPt, show X.val * FiniteTorusWeightedAverage ξ a m * (X⁻¹ : GL (Fin d) ℂ).val * (X.val * ξ (UnitaryTraceComparison.Wt.dg u) * (X⁻¹ : GL (Fin d) ℂ).val) =
      X.val * (FiniteTorusWeightedAverage ξ a m * ((X⁻¹ : GL (Fin d) ℂ).val * X.val) * ξ (UnitaryTraceComparison.Wt.dg u)) * (X⁻¹ : GL (Fin d) ℂ).val by
        simp only [Matrix.mul_assoc], hXX, Matrix.mul_one, hB u, Matrix.mul_smul, Matrix.smul_mul]
  set Pp : Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p) := Pt.map ι.symm with hPp
  have hPp_V : Pp *ᵥ V = V := by rw [hPp, hV, mulVec_symm, hPt_v]
  have hPp_v : Pp *ᵥ v = v := by rw [hv, Matrix.mulVec_smul, hPp_V]
  have hPp_le : ∀ r c, ‖Pp r c‖ ≤ 1 := by
    intro r c
    have e1 : Pt r c = ((m : ℂ) ^ N)⁻¹ * ∑ κ : Fin N → Fin m, (UnitaryTraceComparison.Wt.ch a (tt m κ))⁻¹ *
        (X.val * ξ (UnitaryTraceComparison.Wt.dg (tt m κ)) * (X⁻¹ : GL (Fin d) ℂ).val) r c := by
      rw [hPt, FiniteTorusWeightedAverage, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [hPp, Matrix.map_apply]
    rw [e1, map_mul, map_sum, norm_mul]
    have hn1 : ‖ι.symm ((m : ℂ) ^ N)⁻¹‖ = 1 := by
      rw [map_inv₀, map_pow, map_natCast, norm_inv, norm_pow, hm, norm_prime_mul_add_one, one_pow, inv_one]
    rw [hn1, one_mul]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro κ _
    rw [map_mul, norm_mul]
    have hc1 : ‖ι.symm (UnitaryTraceComparison.Wt.ch a (tt m κ))⁻¹‖ = 1 := by
      apply norm_root hm0
      rw [← map_pow, inv_pow, ← map_pow, tt_pow m hm0 κ, map_one, inv_one, map_one]
    rw [hc1, one_mul]
    have := (hX (padicAuxElement ι m κ) r c).2.1 (norm_ttp_entries_le_one ι m hm0 κ)
    rw [map_ttp_eq_dg_tt] at this
    exact this
  refine ⟨v, fun c => Pp r0 c, hvle, fun c => hPp_le r0 c, ?_, ?_, ?_⟩
  · show ∑ c, Pp r0 c * v c = 1
    have := congrFun hPp_v r0
    rw [hvr0] at this
    rw [← this]
    rfl
  · intro b hb
    rw [hv, Matrix.mulVec_smul, eig_p b hb, smul_comm]
  · intro g hg
    have hgd : g.val = Matrix.diagonal fun i => g.val i i := by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · rw [Matrix.diagonal_apply_ne _ h, hg i j h]
    have hne : ∀ i, g.val i i ≠ 0 := by
      have hdet : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit g)
      rw [hgd, Matrix.det_diagonal] at hdet
      exact fun i => Finset.prod_ne_zero_iff.1 hdet.ne_zero i (Finset.mem_univ i)
    set u : Fin N → ℂˣ := fun i => Units.mk0 (ι (g.val i i)) (by simpa using hne i) with hu
    have hgu : Matrix.GeneralLinearGroup.map ι.toRingHom g = UnitaryTraceComparison.Wt.dg u := by
      apply Units.ext
      ext i j
      rw [Matrix.GeneralLinearGroup.map_apply, UnitaryTraceComparison.Wt.diagonalGL_val₃, hgd]
      by_cases h : i = j
      · subst h; simp [hu]
      · simp [Matrix.diagonal_apply_ne _ h]
    funext c
    have := congrArg (fun M => M r0 c) (congrArg (Matrix.map · ι.symm) (hPt_mul u))
    rw [← mul_symm, ← hPp, ← hgu, ← mu_eq] at this
    rw [Matrix.vecMul, Pi.smul_apply, smul_eq_mul]
    show ∑ r, Pp r0 r * ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι ξ X g r c = _
    rw [← Matrix.mul_apply, this, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, UnitaryTraceComparison.Wt.torusCharacter_apply, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [hu, map_zpow₀]
end factor

section tensor
variable {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ} {R : Type} [CommRing R]

theorem tensor_mulVec (A : ∀ j, Matrix (Fin (d j)) (Fin (d j)) R) (v : ∀ j, Fin (d j) → R) :
    (Matrix.of fun (a b : ∀ j, Fin (d j)) => ∏ j, A j (a j) (b j)) *ᵥ (fun b => ∏ j, v j (b j)) =
      fun a => ∏ j, (A j *ᵥ v j) (a j) := by
  funext a
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Fintype.prod_sum (fun j (c : Fin (d j)) => A j (a j) c * v j c)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib]

theorem tensor_vecMul (A : ∀ j, Matrix (Fin (d j)) (Fin (d j)) R) (v : ∀ j, Fin (d j) → R) :
    (fun (a : ∀ j, Fin (d j)) => ∏ j, v j (a j)) ᵥ* (Matrix.of fun (a b : ∀ j, Fin (d j)) => ∏ j, A j (a j) (b j)) =
      fun b => ∏ j, (v j ᵥ* A j) (b j) := by
  funext b
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  rw [Fintype.prod_sum (fun j (c : Fin (d j)) => v j c * A j c (b j))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib]

theorem tensor_dot (φ v : ∀ j, Fin (d j) → R) :
    (fun (a : ∀ j, Fin (d j)) => ∏ j, φ j (a j)) ⬝ᵥ (fun (a : ∀ j, Fin (d j)) => ∏ j, v j (a j)) = ∏ j, φ j ⬝ᵥ v j := by
  simp only [dotProduct]
  rw [Fintype.prod_sum (fun j (c : Fin (d j)) => φ j c * v j c)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib]
end tensor

section conj
variable {p : ℕ} [hp : Fact p.Prime]

def IsIntegralGL₂ {N : ℕ} (h : GL (Fin N) (AutomorphyLiftingStatement.Ql p)) : Prop := ∀ r s, ‖h.val r s‖ ≤ 1 ∧ ‖(h⁻¹ : GL (Fin N) (AutomorphyLiftingStatement.Ql p)).val r s‖ ≤ 1

theorem mulVec_le {d : ℕ} (A : Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)) (v : Fin d → AutomorphyLiftingStatement.Ql p) (hA : ∀ r s, ‖A r s‖ ≤ 1)
    (hv : ∀ r, ‖v r‖ ≤ 1) (r : Fin d) : ‖(A *ᵥ v) r‖ ≤ 1 := by
  show ‖∑ c, A r c * v c‖ ≤ 1
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro c _
  rw [norm_mul]
  exact mul_le_one₀ (hA r c) (norm_nonneg _) (hv c)

theorem vecMul_le {d : ℕ} (A : Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)) (v : Fin d → AutomorphyLiftingStatement.Ql p) (hA : ∀ r s, ‖A r s‖ ≤ 1)
    (hv : ∀ r, ‖v r‖ ≤ 1) (r : Fin d) : ‖(v ᵥ* A) r‖ ≤ 1 := by
  show ‖∑ c, v c * A c r‖ ≤ 1
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro c _
  rw [norm_mul]
  exact mul_le_one₀ (hv c) (norm_nonneg _) (hA c r)

theorem conj_factor {N d : ℕ} (M : GL (Fin N) (AutomorphyLiftingStatement.Ql p) →* Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p))
    (hM : ∀ h, IsIntegralGL₂ h → ∀ r s, ‖M h r s‖ ≤ 1) (v φ : Fin d → AutomorphyLiftingStatement.Ql p) (hv : ∀ r, ‖v r‖ ≤ 1) (hφ : ∀ r, ‖φ r‖ ≤ 1)
    (hφv : φ ⬝ᵥ v = 1) (E : GL (Fin N) (AutomorphyLiftingStatement.Ql p)) (hE : IsIntegralGL₂ E) :
    (∀ r, ‖(M E *ᵥ v) r‖ ≤ 1) ∧ (∀ r, ‖(φ ᵥ* M E⁻¹) r‖ ≤ 1) ∧ (φ ᵥ* M E⁻¹) ⬝ᵥ (M E *ᵥ v) = 1 ∧
      (∀ b (c : AutomorphyLiftingStatement.Ql p), M b *ᵥ v = c • v → M (E * b * E⁻¹) *ᵥ (M E *ᵥ v) = c • (M E *ᵥ v)) ∧
      (∀ b (c : AutomorphyLiftingStatement.Ql p), φ ᵥ* M b = c • φ → (φ ᵥ* M E⁻¹) ᵥ* M (E * b * E⁻¹) = c • (φ ᵥ* M E⁻¹)) := by
  have hEi : IsIntegralGL₂ E⁻¹ := fun r s => ⟨(hE r s).2, by simpa using (hE r s).1⟩
  have h1 : M E⁻¹ * M E = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  refine ⟨mulVec_le _ _ (hM E hE) hv, vecMul_le _ _ (hM _ hEi) hφ, ?_, ?_, ?_⟩
  · rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h1, Matrix.vecMul_one, hφv]
  · intro b c hb
    rw [map_mul, map_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul]
  · intro b c hb
    rw [map_mul, map_mul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul,
      ← Matrix.vecMul_vecMul, hb, Matrix.smul_vecMul]
end conj

end ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel
