import Mathlib.Algebra.DualNumber
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.SetTheory.Cardinal.Finite
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LangTheoremOverTilt
import Mathlib.LinearAlgebra.Matrix.Block
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLattices
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.FilteredComplement
section

open DualNumber TrivSqZeroExt
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.DualNumberCoordinates
variable {m n : ℕ} {K : Type} [Field K]
theorem ext_mv {a b : ℕ} {R : Type} [CommRing R] {M N : Matrix (Fin a) (Fin b) R} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)
theorem inl_single {b : ℕ} (j : Fin b) (x : K) : (fun k => (inl ((Pi.single j x : Fin b → K) k) : K[ε])) = Pi.single j (inl x) := by
  funext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]
theorem ext_inl {a b : ℕ} {M N : Matrix (Fin a) (Fin b) K[ε]}
    (h : ∀ v : Fin b → K, M *ᵥ (fun k => inl (v k)) = N *ᵥ (fun k => inl (v k))) : M = N := by
  refine Matrix.ext fun i j => ?_
  have := congrFun (h (Pi.single j 1)) i
  simpa [inl_single, Matrix.mulVec_single] using this
theorem fst_mv {a b : ℕ} (M : Matrix (Fin a) (Fin b) K[ε]) (w : Fin b → K[ε]) (i : Fin a) :
    fst ((M *ᵥ w) i) = (M.map fst *ᵥ fun k => fst (w k)) i := by
  simp [Matrix.mulVec, dotProduct, fst_sum]
theorem snd_mv {a b : ℕ} (M : Matrix (Fin a) (Fin b) K[ε]) (v : Fin b → K) (i : Fin a) :
    snd ((M *ᵥ fun k => inl (v k)) i) = (M.map snd *ᵥ v) i := by
  simp [Matrix.mulVec, dotProduct, snd_sum]
theorem mv_inr {a b : ℕ} (M : Matrix (Fin a) (Fin b) K[ε]) (v : Fin b → K) :
    M *ᵥ (fun k => (inr (v k) : K[ε])) = fun i => inr ((M.map fst *ᵥ v) i) := by
  funext i
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [Matrix.mulVec, dotProduct, fst_sum]
  · simp [Matrix.mulVec, dotProduct, snd_sum, mul_comm]
variable (e : (Fin m → K) ≃ₗ[K] (Fin n → K[ε]))
def mP_m : Matrix (Fin n) (Fin m) K[ε] := Matrix.of fun i j => e (Pi.single j 1) i
def dualOneCoordMatrix : Matrix (Fin m) (Fin n) K := Matrix.of fun i j => e.symm (Pi.single j 1) i
def dualEpsCoordMatrix : Matrix (Fin m) (Fin n) K := Matrix.of fun i j => e.symm (Pi.single j ε) i
theorem e_eq (v : Fin m → K) : e v = mP_m e *ᵥ fun k => inl (v k) := by
  have : e.toLinearMap = (Matrix.toLin' (mP_m e)).restrictScalars K ∘ₗ
      { toFun := fun v k => (inl (v k) : K[ε]), map_add' := fun x y => by funext k; simp,
        map_smul' := fun c x => by funext k; show (inl (c * x k) : K[ε]) = c • (inl (x k) : K[ε]); rw [← smul_eq_mul, inl_smul] } := by
    refine LinearMap.pi_ext fun j x => ?_
    funext i
    have h1 : Pi.single j x = x • (Pi.single j 1 : Fin m → K) := by
      funext k; by_cases h : k = j
      · subst h; simp
      · simp [h]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.coe_restrictScalars, Matrix.toLin'_apply, inl_single, Matrix.mulVec_single]
    rw [h1, map_smul, Pi.smul_apply]
    exact (Algebra.smul_def (A := K[ε]) x _).trans (mul_comm _ _)
  exact congrFun (congrArg DFunLike.coe this) v
theorem fst_e (v : Fin m → K) (i : Fin n) : fst (e v i) = ((mP_m e).map fst *ᵥ v) i := by
  rw [e_eq, fst_mv]; simp
theorem snd_e (v : Fin m → K) (i : Fin n) : snd (e v i) = ((mP_m e).map snd *ᵥ v) i := by
  rw [e_eq, snd_mv]
theorem map_fst_mul_dualOneCoordMatrix : (mP_m e).map fst * dualOneCoordMatrix e = 1 := by
  ext i j
  have := fst_e e (e.symm (Pi.single j 1)) i
  rw [LinearEquiv.apply_symm_apply] at this
  rw [Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp only [Pi.single_eq_same, fst_one, if_true] at this ⊢; exact this.symm
  · simp only [Pi.single_eq_of_ne h, fst_zero, if_neg h] at this ⊢; exact this.symm
theorem map_fst_mul_dualEpsCoordMatrix : (mP_m e).map fst * dualEpsCoordMatrix e = 0 := by
  ext i j
  have := fst_e e (e.symm (Pi.single j ε)) i
  rw [LinearEquiv.apply_symm_apply] at this
  by_cases h : i = j
  · subst h; simp only [Pi.single_eq_same, fst_eps] at this; exact this.symm
  · simp only [Pi.single_eq_of_ne h, fst_zero] at this; exact this.symm
theorem map_snd_mul_dualEpsCoordMatrix : (mP_m e).map snd * dualEpsCoordMatrix e = 1 := by
  ext i j
  have := snd_e e (e.symm (Pi.single j ε)) i
  rw [LinearEquiv.apply_symm_apply] at this
  rw [Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp only [Pi.single_eq_same, snd_eps, if_true] at this ⊢; exact this.symm
  · simp only [Pi.single_eq_of_ne h, snd_zero, if_neg h] at this ⊢; exact this.symm
theorem map_snd_mul_dualOneCoordMatrix : (mP_m e).map snd * dualOneCoordMatrix e = 0 := by
  ext i j
  have := snd_e e (e.symm (Pi.single j 1)) i
  rw [LinearEquiv.apply_symm_apply] at this
  by_cases h : i = j
  · subst h; simp only [Pi.single_eq_same, snd_one] at this; exact this.symm
  · simp only [Pi.single_eq_of_ne h, snd_zero] at this; exact this.symm
theorem mul_dualOneCoordMatrix_map_inl : mP_m e * (dualOneCoordMatrix e).map (inl (M := K)) = 1 := by
  refine Matrix.ext fun i j => ?_
  have := congrFun (e_eq e (e.symm (Pi.single j 1))) i
  rw [LinearEquiv.apply_symm_apply] at this
  have h2 : (1 : Matrix (Fin n) (Fin n) K[ε]) i j = (Pi.single j (1 : K[ε]) : Fin n → K[ε]) i := by
    by_cases h : i = j
    · subst h; simp
    · simp [h, Matrix.one_apply_ne h]
  rw [h2, this]
  rfl
omit e in
theorem m_eq [Finite K] (e : (Fin m → K) ≃ₗ[K] (Fin n → K[ε])) : m = n + n := by
  have := Nat.card_congr e.toEquiv
  rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Nat.card_eq_fintype_card (α := Fin n),
    Fintype.card_fin, Fintype.card_fin, show Nat.card K[ε] = Nat.card (K × K) from Nat.card_congr (Equiv.refl _),
    Nat.card_prod, ← pow_two, ← pow_mul] at this
  have := Nat.pow_right_injective (by have := Fintype.ofFinite K; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card) this
  omega
theorem dualOneCoord_mul_fst_add_dualEpsCoord_mul_snd [Finite K] : dualOneCoordMatrix e * (mP_m e).map fst + dualEpsCoordMatrix e * (mP_m e).map snd = 1 := by
  obtain ⟨q⟩ : Nonempty (Fin m ≃ Fin n ⊕ Fin n) := ⟨(finCongr (m_eq e)).trans finSumFinEquiv.symm⟩
  have := (Matrix.fromCols_mul_fromRows_eq_one_comm q (dualOneCoordMatrix e) (dualEpsCoordMatrix e) ((mP_m e).map fst) ((mP_m e).map snd)).2 (by
    rw [Matrix.fromRows_mul_fromCols, map_fst_mul_dualOneCoordMatrix, map_fst_mul_dualEpsCoordMatrix, map_snd_mul_dualOneCoordMatrix, map_snd_mul_dualEpsCoordMatrix, Matrix.fromBlocks_one])
  rwa [Matrix.fromCols_mul_fromRows] at this
theorem apply_dualEpsCoordMatrix_mulVec (v : Fin n → K) : e (dualEpsCoordMatrix e *ᵥ v) = fun i => inr (v i) := by
  funext i
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_e, Matrix.mulVec_mulVec, map_fst_mul_dualEpsCoordMatrix]; simp
  · rw [snd_e, Matrix.mulVec_mulVec, map_snd_mul_dualEpsCoordMatrix]; simp
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.DualNumberCoordinates
end
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems DualNumber TrivSqZeroExt
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.DualNumberCoordinates
variable {p : ℕ} [Fact p.Prime] {m n : ℕ} {K : Type} [Field K]
  {σ : Γ p → GL (Fin m) K} {ρ : Γ p → GL (Fin n) K[ε]} (e : (Fin m → K) ≃ₗ[K] (Fin n → K[ε]))
section
variable (hS : ∀ g v, e ((σ g).val *ᵥ v) = (ρ g).val *ᵥ e v)
include hS
abbrev dualNumberResidualRep (ρ : Γ p → GL (Fin n) K[ε]) : Γ p → GL (Fin n) K :=
  fun g => Matrix.GeneralLinearGroup.map (fstHom K K K).toRingHom (ρ g)
theorem hP0_m (g : Γ p) : (dualNumberResidualRep ρ g).val * (mP_m e).map fst = (mP_m e).map fst * (σ g).val := by
  refine ext_mv fun v => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext i
  rw [← fst_e, hS, fst_mv]
  congr 1
  funext k
  rw [fst_e]
theorem mul_mR_m_eq_mR_m_mul_rho0 (g : Γ p) : (σ g).val * dualEpsCoordMatrix e = dualEpsCoordMatrix e * (dualNumberResidualRep ρ g).val := by
  refine ext_mv fun v => e.injective ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hS, apply_dualEpsCoordMatrix_mulVec, apply_dualEpsCoordMatrix_mulVec, mv_inr]
  rfl
theorem coordMatrix_mul_rep_map_inl (g : Γ p) : mP_m e * (σ g).val.map (inl (M := K)) = (ρ g).val * mP_m e := by
  refine ext_inl fun v => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← e_eq, ← hS, e_eq]
  congr 1
  funext k
  exact (RingHom.map_mulVec (inlHom K K) (σ g).val v k).symm
end
section
variable {R : Type} [CommRing R] {a b c d : ℕ}
theorem dual_matrix_mul {x y : Matrix (Fin a) (Fin b) K[ε]} {z w : Matrix (Fin b) (Fin c) K[ε]} :
    (x + (ε : K[ε]) • y) * (z + (ε : K[ε]) • w) = x * z + (ε : K[ε]) • (x * w + y * z) := by
  have sm : ∀ {a b c : ℕ} (r : K[ε]) (M : Matrix (Fin a) (Fin b) K[ε]) (N : Matrix (Fin b) (Fin c) K[ε]),
      (r • M) * N = r • (M * N) := fun r M N => Matrix.smul_mul r M N
  have ms : ∀ {a b c : ℕ} (M : Matrix (Fin a) (Fin b) K[ε]) (r : K[ε]) (N : Matrix (Fin b) (Fin c) K[ε]),
      M * (r • N) = r • (M * N) := fun M r N => Matrix.mul_smul M r N
  have sa : ∀ {a b : ℕ} (r : K[ε]) (M N : Matrix (Fin a) (Fin b) K[ε]), r • (M + N) = r • M + r • N :=
    fun r M N => smul_add r M N
  have ss : ∀ {a b : ℕ} (r s : K[ε]) (M : Matrix (Fin a) (Fin b) K[ε]), r • s • M = (r * s) • M :=
    fun r s M => smul_smul r s M
  have zs : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) K[ε]), (0 : K[ε]) • M = 0 := fun M => zero_smul K[ε] M
  simp only [Matrix.add_mul, Matrix.mul_add, sm, ms, ss, eps_mul_eps, zs,
    add_zero, sa]
  abel
theorem mul_smul_one_sub_mul_eq_smul (z t : R) {ac : Matrix (Fin a) (Fin b) R} {YA Rm Em W' : Matrix (Fin b) (Fin b) R}
    {Y2 : Matrix (Fin a) (Fin a) R} {Vm W3 : Matrix (Fin a) (Fin b) R}
    (h1 : ac * YA = Y2 * (Vm + z • W3)) (h2 : Rm * YA = YA * (Em + z • W')) (h3 : Vm * Em = t • Vm) :
    (ac * (t • 1 - Rm)) * YA = z • (t • (Y2 * W3) - Y2 * W3 * Em - ac * YA * W') := by
  have h4 : ac * (Rm * YA) = ac * YA * Em + z • (ac * YA * W') := by
    rw [h2]; simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
  have h5 : ac * YA * Em = t • (Y2 * Vm) + z • (Y2 * (W3 * Em)) := by
    rw [h1]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, h3]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc ac Rm YA, h4,
    h5, h1]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc, smul_add, smul_sub, smul_smul, mul_comm t z]
  abel
end
theorem matrix_eq_fst_snd_decomposition : mP_m e = ((mP_m e).map fst).map (inl (M := K)) + (ε : K[ε]) • ((mP_m e).map snd).map (inl (M := K)) := by
  refine Matrix.ext fun i j => TrivSqZeroExt.ext ?_ ?_ <;> simp
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.DualNumberCoordinates
end
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.DualNumberCoordinates
variable {a b c m n : ℕ}
section
variable {A : Type} [CommRing A] {μ : Fin a → ℕ} {ν : Fin b → ℕ} {κ : Fin c → ℕ}
  {U : Matrix (Fin a) (Fin b) A} {V : Matrix (Fin b) (Fin c) A}
theorem fil_mul (hU : Fil μ ν U) (hV : Fil ν κ V) : Fil μ κ (U * V) := fun i j h => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases e : μ i < ν k
  · rw [hU i k e, zero_mul]
  · rw [hV k j (by omega), mul_zero]
theorem phi_mul (p : ℕ) (hU : Fil μ ν U) (hV : Fil ν κ V) :
    weightScaledMatrix p μ κ (U * V) = weightScaledMatrix p μ ν U * weightScaledMatrix p ν κ V := by
  ext i j
  simp only [weightScaledMatrix, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases e : μ i < ν k
  · simp [hU i k e]
  by_cases e' : ν k < κ j
  · simp [hV k j e']
  rw [show μ i - κ j = (μ i - ν k) + (ν k - κ j) by omega, pow_add]; ring
theorem unit_of_phi {p : ℕ} {T : Matrix (Fin a) (Fin a) A} (hT : Fil μ μ T) (e : weightScaledMatrix p μ μ T = 1) : IsUnit T := by
  have h1 : T.BlockTriangular (OrderDual.toDual ∘ μ) := fun i j h => hT i j h
  have h2 : (1 : Matrix (Fin a) (Fin a) A).BlockTriangular (OrderDual.toDual ∘ μ) := Matrix.blockTriangular_one
  rw [Matrix.isUnit_iff_isUnit_det, h1.det]
  have := h2.det
  rw [Matrix.det_one] at this
  convert isUnit_one
  rw [this]
  refine Finset.prod_congr rfl fun x _ => congrArg _ (Matrix.ext fun i j => ?_)
  have e1 : μ i.1 = μ j.1 := i.2.trans j.2.symm
  have := congrFun (congrFun e i.1) j.1
  simp only [weightScaledMatrix, Matrix.of_apply, e1, Nat.sub_self, pow_zero, one_mul] at this
  exact this
end
variable {K : Type} [Field K]
theorem left_inv {M : Matrix (Fin a) (Fin b) K} (h : ∀ v, M *ᵥ v = 0 → v = 0) : ∃ L : Matrix (Fin b) (Fin a) K, L * M = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' M)
    (LinearMap.ker_eq_bot'.2 fun v hv => h v (by simpa using hv))
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have := congrArg LinearMap.toMatrix' hg
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
theorem right_inv {M : Matrix (Fin a) (Fin b) K} (h : ∀ N : Matrix (Fin a) (Fin a) K, N * M = 0 → N = 0) :
    ∃ t : Matrix (Fin b) (Fin a) K, M * t = 1 := by
  obtain ⟨L, hL⟩ := left_inv (M := Mᵀ) fun v hv => by
    have := h (Matrix.of fun _ j => v j) (Matrix.ext fun i j => by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using congrFun hv j)
    exact funext fun j => congrFun (congrFun this j) j
  exact ⟨Lᵀ, by simpa using congrArg Matrix.transpose hL⟩
theorem gr_left {p : ℕ} (h0 : (p : K) = 0) {μ : Fin a → ℕ} {ν : Fin b → ℕ} {U : Matrix (Fin a) (Fin b) K}
    (hU : Fil μ ν U) {L : Matrix (Fin b) (Fin a) K} (hL : L * weightScaledMatrix p μ ν U = 1) :
    ∃ L0 : Matrix (Fin b) (Fin a) K, Fil ν μ L0 ∧ weightScaledMatrix p ν μ L0 = L0 ∧ L0 * weightScaledMatrix p μ ν U = 1 := by
  have z : ∀ k j, μ k ≠ ν j → weightScaledMatrix p μ ν U k j = 0 := fun k j e => by
    by_cases e' : μ k < ν j
    · simp [weightScaledMatrix, hU k j e']
    · simp [weightScaledMatrix, h0, zero_pow (show μ k - ν j ≠ 0 by omega)]
  refine ⟨Matrix.of fun i k => if ν i = μ k then L i k else 0, fun i k e => if_neg e.ne, ?_, ?_⟩
  · ext i k
    by_cases e : ν i = μ k <;> simp [weightScaledMatrix, e]
  · ext i j
    by_cases e : ν i = ν j
    · rw [← hL]
      simp only [Matrix.mul_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases e' : ν i = μ k
      · rw [if_pos e']
      · rw [z k j (by omega), mul_zero, mul_zero]
    · rw [Matrix.one_apply_ne fun e' => e (by rw [e']), Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases e' : ν i = μ k
      · rw [z k j (by omega), mul_zero]
      · simp [e']
theorem factor (hm : m = n + n) {G L : Matrix (Fin n) (Fin m) K} {F t : Matrix (Fin m) (Fin n) K}
    (h1 : G * t = 1) (h2 : L * F = 1) (h3 : G * F = 0) {Z : Matrix (Fin n) (Fin m) K} (hZ : Z * F = 0) :
    ∃ X1 : Matrix (Fin n) (Fin n) K, Z = X1 * G := by
  subst hm
  have := (Matrix.fromCols_mul_fromRows_eq_one_comm finSumFinEquiv.symm (t - F * L * t) F G L).2 (by
    rw [Matrix.fromRows_mul_fromCols, ← Matrix.fromBlocks_one]
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, h1, h2, h3, Matrix.zero_mul, Matrix.one_mul, sub_zero, sub_self])
  rw [Matrix.fromCols_mul_fromRows] at this
  refine ⟨Z * (t - F * L * t), ?_⟩
  conv_lhs => rw [← Matrix.mul_one Z, ← this, Matrix.mul_add, ← Matrix.mul_assoc Z F, hZ, Matrix.zero_mul, add_zero,
    ← Matrix.mul_assoc]
theorem lin_m {p : ℕ} (h0 : (p : K) = 0) (hm : m = n + n) {X : GL (Fin m) K} {X' : GL (Fin n) K} {μ : Fin m → ℕ}
    {ν : Fin n → ℕ} {U : Matrix (Fin m) (Fin n) K} {D : Matrix (Fin n) (Fin m) K} (fU : Fil μ ν U) (fD : Fil ν μ D)
    (eU : U * X'.val = X.val * weightScaledMatrix p μ ν U) (eD : D * X.val = X'.val * weightScaledMatrix p ν μ D)
    (iU : ∀ v, U *ᵥ v = 0 → v = 0) (iD : ∀ N : Matrix (Fin n) (Fin n) K, N * D = 0 → N = 0) (hDU : D * U = 0) :
    ∃ (V0 V1 : Matrix (Fin n) (Fin m) K) (X0 X1 : Matrix (Fin n) (Fin n) K) (t : Matrix (Fin m) (Fin n) K),
      IsUnit X0 ∧ Fil ν μ V0 ∧ Fil ν μ V1 ∧ V0 * X.val = X0 * weightScaledMatrix p ν μ V0 ∧
      V1 * X.val = X0 * weightScaledMatrix p ν μ V1 + X1 * weightScaledMatrix p ν μ V0 ∧ V0 * (U * D) = 0 ∧ V1 * (U * D) = V0 ∧ V0 * t = 1 := by
  obtain ⟨L, hL⟩ := left_inv iU
  obtain ⟨t, ht⟩ := right_inv iD
  obtain ⟨L0, f0, p0, e0⟩ := gr_left h0 fU (L := X'⁻¹.val * L * X.val) (by
    rw [Matrix.mul_assoc, ← eU, Matrix.mul_assoc, ← Matrix.mul_assoc L, hL, Matrix.one_mul, Units.inv_mul])
  have fT := fil_mul f0 fU
  have pT : weightScaledMatrix p ν ν (L0 * U) = 1 := by rw [phi_mul p f0 fU, p0, e0]
  obtain ⟨T, hT⟩ := unit_of_phi fT pT
  have pV : weightScaledMatrix p ν μ (L0 * U * D) = weightScaledMatrix p ν μ D := by rw [phi_mul p fT fD, pT, Matrix.one_mul]
  have gD : weightScaledMatrix p ν μ D = X'⁻¹.val * (D * X.val) := by rw [eD, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  obtain ⟨X1, h1⟩ := factor hm (G := weightScaledMatrix p ν μ D) (t := X⁻¹.val * t * X'.val) (Z := L0 * X.val - L0 * U * X'.val * L0)
    (by rw [gD]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc X.val, Units.mul_inv, Matrix.one_mul, ← Matrix.mul_assoc D, ht, Matrix.one_mul,
          Units.inv_mul]) e0
    (by rw [← phi_mul p fD fU, hDU]; ext; simp [weightScaledMatrix])
    (by rw [Matrix.sub_mul, Matrix.mul_assoc _ L0, e0, Matrix.mul_one, Matrix.mul_assoc, ← eU, Matrix.mul_assoc, sub_self])
  refine ⟨L0 * U * D, L0, L0 * U * X'.val, X1, t * T⁻¹.val, (hT ▸ T.isUnit).mul X'.isUnit, fil_mul fT fD, f0, ?_, ?_, ?_,
    (Matrix.mul_assoc _ _ _).symm, ?_⟩
  · rw [pV, Matrix.mul_assoc, eD, Matrix.mul_assoc _ X'.val]
  · rw [pV, p0, ← h1, add_sub_cancel]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hDU, Matrix.zero_mul, Matrix.mul_zero]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, ht, Matrix.one_mul, ← hT, Units.mul_inv]
section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] {h : ℕ}
theorem eq_zero_of_pow_smul_map_eq_pow_smul (hp : h + 2 ≤ p) {M : Matrix (Fin a) (Fin b) A} {V : Matrix (Fin a) (Fin b) (AinfWithCoefficients p A)}
    (e : μR p A ^ h • M.map (aR p A) = μR p A ^ (p - 1) • V) : M = 0 := by
  rw [show p - 1 = h + (1 + (p - 2 - h)) by omega, pow_add, pow_add, pow_one, mul_smul, mul_smul] at e
  have := BreuilKisin.GaloisInvariantsOfPeriods.smul_cancel (mu_pow_mem_nonZeroDivisors h) e
  ext i j
  exact eq_zero_of_aR_eq_mu_mul (p := p) _ _ (congrFun (congrFun this i) j)
theorem eq_zero_of_map_mul_eq_pow_smul (hp : h + 2 ≤ p) {Y : Matrix (Fin b) (Fin b) (AinfWithCoefficients p A)} (H : HasScaledRightInverse (μR p A ^ h) Y)
    {M : Matrix (Fin a) (Fin b) A} {V} (e : M.map (aR p A) * Y = μR p A ^ (p - 1) • V) : M = 0 := by
  obtain ⟨Q, hQ⟩ := H
  refine eq_zero_of_pow_smul_map_eq_pow_smul hp (V := V * Q) ?_
  rw [← Matrix.smul_mul, ← e, Matrix.mul_assoc, hQ, Matrix.mul_smul, Matrix.mul_one]
theorem eq_zero_of_mul_map_eq_pow_smul (hp : h + 2 ≤ p) {Y : Matrix (Fin a) (Fin a) (AinfWithCoefficients p A)} (H : HasScaledRightInverse (μR p A ^ h) Y)
    {M : Matrix (Fin a) (Fin b) A} {V} (e : Y * M.map (aR p A) = μR p A ^ (p - 1) • V) : M = 0 := by
  obtain ⟨Q, hQ⟩ := H
  refine eq_zero_of_pow_smul_map_eq_pow_smul hp (V := Q * V) ?_
  rw [← Matrix.mul_smul, ← e, ← Matrix.mul_assoc, BreuilKisin.GaloisInvariantsOfPeriods.swap (mu_pow_mem_nonZeroDivisors h) hQ, Matrix.smul_mul, Matrix.one_mul]
end
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.DualNumberCoordinates
end
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.DualNumberCoordinates
variable {p : ℕ} [Fact p.Prime] {h m n : ℕ} {K : Type} [Field K] [Algebra ℤ_[p] K] [Finite K]
  {X : GL (Fin m) K} {μ : Fin m → ℕ} {σ : Γ p → GL (Fin m) K} {Y : Matrix (Fin m) (Fin m) (AinfWithCoefficients p K)}
  {ρ : Γ p → GL (Fin n) K} {r s : Matrix (Fin m) (Fin n) K} {P0 P1 : Matrix (Fin n) (Fin m) K}
omit [Finite K] in
theorem fac_range {a b c : ℕ} {M : Matrix (Fin a) (Fin b) K} {N : Matrix (Fin a) (Fin c) K}
    (e : LinearMap.range M.mulVecLin ≤ LinearMap.range N.mulVecLin) : ∃ g : Matrix (Fin c) (Fin b) K, M = N * g := by
  choose g hg using fun j => e ⟨Pi.single j 1, rfl⟩
  refine ⟨Matrix.of fun i j => g j i, Matrix.ext fun i j => ?_⟩
  have := congrFun (hg j) i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply] at this
  rw [← this]; rfl
theorem sub_dat (hp : 4 * h + 7 ≤ p) (H : IsFontaineLaffaille h X μ σ Y) (h1 : P1 * r = 1)
    (hr : ∀ g, (σ g).val * r = r * (ρ g).val) :
    ∃ (X' : GL (Fin n) K) (ν : Fin n → ℕ) (U : Matrix (Fin m) (Fin n) K) (Y0 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p K))
      (W : Matrix (Fin m) (Fin n) (AinfWithCoefficients p K)), IsFontaineLaffaille h X' ν ρ Y0 ∧ Fil μ ν U ∧ U * X'.val = X.val * weightScaledMatrix p μ ν U ∧
      r.map (aR p K) * Y0 = Y * (U.map (aR p K) + μR p K ^ (p - 1) • W) ∧ ∀ v, U *ᵥ v = 0 → v = 0 := by
  have fin : Module.Finite ℤ_[p] K := Module.Finite.of_finite
  have hA : IsFiniteLocalPadicAlgebra p K := ⟨fin, inferInstance⟩
  obtain ⟨n', X', ν, U, c, ρ', Y', W, H', fU, eU, ec, hc, ic, st⟩ :=
    fLsub' p m h K X μ σ Y (LinearMap.range r.mulVecLin) inferInstance hp H (by
      rintro g _ ⟨v, rfl⟩
      exact ⟨(ρ g).val *ᵥ v, by simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hr]⟩)
  have ir : Function.Injective r.mulVecLin := fun v w e => by
    have := congrArg (P1 *ᵥ ·) e
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] using this
  obtain rfl : n = n' := by
    have a1 := LinearMap.finrank_range_of_inj ir
    have a2 := LinearMap.finrank_range_of_inj ic
    rw [hc, a1] at a2
    simpa using a2
  obtain ⟨c', W', e1, e2⟩ := TameTaylorWilesSystems.fLmor p m n h K X X' μ ν σ ρ' Y Y' U hA (by omega) H H' fU eU
  obtain rfl : c = c' := sub_eq_zero.1 (eq_zero_of_map_mul_eq_pow_smul (h := h) (by omega) H'.inv (V := Y * (W - W')) (by
    rw [Matrix.map_sub _ (map_sub _), Matrix.sub_mul, ec, e1, ← Matrix.mul_sub, add_sub_add_left_eq_sub, ← smul_sub,
      Matrix.mul_smul]))
  obtain ⟨k, hk⟩ := fac_range hc.le
  obtain ⟨g, hg⟩ := fac_range hc.ge
  have kg : k * g = 1 := by
    rw [← h1, ← Matrix.one_mul k, ← h1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc r, ← hk, ← hg]
  let u : GL (Fin n) K := ⟨k, g, kg, mul_eq_one_comm.1 kg⟩
  have : ρ = fun x => u * ρ' x * u⁻¹ := funext fun x => eq_mul_inv_of_mul_eq (Units.ext (by
    have := congrArg (P1 * ·) (e2 x)
    simp only [hk, ← Matrix.mul_assoc (σ x).val, hr] at this
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at this
    exact this))
  refine ⟨X', ν, U, _, W, this ▸ IsFontaineLaffaille.conj H' u, fU, eU, ?_, fun v hv => funext fun b =>
    st (h + 1) v (fun a _ => congrFun hv a) b (Nat.lt_succ_of_le (H'.le b))⟩
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← ec, hk]
theorem all_dat (hp : 4 * h + 7 ≤ p) (hm : m = n + n) (H : IsFontaineLaffaille h X μ σ Y) (h1 : P1 * r = 1) (h2 : P0 * s = 1)
    (h3 : P0 * r = 0) (hr : ∀ g, (σ g).val * r = r * (ρ g).val) (hP : ∀ g, (ρ g).val * P0 = P0 * (σ g).val) :
    ∃ (ν : Fin n → ℕ) (E : Matrix (Fin m) (Fin m) K) (W : Matrix (Fin m) (Fin m) (AinfWithCoefficients p K))
      (V0 V1 : Matrix (Fin n) (Fin m) K) (X0 X1 : Matrix (Fin n) (Fin n) K) (t : Matrix (Fin m) (Fin n) K),
      (∀ j, ν j ≤ h) ∧ (r * P0).map (aR p K) * Y = Y * (E.map (aR p K) + μR p K ^ (p - 1) • W) ∧
      IsUnit X0 ∧ Fil ν μ V0 ∧ Fil ν μ V1 ∧ V0 * X.val = X0 * weightScaledMatrix p ν μ V0 ∧
      V1 * X.val = X0 * weightScaledMatrix p ν μ V1 + X1 * weightScaledMatrix p ν μ V0 ∧ V0 * E = 0 ∧ V1 * E = V0 ∧ V0 * t = 1 := by
  have fin : Module.Finite ℤ_[p] K := Module.Finite.of_finite
  have hA : IsFiniteLocalPadicAlgebra p K := ⟨fin, inferInstance⟩
  have h0 : (p : K) = 0 := FB.p_zero
  obtain ⟨X', ν, U, Y0, W, H', fU, eU, e1, iU⟩ := sub_dat hp H h1 hr
  obtain ⟨D, W', fD, eD, e2⟩ := fontaineLaffailleFullyFaithful_holds p n m h K X' X ν μ ρ σ Y0 Y P0 hA h0 hp H' H hP
  set z := μR p K ^ (p - 1) with hz
  have hDU : D * U = 0 := eq_zero_of_mul_map_eq_pow_smul (h := h) (by omega) H'.inv
    (V := - (Y0 * (D.map (aR p K) * W + W' * U.map (aR p K) + z • (W' * W)))) (by
      have := congrArg (P0.map (aR p K) * ·) e1
      simp only [← Matrix.mul_assoc, ← Matrix.map_mul, h3, e2, Matrix.map_zero _ (map_zero _), Matrix.zero_mul] at this
      rw [smul_neg, eq_neg_iff_add_eq_zero, this, Matrix.map_mul, ← hz]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, Matrix.mul_assoc]
      abel)
  obtain ⟨Q, hQ⟩ := H.inv
  have d : (D.map (aR p K) + z • W') * Q * s.map (aR p K) * Y0 = μR p K ^ h • (1 : Matrix (Fin n) (Fin n) _) :=
    BreuilKisin.GaloisInvariantsOfPeriods.swap (mu_pow_mem_nonZeroDivisors h) (by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← e2, Matrix.mul_assoc _ Y, hQ, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, ← Matrix.map_mul, h2, matrix_one_map_ringHom])
  obtain ⟨V0, V1, X0, X1, t, hh⟩ := lin_m h0 hm fU fD eU eD iU (fun N hN => eq_zero_of_pow_smul_map_eq_pow_smul (h := h) (by omega)
    (V := N.map (aR p K) * W' * Q * s.map (aR p K) * Y0) (by
      rw [← Matrix.mul_one (N.map _), ← Matrix.mul_smul, ← d, ← hz]
      simp only [← Matrix.mul_assoc, Matrix.mul_add, ← Matrix.map_mul, hN, Matrix.map_zero _ (map_zero _), zero_add,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one])) hDU
  refine ⟨ν, U * D, U.map (aR p K) * W' + W * D.map (aR p K) + z • (W * W'), V0, V1, X0, X1, t, H'.le, ?_, hh⟩
  rw [Matrix.map_mul, Matrix.mul_assoc, e2, ← Matrix.mul_assoc, e1, Matrix.map_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, Matrix.mul_assoc]
  abel
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.DualNumberCoordinates
end
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations DualNumber TrivSqZeroExt
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.DualNumberCoordinates
variable {p : ℕ} [Fact p.Prime] {h m n : ℕ} {K : Type} [Field K] [Algebra ℤ_[p] K] [Finite K]
set_option maxHeartbeats 1000000 in
theorem main (hp : 4 * h + 7 ≤ p) (σ : Γ p → GL (Fin m) K) (ρ : Γ p → GL (Fin n) K[ε])
    (e : (Fin m → K) ≃ₗ[K] (Fin n → K[ε])) (hσ : ∃ X μ Y, IsFontaineLaffaille (p := p) h X μ σ Y)
    (hS : ∀ g v, e ((σ g).val *ᵥ v) = (ρ g).val *ᵥ e v) : ∃ X μ Y, IsFontaineLaffaille (p := p) h X μ ρ Y := by
  obtain ⟨X, μ, Y, H⟩ := hσ
  have h0 : (p : K) = 0 := FB.p_zero
  have fK : Finite K[ε] := inferInstanceAs (Finite (K × K))
  have hA : IsFiniteLocalPadicAlgebra p K[ε] := ⟨Module.Finite.of_finite, inferInstance⟩
  obtain ⟨ν, E, W, V0, V1, X0, X1, t, hν, eE, uX0, f0, f1, q0, q1, z0, z1, t1⟩ :=
    all_dat hp (m_eq e) H (map_snd_mul_dualEpsCoordMatrix e) (map_fst_mul_dualOneCoordMatrix e) (map_fst_mul_dualEpsCoordMatrix e) (mul_mR_m_eq_mR_m_mul_rho0 e hS) (hP0_m e hS)
  have sm : ∀ {a b c : ℕ} (r : K[ε]) (M : Matrix (Fin a) (Fin b) K[ε]) (N : Matrix (Fin b) (Fin c) K[ε]),
      (r • M) * N = r • (M * N) := fun r M N => Matrix.smul_mul r M N
  have ms : ∀ {a b c : ℕ} (M : Matrix (Fin a) (Fin b) K[ε]) (r : K[ε]) (N : Matrix (Fin b) (Fin c) K[ε]),
      M * (r • N) = r • (M * N) := fun M r N => Matrix.mul_smul M r N
  have sa : ∀ {a b : ℕ} (r : K[ε]) (M N : Matrix (Fin a) (Fin b) K[ε]), r • (M + N) = r • M + r • N :=
    fun r M N => smul_add r M N
  have ss : ∀ {a b : ℕ} (r s : K[ε]) (M : Matrix (Fin a) (Fin b) K[ε]), r • s • M = (r * s) • M :=
    fun r s M => smul_smul r s M
  have zs : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) K[ε]), (0 : K[ε]) • M = 0 := fun M => zero_smul K[ε] M
  let f := inlAlgHom ℤ_[p] K K
  let ι := f.toRingHom
  have hι : ∀ x, ι x = inl x := fun _ => rfl
  set ε' : K[ε] := ε
  obtain ⟨V, hV⟩ : ∃ V, V = V0.map ι + ε' • V1.map ι := ⟨_, rfl⟩
  have fV : Fil ν μ V := fun i j hij => by rw [hV]; simp [f0 i j hij, f1 i j hij]
  obtain ⟨u0, hu0⟩ := uX0
  let Xi := (u0⁻¹.val).map ι + ε' • (-(u0⁻¹.val * X1 * u0⁻¹.val)).map ι
  have hXi : (X0.map ι + ε' • X1.map ι) * Xi = 1 := by
    rw [dual_matrix_mul, ← Matrix.map_mul, ← hu0, Units.mul_inv, matrix_one_map_ringHom, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _)]
    simp [← Matrix.mul_assoc]
  obtain ⟨Xu, hXu⟩ : ∃ Xu : GL (Fin n) K[ε], Xu.val = X0.map ι + ε' • X1.map ι :=
    ⟨⟨_, Xi, hXi, mul_eq_one_comm.1 hXi⟩, rfl⟩
  have pV : weightScaledMatrix p ν μ V = (weightScaledMatrix p ν μ V0).map ι + ε' • (weightScaledMatrix p ν μ V1).map ι := by
    refine Matrix.ext fun i j => ?_
    rw [hV]
    simp only [weightScaledMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [← map_natCast ι, ← map_pow, map_mul, map_mul]
    ring
  have eV : V * (Matrix.GeneralLinearGroup.map ι X).val = Xu.val * weightScaledMatrix p ν μ V := by
    rw [pV]
    rw [hXu, dual_matrix_mul, hV]
    change (V0.map ι + ε' • V1.map ι) * X.val.map ι = _
    rw [Matrix.add_mul, sm, ← Matrix.map_mul, ← Matrix.map_mul, q0, q1, Matrix.map_add _ (map_add _),
      Matrix.map_mul, Matrix.map_mul, Matrix.map_mul]
  have hVE : V * E.map ι = ε' • V := by
    rw [hV, Matrix.add_mul, sm, ← Matrix.map_mul, ← Matrix.map_mul, z0, z1, sa, ss,
      show ε' * ε' = 0 from eps_mul_eps, zs, add_zero, Matrix.map_zero _ (map_zero _), zero_add]
  let t' := t.map ι + ε' • (-(t * (V1 * t))).map ι
  have hVt : V * t' = 1 := by
    rw [hV, dual_matrix_mul, ← Matrix.map_mul, t1, matrix_one_map_ringHom, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _),
      Matrix.mul_neg, ← Matrix.mul_assoc, t1, Matrix.one_mul, neg_add_cancel, Matrix.map_zero _ (map_zero _),
      smul_zero, add_zero]
  have hAσ := IsFontaineLaffaille.map f H
  obtain ⟨⟨ρ2, Y2, H2⟩, -, -⟩ := fLex p n h K[ε] Xu ν hA (by omega) hν
  obtain ⟨c, W3, ec, hc⟩ := TameTaylorWilesSystems.fLmor p n m h K[ε] Xu (Matrix.GeneralLinearGroup.map ι X) ν μ ρ2 (BreuilKisin.psh ι σ) Y2
    (Y.map (mx f).R) V hA (by omega) H2 hAσ fV eV
  have a1 : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) K), (M.map (aR p K)).map (mx f).R = (M.map ι).map (aR p K[ε]) :=
    fun M => Matrix.ext fun _ _ => Mor.morphism_map_coeff _ _
  have eEA : ((dualEpsCoordMatrix e * (mP_m e).map fst).map ι).map (aR p K[ε]) * Y.map (mx f).R =
      Y.map (mx f).R * ((E.map ι).map (aR p K[ε]) + μR p K[ε] ^ (p - 1) • W.map (mx f).R) := by
    have := congrArg (·.map (mx f).R) eE
    simp only [Matrix.map_mul, Matrix.map_add _ (map_add _), smul_matrix_map, a1, map_pow] at this
    rw [Matrix.map_mul, Matrix.map_mul]
    rwa [show (mx f).R (μR p K) = μR p K[ε] from Mor.morphism_map_ainf _ _] at this
  have hVEm : V.map (aR p K[ε]) * (E.map ι).map (aR p K[ε]) = aR p K[ε] ε' • V.map (aR p K[ε]) := by
    rw [← Matrix.map_mul, hVE, smul_matrix_map]
  have k0 := mul_smul_one_sub_mul_eq_smul (μR p K[ε] ^ (p - 1)) (aR p K[ε] ε') ec eEA hVEm
  have hc0 : c * (ε' • 1 - (dualEpsCoordMatrix e * (mP_m e).map fst).map ι) = 0 := eq_zero_of_map_mul_eq_pow_smul (h := h) (by omega) hAσ.inv (by
    rw [Matrix.map_mul, Matrix.map_sub _ (map_sub _), smul_matrix_map, matrix_one_map_ringHom]; exact k0)
  set g := c * (dualOneCoordMatrix e).map ι with hg
  have hcr : c * (dualEpsCoordMatrix e).map ι = ε' • g := by
    have k' : c * (ε' • (1 : Matrix (Fin m) (Fin m) K[ε])) = c * (dualEpsCoordMatrix e * (mP_m e).map fst).map ι :=
      sub_eq_zero.1 (by rw [← Matrix.mul_sub]; exact hc0)
    have k := congrArg (· * (dualOneCoordMatrix e).map ι) k'
    rw [ms, Matrix.mul_one, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.map_mul,
      map_fst_mul_dualOneCoordMatrix e, matrix_one_map_ringHom, Matrix.mul_one, sm] at k
    exact k.symm
  have hcg : c = g * mP_m e := by
    have sp := congrArg (·.map ι) (dualOneCoord_mul_fst_add_dualEpsCoord_mul_snd e)
    simp only [Matrix.map_add _ (map_add _), Matrix.map_mul, matrix_one_map_ringHom] at sp
    calc c = c * ((dualOneCoordMatrix e).map ι * ((mP_m e).map fst).map ι + (dualEpsCoordMatrix e).map ι * ((mP_m e).map snd).map ι) := by
          rw [sp, Matrix.mul_one]
      _ = g * (((mP_m e).map fst).map ι + ε' • ((mP_m e).map snd).map ι) := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcr, Matrix.mul_add, sm,
            ms]
      _ = g * mP_m e := by congr 1; exact (matrix_eq_fst_snd_decomposition e).symm
  have PS_m' : mP_m e * (dualOneCoordMatrix e).map ι = 1 := mul_dualOneCoordMatrix_map_inl e
  have hgρ : ∀ x, g * (ρ x).val = (ρ2 x).val * g := fun x => by
    have k1 := hc x
    have hPA_m' : mP_m e * (BreuilKisin.psh ι σ x).val = (ρ x).val * mP_m e := coordMatrix_mul_rep_map_inl e hS x
    rw [hcg] at k1
    calc g * (ρ x).val = g * ((ρ x).val * mP_m e * (dualOneCoordMatrix e).map ι) := by
          rw [Matrix.mul_assoc (ρ x).val, PS_m', Matrix.mul_one]
      _ = (ρ2 x).val * g := by
          rw [← hPA_m', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← k1, Matrix.mul_assoc, Matrix.mul_assoc, PS_m',
            Matrix.mul_one]
  have ginj : ∀ N : Matrix (Fin n) (Fin n) K[ε], N * g = 0 → N = 0 := fun N hN => by
    have k2 : N * c = 0 := by rw [hcg, ← Matrix.mul_assoc, hN, Matrix.zero_mul]
    refine eq_zero_of_map_mul_eq_pow_smul (h := h) (by omega) H2.inv
      (V := -(N.map (aR p K[ε]) * Y2 * W3 * t'.map (aR p K[ε]))) ?_
    have k3 : N.map (aR p K[ε]) * Y2 * (V.map (aR p K[ε]) + μR p K[ε] ^ (p - 1) • W3) * t'.map (aR p K[ε]) = 0 := by
      rw [Matrix.mul_assoc (N.map _), ← ec, ← Matrix.mul_assoc, ← Matrix.map_mul, k2, Matrix.map_zero _ (map_zero _),
        Matrix.zero_mul, Matrix.zero_mul]
    have k4 : V.map (aR p K[ε]) * t'.map (aR p K[ε]) = 1 := by rw [← Matrix.map_mul, hVt, matrix_one_map_ringHom]
    rw [Matrix.mul_assoc, Matrix.add_mul, k4, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one,
      add_eq_zero_iff_eq_neg] at k3
    refine k3.trans ?_
    simp only [Matrix.mul_smul, Matrix.mul_assoc, smul_neg]
  have fM : Finite (Matrix (Fin n) (Fin n) K[ε]) := inferInstanceAs (Finite (Fin n → Fin n → K[ε]))
  obtain ⟨N, hN⟩ := (Finite.injective_iff_surjective.1 (fun a b hab => sub_eq_zero.1 (ginj _ (by
    rw [Matrix.sub_mul]; exact sub_eq_zero.2 hab))) :
      Function.Surjective fun M : Matrix (Fin n) (Fin n) K[ε] => M * g) 1
  replace hN : N * g = 1 := hN
  let gu : GL (Fin n) K[ε] := ⟨g, N, mul_eq_one_comm.1 hN, hN⟩
  have eρ : ρ = fun x => gu⁻¹ * ρ2 x * gu⁻¹⁻¹ := funext fun x => by
    have k : gu * ρ x = ρ2 x * gu := Units.ext (hgρ x)
    rw [inv_inv, mul_assoc, ← k, inv_mul_cancel_left]
  rw [eρ]
  exact ⟨Xu, ν, _, IsFontaineLaffaille.conj H2 gu⁻¹⟩
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.DualNumberCoordinates
end
end
section

theorem LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.epsK_holds (p : ℕ) [Fact p.Prime] : LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleDualNumbers p := by
  intro h m n K _ _ σ ρ e hK hp hσ hS
  exact LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.DualNumberCoordinates.main hp σ ρ e hσ hS

end
