import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ShortVariables.Statement


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open Polynomial
def jt (ν m s : ℕ) : Matrix (Fin (ν + 1) × Fin m) (Fin (ν + 1) × Fin m) ℤ :=
  fun x y => (taylor ((s + x.1 : ℕ) : ℤ) (X ^ (y.2 + m * y.1 : ℕ))).coeff x.2
section
variable {K : Type} [Field K] {ν m s : ℕ}
def TaylorJetMap (K : Type) [Field K] (ν m s : ℕ) : K[X] →ₗ[K] (Fin (ν + 1) × Fin m → K) :=
  LinearMap.pi fun x => (lcoeff K x.2).comp (taylor ((s + x.1 : ℕ) : K))
theorem taylorJet_apply (F : K[X]) (x) : TaylorJetMap K ν m s F x = (taylor ((s + x.1 : ℕ) : K) F).coeff x.2 := rfl
theorem cast_jetMatrix_apply (x y) : intCastMatrix₂ K (jt ν m s) x y = TaylorJetMap K ν m s (X ^ (y.2 + m * y.1 : ℕ)) x := by
  change ((jt ν m s x y : ℤ) : K) = _
  rw [jt, taylorJet_apply, taylor_X_pow, taylor_X_pow, coeff_X_add_C_pow, coeff_X_add_C_pow]; push_cast; rfl
def pl (u : Fin (ν + 1) × Fin m → K) : K[X] := ∑ y, u y • X ^ (y.2 + m * y.1 : ℕ)
theorem jetMatrix_mulVec (u) : intCastMatrix₂ K (jt ν m s) *ᵥ u = TaylorJetMap K ν m s (pl u) := funext fun x => by
  simp only [mulVec, dotProduct, cast_jetMatrix_apply, pl, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
theorem polynomialOfCoeffs_eq (u : Fin (ν + 1) × Fin m → K) : pl u = ((degreeLTEquiv K _).symm (u ∘ finProdFinEquiv.symm)).1 := by
  change _ = ∑ i : Fin ((ν + 1) * m), monomial i _
  rw [← finProdFinEquiv.sum_comp, pl]
  exact Finset.sum_congr rfl fun y _ => by simp [smul_X_eq_monomial]
theorem exists_polynomialOfCoeffs_eq {F : K[X]} (h : F ∈ degreeLT K ((ν + 1) * m)) : ∃ u : Fin (ν + 1) × Fin m → K, pl u = F :=
  ⟨degreeLTEquiv K _ ⟨F, h⟩ ∘ finProdFinEquiv, by
    rw [polynomialOfCoeffs_eq, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, LinearEquiv.symm_apply_apply]⟩
variable (hK : ∀ c : ℕ, 0 < c → c ≤ ν → (c : K) ≠ 0)
include hK
theorem node_inj : Function.Injective fun c : Fin (ν + 1) => ((s + c : ℕ) : K) := by
  have : ∀ c c' : Fin (ν + 1), c < c' → ((s + c : ℕ) : K) ≠ (s + c' : ℕ) := fun c c' l e =>
    hK (c' - c) (Nat.sub_pos_of_lt l) (by omega) (by rw [Nat.cast_sub l.le]; push_cast at e; linear_combination -e)
  exact fun c c' e => by_contra fun n => (lt_or_gt_of_ne n).elim (fun l => this _ _ l e) fun l => this _ _ l e.symm
theorem eq_zero_of_taylorJet_eq_zero {F : K[X]} (h : F ∈ degreeLT K ((ν + 1) * m)) (e : TaylorJetMap K ν m s F = 0) : F = 0 := by
  refine eq_zero_of_dvd_of_degree_lt (p := ∏ c : Fin (ν + 1), (X - C ((s + c : ℕ) : K)) ^ m) (Fintype.prod_dvd_of_coprime
    (fun c c' n => ((pairwise_coprime_X_sub_C (node_inj hK)) n).pow) fun c => ?_) ?_
  · rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
    exact fun d l => congrFun e (c, ⟨d, l⟩)
  · refine (mem_degreeLT.1 h).trans_eq ?_
    simp [degree_prod, degree_X_sub_C, -Nat.cast_add, -map_natCast]
theorem bijective_jetMatrix : Bij (intCastMatrix₂ K (jt ν m s)) := by
  have i : Function.Injective (intCastMatrix₂ K (jt ν m s)).mulVecLin := (injective_iff_map_eq_zero _).2 fun u e => by
    have := eq_zero_of_taylorJet_eq_zero hK (s := s) (polynomialOfCoeffs_eq u ▸ Subtype.property _) ((jetMatrix_mulVec u).symm.trans e)
    rw [polynomialOfCoeffs_eq, Submodule.coe_eq_zero, LinearEquiv.map_eq_zero_iff] at this
    exact funext fun y => by simpa using congrFun this (finProdFinEquiv y)
  exact ⟨i, LinearMap.injective_iff_surjective.1 i⟩
theorem isUnit_det_blockVandermonde : IsUnit (intCastMatrix₂ K (vd ν s)).det := by
  have : intCastMatrix₂ K (vd ν s) = vandermonde fun c => ((s + c : ℕ) : K) := by ext; simp [intCastMatrix₂, vd]
  rw [this]; exact (det_vandermonde_ne_zero_iff.2 (node_inj hK)).isUnit
end
section
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {t : Matrix ι ι K}
theorem Bij.unit (h : Bij t) : IsUnit t.det := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 h.1)
theorem bij_unit (h : IsUnit t.det) : Bij t :=
  ⟨mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h), mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h)⟩
theorem Bij.nv (h : Bij t) : Bij t⁻¹ := bij_unit (isUnit_nonsing_inv_det _ h.unit)
theorem Bij.ml {t' : Matrix ι ι K} (h : Bij t) (h' : Bij t') : Bij (t * t') := bij_unit (det_mul t t' ▸ h.unit.mul h'.unit)
variable [Nonempty ι] {W : LeveledPartitionPartyModel K}
theorem op_inv_cancel (T : OneLevelFiltrationLaws W) (h : Bij t) (x : IndexedFiltrationSpace W ι) : op t (op t⁻¹ x) = x ∧ op t⁻¹ (op t x) = x := by
  rw [← T.op_mul _ _ h h.nv, ← T.op_mul _ _ h.nv h, mul_nonsing_inv _ h.unit, nonsing_inv_mul _ h.unit]
  exact ⟨T.op_one _, T.op_one _⟩
end
section
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {ν m s : ℕ}
def sf (K : Type) [Field K] (ν m : ℕ) : Matrix (Fin (ν + 1) × Fin m) (Fin (ν + 1) × Fin m) K :=
  fun x y => if x.1 = y.1 ∧ (x.2 : ℕ) = y.2 + 1 then 1 else 0
theorem blockShift_pow_ne_zero (k : ℕ) (x y) (h : (sf K ν m ^ k) x y ≠ 0) : y.2 + k ≤ x.2 := by
  induction k generalizing x with
  | zero => rw [(by_contra fun n => h (one_apply_ne n) : x = y)]; rfl
  | succ k ih =>
    rw [pow_succ', mul_apply] at h
    obtain ⟨z, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have := ih z (right_ne_zero_of_mul n)
    have := (by_contra fun e => left_ne_zero_of_mul n (if_neg e) : x.1 = z.1 ∧ (x.2 : ℕ) = z.2 + 1).2
    omega
def cv (K : Type) [Field K] : MvPolynomial Unit ℤ →+* K[X] := MvPolynomial.eval₂Hom (Int.castRingHom _) fun _ => X
def am (K : Type) [Field K] (ν m s : ℕ) := (diagonal fun x : Fin (ν + 1) × Fin m => (((s + x.1 : ℕ) : ℤ) : K)) + sf K ν m
def jm (K : Type) [Field K] (ν m s : ℕ) [NeZero m] : PointNilpotentModule K Unit m where
  κ := Fin (ν + 1) × Fin m
  w x _ := (s + x.1 : ℕ)
  φ := (aeval (am K ν m s)).toRingHom.comp (cv K)
  blk v x y h u := by
    by_contra n
    have : x.1 ≠ y.1 := fun e => n (by rw [e])
    simp [cv, am, sf, this, diagonal_apply_ne _ (mt (congrArg Prod.fst) this)] at h
  nil v := by
    ext x y
    by_contra n
    have := blockShift_pow_ne_zero m x y (by simpa [cv, am] using n)
    omega
theorem mulXMatrix_mulVec_taylorJet (F : K[X]) : am K ν m s *ᵥ TaylorJetMap K ν m s F = TaylorJetMap K ν m s (X * F) := funext fun ⟨c, x, l⟩ => by
  rw [am, add_mulVec, Pi.add_apply, mulVec_diagonal, taylorJet_apply, taylorJet_apply, taylor_mul, taylor_X, add_mul, coeff_add, coeff_C_mul, add_comm, Int.cast_natCast]
  congr 1
  cases x with
  | zero => simp [mulVec, dotProduct, sf]
  | succ x =>
    rw [coeff_X_mul, mulVec, dotProduct, Finset.sum_eq_single (c, ⟨x, by omega⟩) (fun y _ n => ?_) (by simp)]
    · simp [sf, taylorJet_apply]
    · rw [sf, if_neg fun e => n (Prod.ext e.1.symm (Fin.ext (by have := e.2; simp only at this ⊢; omega))), zero_mul]
theorem aeval_mulXMatrix_mulVec_taylorJet (G F : K[X]) : aeval (am K ν m s) G *ᵥ TaylorJetMap K ν m s F = TaylorJetMap K ν m s (G * F) := by
  induction G using Polynomial.induction_on generalizing F with
  | C a => rw [aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, C_mul', map_smul]
  | add p q a b => rw [map_add, add_mulVec, a, b, add_mul, map_add]
  | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec, mulXMatrix_mulVec_taylorJet, h, mul_assoc (_ * _)]
theorem taylorFrobenius_aux_degree {P : MvPolynomial Unit ℤ} {e : ℕ} (h : P.degreeOf () ≤ e) : (cv K P).natDegree ≤ e := by
  rw [P.as_sum, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun d k => ?_
  rw [cv, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_unique, eq_intCast, ← C_eq_intCast]
  exact (natDegree_C_mul_X_pow_le _ _).trans ((MvPolynomial.monomial_le_degreeOf () k).trans h)
theorem jetMatrix_intertwine [NeZero m] (hK : ∀ c : ℕ, 0 < c → c ≤ ν → (c : K) ≠ 0) (e : ℕ) :
    IntertwinesOffShare (jm K ν m 0) (jm K ν m s) (intCastMatrix₂ K (jt ν m s) * (intCastMatrix₂ K (jt ν m 0))⁻¹) e (e / ((ν + 1) * m : ℕ)) := by
  have key : ∀ F ∈ degreeLT K ((ν + 1) * m), (intCastMatrix₂ K (jt ν m s) * (intCastMatrix₂ K (jt ν m 0))⁻¹) *ᵥ TaylorJetMap K ν m 0 F = TaylorJetMap K ν m s F := fun F h => by
    obtain ⟨u, rfl⟩ := exists_polynomialOfCoeffs_eq h
    rw [← jetMatrix_mulVec, ← jetMatrix_mulVec, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ (bijective_jetMatrix hK).unit]
  have le : degreeLT K ((ν + 1) * m - e) ≤ degreeLT K ((ν + 1) * m) := degreeLT_mono (Nat.sub_le _ _)
  refine ⟨LinearMap.range ((TaylorJetMap K ν m 0).domRestrict (degreeLT K ((ν + 1) * m - e))), ?_, ?_⟩
  · have fr := LinearMap.finrank_range_of_inj (f := (TaylorJetMap K ν m 0).domRestrict (degreeLT K ((ν + 1) * m - e)))
      ((injective_iff_map_eq_zero _).2 fun F h => Subtype.ext (eq_zero_of_taylorJet_eq_zero hK (le F.2) h))
    rw [(degreeLTEquiv K _).finrank_eq, Module.finrank_fin_fun] at fr
    refine le_of_le_of_eq ?_ (congrArg Nat.cast fr.symm)
    have : card (jm K ν m 0).κ = (ν + 1) * m := (card_prod _ _).trans (by simp)
    rw [this, sub_mul, one_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (mul_ne_zero ν.succ_ne_zero (NeZero.ne m))), sub_le_iff_le_add]
    exact_mod_cast le_tsub_add
  · rintro P h _ ⟨⟨F, hF⟩, rfl⟩
    change _ *ᵥ aeval (am K ν m 0) (cv K P) *ᵥ TaylorJetMap K ν m 0 F = aeval (am K ν m s) (cv K P) *ᵥ _ *ᵥ TaylorJetMap K ν m 0 F
    rw [key F (le hF), aeval_mulXMatrix_mulVec_taylorJet, aeval_mulXMatrix_mulVec_taylorJet, key]
    rcases eq_or_ne F 0 with rfl | n
    · simp
    have a := (natDegree_lt_iff_degree_lt n).2 (mem_degreeLT.1 hF)
    have b := taylorFrobenius_aux_degree (K := K) (h ())
    exact mem_degreeLT.2 (degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt (by omega))))
theorem entries_jetMatrix_le {p : ℕ} (h : s + ν < 2 * p) : Ent (((ν + 1) * m : ℕ) * Real.log (2 * p)) (jt ν m s) := fun x y => by
  have l : y.2 + m * y.1 ≤ (ν + 1) * m := (finProdFinEquiv y).2.le
  have p0 : (0 : ℝ) < 2 * p := by exact_mod_cast (Nat.zero_le _).trans_lt h
  rw [Real.exp_nat_mul, Real.exp_log p0, jt, taylor_X_pow, coeff_X_add_C_pow, ← Int.cast_abs, abs_of_nonneg (by positivity)]
  generalize y.2 + m * y.1 = d at *
  have : (s + x.1) ^ (d - x.2) * d.choose x.2 ≤ (2 * p) ^ ((ν + 1) * m) := by
    refine le_trans ?_ ((Nat.pow_le_pow_left (show 1 + (s + x.1) ≤ 2 * p by omega) d).trans (Nat.pow_le_pow_right (by omega) l))
    rcases lt_or_ge d x.2 with k | k
    · simp [Nat.choose_eq_zero_of_lt k]
    rw [add_pow 1]
    simpa using Finset.single_le_sum (f := fun i => 1 ^ i * (s + x.1) ^ (d - i) * d.choose i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le k))
  exact_mod_cast this
theorem cast_jetMatrix_frobenius (q l : ℕ) [Fact q.Prime] [CharP K q] (x y) : intCastMatrix₂ K (jt ν (q ^ l) s) x y =
    ((X + C ((s + x.1 : ℕ) : K)) ^ (y.2 : ℕ)).coeff x.2 * ((s + x.1 : ℕ) : K) ^ (y.1 : ℕ) := by
  rw [cast_jetMatrix_apply, taylorJet_apply, taylor_X_pow, pow_add, pow_mul, add_pow_char_pow, ← C_pow, show ((s + x.1 : ℕ) : K) ^ q ^ l = (s + x.1 : ℕ) from map_natCast (iterateFrobenius K q l) _,
    ← coeff_mul_C, C_pow, ← sub_eq_zero, ← coeff_sub, ← mul_sub]
  refine X_pow_dvd_iff.1 (Dvd.dvd.mul_left ?_ _) _ x.2.2
  exact (Dvd.intro 1 (by ring)).trans (sub_dvd_pow_sub_pow _ _ _)
end

end JetModuleSystems.U
