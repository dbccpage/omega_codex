import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Matrix PowerSeries ProPGrothendieck.SurfaceGroupOuterActions.A
abbrev doubledSquareMatrix (A : Type) (g : ℕ) : Type := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) A
variable {F : Type} [Field F] {g : ℕ}
theorem mem_subalgebra_of_tv_mem (S : Subalgebra F (doubledSquareMatrix F g)) (h : ∀ v, tv v ∈ S) (M : doubledSquareMatrix F g) : M ∈ S := by
  have k : ∀ v w, vecMulVec v (J (Fin g) F *ᵥ w) ∈ S := fun v w => by
    have a : ∀ w, spw v w ≠ 0 → vecMulVec v (J (Fin g) F *ᵥ w) ∈ S := fun w n => by
      convert S.smul_mem (S.mul_mem (h v) (h w)) (spw v w)⁻¹ using 1
      rw [tv, tv, vecMulVec_mul_vecMulVec, ← vecMulVec_smul, smul_smul, ← spw, inv_mul_cancel₀ n, one_smul]
    by_cases z : ∀ w, spw v w = 0
    · have := J_mulVec_J_mulVec₂ v
      rw [eq_of_forall_dotProduct_eq (b := 0) fun x => (z x).trans (zero_dotProduct _).symm, mulVec_zero, zero_eq_neg] at this
      simp [this]
    · obtain ⟨u, n⟩ := not_forall.1 z
      by_cases e : spw v w = 0
      · simpa [mulVec_add, vecMulVec_add] using S.sub_mem (a (w + u) (by rwa [w_add_r, e, zero_add])) (a u n)
      · exact a w e
  convert S.sum_mem fun i (_ : i ∈ Finset.univ) => k (Pi.single i 1) (-(J (Fin g) F *ᵥ M i)) using 1
  ext i l
  simp only [mulVec_neg, J_mulVec_J_mulVec₂, neg_neg]
  simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply, -Fintype.sum_sum_type]
theorem tv_mem_of_intCast_tv_mem [CharZero F] (P : Submodule F (doubledSquareMatrix F g)) (h : ∀ v : _ → ℤ, tv (fun i => (v i : F)) ∈ P) (v) : tv v ∈ P := by
  let B := (vecMulVecBilin F F (m := Fin g ⊕ Fin g)).compl₂ (J (Fin g) F).mulVecLin
  have e : ∀ i, (fun k => ((Pi.single i 1 : Fin g ⊕ Fin g → ℤ) k : F)) = Pi.single i 1 := fun i => funext fun k => by simp [Pi.single_apply]
  have : (B + B.flip).compr₂ P.mkQ = 0 := LinearMap.ext_basis (Pi.basisFun F _) (Pi.basisFun F _) fun i k => (Submodule.Quotient.mk_eq_zero P).2 (by
    convert P.sub_mem (P.sub_mem (h (Pi.single i 1 + Pi.single k 1)) (h (Pi.single i 1))) (h (Pi.single k 1)) using 1
    simp only [Pi.add_apply, Int.cast_add, ← Pi.add_def, e, tv, mulVec_add, vecMulVec_add, add_vecMulVec, Pi.basisFun_apply]
    show vecMulVec _ (J _ F *ᵥ _) + vecMulVec _ (J _ F *ᵥ _) = _
    abel)
  have := P.smul_mem 2⁻¹ ((Submodule.Quotient.mk_eq_zero P).1 (LinearMap.congr_fun₂ this v v))
  rwa [show (B + B.flip) v v = (2 : F) • tv v from (two_smul F _).symm, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this
abbrev bsC : doubledSquareMatrix F⟦X⟧ g →+* doubledSquareMatrix F g := (constantCoeff (R := F)).mapMatrix
theorem constantCoeffMatrix_smul (c : F⟦X⟧) (A : doubledSquareMatrix F⟦X⟧ g) : bsC (c • A) = constantCoeff c • bsC A := by ext; simp
theorem exists_eq_X_smul_of_bsC_eq_zero {A : doubledSquareMatrix F⟦X⟧ g} (h : bsC A = 0) : ∃ B, A = (X : F⟦X⟧) • B := by
  choose B e using fun i k => X_dvd_iff.2 (congrFun₂ h i k)
  exact ⟨B, Matrix.ext e⟩
variable {Γ : Type} [Group Γ] (ρ : Γ →* doubledSquareMatrix F⟦X⟧ g)
def scalarModPowSubgroup (m : ℕ) : Subgroup Γ where
  carrier := {u | ∃ (c : F⟦X⟧) (A : _), constantCoeff c = 1 ∧ ρ u = c • 1 + (X : F⟦X⟧) ^ m • A}
  one_mem' := ⟨1, 0, by simp⟩
  mul_mem' := fun ⟨c, A, a, b⟩ ⟨d, B, e, f⟩ => ⟨c * d, c • B + d • A + (X : F⟦X⟧) ^ m • (A * B), by simp [a, e], by
    simp only [map_mul, b, f, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    exact Matrix.ext fun i k => by simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring⟩
  inv_mem' := fun {u} ⟨c, A, a, b⟩ => ⟨c⁻¹, -c⁻¹ • (A * ρ u⁻¹), by simp [a], by
    have e : ρ u * ρ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [b, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul] at e
    refine Matrix.ext fun i k => ?_
    have := congrFun₂ e i k
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
    linear_combination c⁻¹ * this - c.mul_inv_cancel (a ▸ one_ne_zero) * ρ u⁻¹ i k⟩
variable {ρ} {u : Γ} {m : ℕ}
theorem scalarModPowSubgroup_antitone : Antitone (scalarModPowSubgroup ρ) := antitone_nat_of_succ_le fun _ _ ⟨c, A, a, b⟩ => ⟨c, _, a, by rw [b, pow_succ, mul_smul]⟩
theorem mem_scalarModPowSubgroup_one : u ∈ scalarModPowSubgroup ρ 1 ↔ bsC (ρ u) = 1 := ⟨fun ⟨c, A, a, b⟩ => by simp [b, constantCoeffMatrix_smul, a, -RingHom.mapMatrix_apply], fun h => by
  obtain ⟨B, e⟩ := exists_eq_X_smul_of_bsC_eq_zero (A := ρ u - 1) (by rw [map_sub, h, map_one, sub_self])
  exact ⟨1, B, map_one _, by rw [pow_one, ← e]; simp⟩⟩
theorem mem_scalarModPowSubgroup_succ_iff_scalar {c : F⟦X⟧} {A} (o : m ≠ 0) (a : constantCoeff c = 1) (b : ρ u = c • 1 + (X : F⟦X⟧) ^ m • A) : u ∈ scalarModPowSubgroup ρ (m + 1) ↔ ∃ t : F, bsC A = t • 1 := by
  refine ⟨fun ⟨d, B, _, e⟩ => ⟨coeff m (d - c), Matrix.ext fun i k => ?_⟩, fun ⟨t, e⟩ => ?_⟩
  · have := congrArg (coeff m) (congrFun₂ (b.symm.trans e) i k)
    by_cases h : i = k <;> simp [coeff_X_pow_mul', h] at this ⊢ <;> linear_combination this
  · obtain ⟨B, f⟩ := exists_eq_X_smul_of_bsC_eq_zero (A := A - (C t : F⟦X⟧) • 1) (by simp [e, constantCoeffMatrix_smul, -RingHom.mapMatrix_apply])
    exact ⟨c + X ^ m * C t, B, by simp [a, o], by rw [b, sub_eq_iff_eq_add.1 f]; exact Matrix.ext fun i k => by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring⟩
theorem mem_scalarModPowSubgroup_succ_of_pow_mem [CharZero F] {k : ℕ} (o : m ≠ 0) (h : u ∈ scalarModPowSubgroup ρ m) (n : k ≠ 0) (e : u ^ k ∈ scalarModPowSubgroup ρ (m + 1)) : u ∈ scalarModPowSubgroup ρ (m + 1) := by
  obtain ⟨c, A, a, b⟩ := h
  have : ∀ k : ℕ, ∃ B, ρ (u ^ k) = c ^ k • 1 + (X : F⟦X⟧) ^ m • B ∧ bsC B = (k : F) • bsC A := fun k => by
    induction k with
    | zero => exact ⟨0, by simp [-RingHom.mapMatrix_apply]⟩
    | succ k i =>
      obtain ⟨B, i, j⟩ := i
      refine ⟨c ^ k • A + c • B + (X : F⟦X⟧) ^ m • (B * A), ?_, by simp [constantCoeffMatrix_smul, a, o, j, add_smul, add_comm, -RingHom.mapMatrix_apply]⟩
      simp only [pow_succ u, map_mul, b, i, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
      exact Matrix.ext fun i k => by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  obtain ⟨B, i, j⟩ := this k
  obtain ⟨t, f⟩ := (mem_scalarModPowSubgroup_succ_iff_scalar o (by simp [a]) i).1 e
  exact (mem_scalarModPowSubgroup_succ_iff_scalar o a b).2 ⟨(k : F)⁻¹ * t, by rw [mul_smul, ← f, j, inv_smul_smul₀ (Nat.cast_ne_zero.2 n)]⟩
theorem mem_scalarModPowSubgroup_succ_iff_coeff (o : Fin g ⊕ Fin g) : u ∈ scalarModPowSubgroup ρ (m + 1) ↔ coeff 0 (ρ u o o) = 1 ∧ ∀ i k, ∀ j < m + 1, coeff j (ρ u i k) = if i = k then coeff j (ρ u o o) else 0 := by
  refine ⟨fun ⟨c, A, a, b⟩ => ⟨by simp [b, a], fun i k j l => ?_⟩, fun ⟨a, b⟩ => ?_⟩
  · by_cases h : i = k <;> simp [b, h, coeff_X_pow_mul', l.not_ge]
  · choose B e using fun i k => (X_pow_dvd_iff (φ := (ρ u - ρ u o o • 1) i k)).2 fun j l => by by_cases h : i = k <;> simp [b _ k j l, h]
    exact ⟨_, B, by simpa using a, sub_eq_iff_eq_add'.1 (Matrix.ext e)⟩
theorem eq_smul_one_of_forall_mem_scalarModPowSubgroup (o : Fin g ⊕ Fin g) (h : ∀ m, u ∈ scalarModPowSubgroup ρ m) : ρ u = ρ u o o • 1 := by
  ext i k j
  rw [((mem_scalarModPowSubgroup_succ_iff_coeff o).1 (h (j + 1))).2 i k j j.lt_succ_self]
  by_cases h : i = k <;> simp [h]
theorem isClosed_scalarModPowSubgroup [TopologicalSpace F] [T2Space F] [TopologicalSpace Γ] (o : Fin g ⊕ Fin g) (h : ∀ i k j, Continuous fun u => coeff j (ρ u i k)) : IsClosed (scalarModPowSubgroup ρ (m + 1) : Set Γ) := by
  rw [show (scalarModPowSubgroup ρ (m + 1) : Set Γ) = {u | _} from Set.ext fun _ => mem_scalarModPowSubgroup_succ_iff_coeff o]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_eq (h _ _ _) continuous_const).inter (isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (h _ _ _) ?_)
  split_ifs
  exacts [h _ _ _, continuous_const]
end ProPGrothendieck.MarkedExtensions₂.B
