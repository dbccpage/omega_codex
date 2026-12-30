import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.KernelBounds
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.Parabolic

set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
namespace GeneralLinearForms.Arcs.ParabolicDescent
variable {E : Type} [Field E] [NumberField E] {r r' n : ℕ}

open KernelSupportBounds (Int' unit_int)

section
variable {R : Type}
def b11 (X : Matrix (Fin (r + r')) (Fin (r + r')) R) : Matrix (Fin r) (Fin r) R := X.submatrix (Fin.castAdd r') (Fin.castAdd r')
def b12 (X : Matrix (Fin (r + r')) (Fin (r + r')) R) : Matrix (Fin r) (Fin r') R := X.submatrix (Fin.castAdd r') (Fin.natAdd r)
def b21 (X : Matrix (Fin (r + r')) (Fin (r + r')) R) : Matrix (Fin r') (Fin r) R := X.submatrix (Fin.natAdd r) (Fin.castAdd r')
def b22 (X : Matrix (Fin (r + r')) (Fin (r + r')) R) : Matrix (Fin r') (Fin r') R := X.submatrix (Fin.natAdd r) (Fin.natAdd r)

theorem b_blocks (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin r) (Fin r') R) (C : Matrix (Fin r') (Fin r) R) (D : Matrix (Fin r') (Fin r') R) :
    b11 (blocks A B C D) = A ∧ b12 (blocks A B C D) = B ∧ b21 (blocks A B C D) = C ∧ b22 (blocks A B C D) = D := by
  obtain ⟨h1, h2, h3, h4⟩ := Constant.blocks_apply A B C D
  exact ⟨Matrix.ext h1, Matrix.ext h2, Matrix.ext h3, Matrix.ext h4⟩

theorem blocks_b (X : Matrix (Fin (r + r')) (Fin (r + r')) R) : blocks (b11 X) (b12 X) (b21 X) (b22 X) = X := by
  obtain ⟨A, B, C, D, rfl⟩ := Constant.exists_blocks X
  obtain ⟨h1, h2, h3, h4⟩ := b_blocks A B C D
  rw [h1, h2, h3, h4]

variable [CommRing R]
theorem trace_blocks (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin r) (Fin r') R) (C : Matrix (Fin r') (Fin r) R) (D : Matrix (Fin r') (Fin r') R) :
    (blocks A B C D).trace = A.trace + D.trace := by
  obtain ⟨h1, -, -, h4⟩ := Constant.blocks_apply A B C D
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_add, h1, h4]

theorem trace_par (X : Matrix (Fin (r + r')) (Fin (r + r')) R) (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin r) (Fin r') R) (D : Matrix (Fin r') (Fin r') R) :
    (X * blocks A B 0 D).trace = (b11 X * A).trace + (b21 X * B).trace + (b22 X * D).trace := by
  conv_lhs => rw [← blocks_b X]
  rw [Constant.blocks_mul, trace_blocks, Matrix.mul_zero, add_zero, trace_add, add_assoc]

theorem coe_par (m : GL (Fin r) R × GL (Fin r') R) (t : Fin r × Fin r' → R) :
    (levi m * radical t).1 = blocks m.1.1 (m.1.1 * of t.curry) 0 m.2.1 := by
  rw [Units.val_mul, Constant.coe_levi, Constant.coe_radical, Constant.blocks_mul]
  simp

theorem unit_blocks {X : Matrix (Fin (r + r')) (Fin (r + r')) R} (h : IsUnit X) (h0 : b21 X = 0) : IsUnit (b11 X) ∧ IsUnit (b22 X) := by
  obtain ⟨g, rfl⟩ := h
  obtain ⟨m, t, rfl⟩ := Constant.exists_parabolic (g := g) (by rw [← h0]; exact (blocks_b _).symm)
  rw [coe_par, (b_blocks _ _ _ _).1, (b_blocks _ _ _ _).2.2.2]
  exact ⟨m.1.isUnit, m.2.isUnit⟩
end

theorem exists_one {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {K U : Set V} (hK : IsCompact K) (hU : IsOpen U)
    (h : K ⊆ U) : ∃ φ : V → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧ ∀ x ∈ K, φ x = 1 := by
  obtain ⟨L, hL, h1, h2⟩ := exists_compact_between hK hU h
  obtain ⟨f, hf, -, hs, he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hK.isClosed h1
  have hsub : tsupport (fun x => (f x : ℂ)) ⊆ L := closure_minimal (fun x hx => interior_subset (hs ▸ by simpa using hx)) hL.isClosed
  exact ⟨fun x => f x, Complex.ofRealCLM.contDiff.comp hf, hL.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans h2,
    fun x hx => by simp [(he x).1 hx]⟩

theorem exists_bump {K : Set (RealMat r r E)} (hK : IsCompact K) (h : ∀ x ∈ K, IsUnit (of x.curry)) : ∃ φ, Bump φ ∧ ∀ x ∈ K, φ x = 1 := by
  have hU : IsOpen {x : RealMat r r E | IsUnit (of x.curry)} := by
    simp only [Matrix.isUnit_iff_isUnit_det]
    exact (Units.isOpen (R := mixedEmbedding.mixedSpace E)).preimage KernelSupportBounds.continuous_matrixOf_curry.matrix_det
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_one hK hU h
  exact ⟨φ, ⟨h1, h2, h3⟩, h4⟩

def Cut (Ω : Set (GA (r + r') E)) (φ : RealMat (r + r') (r + r') E → ℂ) (φ₁ : RealMat r r E → ℂ) (φ₂ : RealMat r' r' E → ℂ) (Φ : Mat r r' E → ℂ) : Prop :=
  ∀ κ ∈ Ω, ∀ κ' ∈ Ω, ∀ (A : Mat r r E) (B : Mat r r' E) (D : Mat r' r' E), cellTest φ ∅ 1 0 (κ⁻¹.1 * blocks A B 0 D * κ'.1) ≠ 0 →
    cellTest φ₁ ∅ 1 0 A = 1 ∧ cellTest φ₂ ∅ 1 0 D = 1 ∧ Φ B = 1 ∧ Int' A ∧ Int' D

theorem exists_cut {Ω : Set (GA (r + r') E)} (hΩ : IsCompact Ω) (hu : Ω ⊆ (unitsOff (r + r') ∅ : Subgroup (GA (r + r') E)))
    {φ : RealMat (r + r') (r + r') E → ℂ} (hφ : Bump φ) : ∃ φ₁ φ₂ Φ, Bump φ₁ ∧ Bump φ₂ ∧ IsBruhat Φ ∧ Cut Ω φ φ₁ φ₂ Φ := by
  let Q : (GA (r + r') E × GA (r + r') E) × RealMat (r + r') (r + r') E → Matrix (Fin (r + r')) (Fin (r + r')) (mixedEmbedding.mixedSpace E) :=
    fun q => (compArch q.1.1).1 * of q.2.curry * (compArch q.1.2⁻¹).1
  have hQ : Continuous Q := ((Units.continuous_val.comp (continuous_compArch.comp continuous_fst.fst)).matrix_mul
    (KernelSupportBounds.continuous_matrixOf_curry.comp continuous_snd)).matrix_mul (Units.continuous_val.comp (continuous_compArch.comp continuous_fst.snd.inv))
  have hK : IsCompact (Q '' ((Ω ×ˢ Ω) ×ˢ tsupport φ) ∩ {X | b21 X = 0}) :=
    (((hΩ.prod hΩ).prod hφ.2.1).image hQ).inter_right (isClosed_eq (continuous_id.matrix_submatrix _ _) continuous_const)
  have hun : ∀ X ∈ Q '' ((Ω ×ˢ Ω) ×ˢ tsupport φ) ∩ {X | b21 X = 0}, IsUnit (b11 X) ∧ IsUnit (b22 X) := by
    rintro _ ⟨⟨q, hq, rfl⟩, h0⟩
    exact unit_blocks (((Units.isUnit _).mul (hφ.2.2 _ hq.2)).mul (Units.isUnit _)) h0
  obtain ⟨φ₁, b₁, h₁⟩ := exists_bump (hK.image (f := fun X => Constant.flat (b11 X))
    (Constant.continuous_flat.comp (continuous_id.matrix_submatrix _ _))) (by rintro _ ⟨X, hX, rfl⟩; exact (hun X hX).1)
  obtain ⟨φ₂, b₂, h₂⟩ := exists_bump (hK.image (f := fun X => Constant.flat (b22 X))
    (Constant.continuous_flat.comp (continuous_id.matrix_submatrix _ _))) (by rintro _ ⟨X, hX, rfl⟩; exact (hun X hX).2)
  obtain ⟨φ₃, s₃, c₃, -, h₃⟩ := exists_one (V := RealMat r r' E) (hK.image (f := fun X => Constant.flat (b12 X))
    (Constant.continuous_flat.comp (continuous_id.matrix_submatrix _ _))) isOpen_univ (Set.subset_univ _)
  refine ⟨φ₁, φ₂, cellTest φ₃ ∅ 1 0, b₁, b₂,
    Grand.Jacquet.bruhat_cellTest (S := ∅) (A := 0) (fun v _ i j => by simp) one_pos (c₃.toSchwartzMap s₃), fun κ hκ κ' hκ' A B D h => ?_⟩
  set X : Mat (r + r') (r + r') E := κ⁻¹.1 * blocks A B 0 D * κ'.1 with hX
  have hP : blocks A B 0 D = κ.1 * X * κ'⁻¹.1 := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [KernelSupportBounds.cell_eq] at h
  have hi : Int' X := by by_contra h'; exact h (if_neg h')
  rw [if_pos hi] at h
  have hiP : Int' (blocks A B 0 D) := hP ▸ ((unit_int (hu hκ)).mul hi).mul (unit_int (inv_mem (hu hκ')))
  obtain ⟨e1, e2, -, e4⟩ := Constant.blocks_apply A B 0 D
  have hA : Int' A := fun i j => e1 i j ▸ hiP _ _
  have hB : ∀ i j, B i j ∈ integral E := fun i j => e2 i j ▸ hiP _ _
  have hD : Int' D := fun i j => e4 i j ▸ hiP _ _
  have hq : Q ((κ, κ'), realMat X) = blocks (A.map arch) (B.map arch) 0 (D.map arch) := by
    rw [← Matrix.map_zero arch (map_zero _), ← Constant.map_blocks, hP, Matrix.map_mul, Matrix.map_mul]; rfl
  obtain ⟨f1, f2, f3, f4⟩ := b_blocks (A.map arch) (B.map arch) 0 (D.map arch)
  have hm : blocks (A.map arch) (B.map arch) 0 (D.map arch) ∈ Q '' ((Ω ×ˢ Ω) ×ˢ tsupport φ) ∩ {X | b21 X = 0} :=
    ⟨⟨((κ, κ'), realMat X), ⟨⟨hκ, hκ'⟩, subset_tsupport _ h⟩, hq⟩, f3⟩
  refine ⟨?_, ?_, ?_, hA, hD⟩
  · rw [KernelSupportBounds.cell_eq, if_pos hA]; exact h₁ _ ⟨_, hm, by beta_reduce; rw [f1]; rfl⟩
  · rw [KernelSupportBounds.cell_eq, if_pos hD]; exact h₂ _ ⟨_, hm, by beta_reduce; rw [f4]; rfl⟩
  · unfold cellTest
    rw [if_pos (show Grand.Jacquet.InCell ∅ 1 0 B from fun i j v => by simpa using mem_integral.1 (hB i j) v)]
    exact h₃ _ ⟨_, hm, by beta_reduce; rw [f2]; rfl⟩

theorem val_ne (x : GA r E) (v : Place E) : Valued.v (ev v x.1.det) ≠ 0 := by
  have h : Valued.v (ev v x.1.det) * Valued.v (ev v x⁻¹.1.det) = 1 := by rw [← map_mul, ← map_mul, KernelSupportBounds.det_inv, map_one, map_one]
  exact left_ne_zero_of_mul_eq_one h

theorem ord_nonneg {x : GA r E} {v : Place E} (h : ‖ev v x.1.det‖ ≤ 1) : 0 ≤ ordAt (ev v x.1.det) := by
  rw [← zpow_zero (pnorm v : ℝ), norm_le_zpow_iff] at h
  rw [ordAt, neg_nonneg, WithZero.log_le_iff_le_exp (val_ne x v)]
  exact h

theorem finite_chi (c : Place E → ℂ) (x : GA r E) : (Function.mulSupport fun v => c v ^ (ordAt (ev v x.1.det)).toNat).Finite := by
  have h := eventually_norm_le x⁻¹.1.det
  rw [eventually_cofinite] at h
  refine h.subset fun v hv h1 => hv ?_
  have h2 := ord_nonneg h1
  have h3 : ordAt (ev v x.1.det) + ordAt (ev v x⁻¹.1.det) = 0 := by
    rw [ordAt, ordAt, ← neg_add, ← WithZero.log_mul (val_ne _ v) (val_ne _ v), ← map_mul, ← map_mul, KernelSupportBounds.det_inv]; simp
  show c v ^ _ = 1
  rw [Int.toNat_eq_zero.2 (by omega), pow_zero]

theorem det_par (m : Levi r r' E) (t : Rad r r' E) :
    GeneralLinearGroup.det (levi m * radical t) = GeneralLinearGroup.det m.1 * GeneralLinearGroup.det m.2 := by
  rw [map_mul, Constant.det_levi, Constant.det_radical, mul_one]

theorem chi_par (c : Place E → ℂ) {m : Levi r r' E} (t : Rad r r' E) (h₁ : Int' m.1.1) (h₂ : Int' m.2.1) :
    chi c (levi m * radical t) = chi c m.1 * chi c m.2 := by
  have e : (levi m * radical t).1.det = m.1.1.det * m.2.1.det := congrArg Units.val (det_par m t)
  unfold chi
  rw [← finprod_mul_distrib (finite_chi c _) (finite_chi c _)]
  congr 1; funext v
  rw [← pow_add, ← Int.toNat_add (ord_nonneg (mem_integral.1 h₁.det v)) (ord_nonneg (mem_integral.1 h₂.det v)), e, map_mul]
  simp only [ordAt]
  rw [map_mul, WithZero.log_mul (val_ne _ v) (val_ne _ v), neg_add]

theorem power_par (R : ℂ) (m : Levi r r' E) (t : Rad r r' E) : power R (levi m * radical t) = power R m.1 * power R m.2 := by
  have : detPos (levi m * radical t) = detPos m.1 + detPos m.2 := by
    unfold detPos
    rw [det_par, QuotientGroup.mk_mul, pos_mul]
  simp only [power, this, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem inversion {Φ : Mat n n E → ℂ} (h : IsBruhat Φ) (X : Mat n n E) :
    Φ X = ∫ y : Fin n × Fin n → Adele E, hat Φ (of y.curry) * psi (of y.curry * X).trace := by
  have := Grand.Jacquet.tilde_tilde h (-X)
  rw [neg_neg, Grand.Jacquet.tilde, Grand.Edge.hat_eq] at this
  rw [← this, ← Grand.Edge.integral_reindex (Equiv.prodComm (Fin n) (Fin n))]
  congr 1; funext y
  congr 3
  rw [transpose_neg, Matrix.neg_mul, trace_neg, neg_neg, ← trace_transpose, transpose_mul, transpose_transpose]
  rfl

end GeneralLinearForms.Arcs.ParabolicDescent
