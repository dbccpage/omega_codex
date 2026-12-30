import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.LieTheory.WignerLemma.ChevalleyEilenberg
section
open Matrix
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
structure RealCartanDecompositionBases (ι ν κ : Type) [Fintype ι] [Fintype ν] [LinearOrder ν] [Fintype κ] where
  X : κ → Matrix ι ι ℂ
  Y : ν → Matrix ι ι ℂ
  c : κ → Matrix ν ν ℝ
  c_anti : ∀ a, (c a)ᵀ = -c a
  brXY : ∀ a j, X a * Y j - Y j * X a = ∑ i, (c a i j : ℂ) • Y i
  brYY : ∀ i j, Y i * Y j - Y j * Y i = ∑ a, (c a i j : ℂ) • X a
  yc : ν → Matrix ι ι ℂ →ₗ[ℝ] ℝ
  dec : ∀ Z, ∃ x : κ → ℝ, Z = ∑ i, (yc i Z : ℂ) • Y i + ∑ a, (x a : ℂ) • X a
  ycY : ∀ i j, yc i (Y j) = if i = j then 1 else 0
  ycX : ∀ i a, yc i (X a) = 0
  bracketXX : ∀ i a b, yc i (X a * X b - X b * X a) = 0
def IsRealLieHom {ι A : Type} [Fintype ι] [Ring A] [Algebra ℂ A] (D : Matrix ι ι ℂ →ₗ[ℝ] A) : Prop :=
  ∀ X Y, D (X * Y - Y * X) = D X * D Y - D Y * D X
def holomorphicPartMatrix {ι A : Type} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A] (D : Matrix ι ι ℂ →ₗ[ℝ] A) : Matrix ι ι A :=
  of fun a b => (1 / 2 : ℂ) • (D (single a b 1) - Complex.I • D (Complex.I • single a b 1))
def antiholomorphicPartMatrix {ι A : Type} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A] (D : Matrix ι ι ℂ →ₗ[ℝ] A) : Matrix ι ι A :=
  of fun a b => (1 / 2 : ℂ) • (D (single a b 1) + Complex.I • D (Complex.I • single a b 1))
variable {ι ν κ δ V : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [LinearOrder ν] [Fintype κ]
  [Fintype δ] [DecidableEq δ] [AddCommGroup V] [Module ℂ V]
def RealCartanDecompositionBases.Inv (B : RealCartanDecompositionBases ι ν κ) (D : Matrix ι ι ℂ →ₗ[ℝ] Module.End ℂ V) (dW : Matrix ι ι ℂ →ₗ[ℝ] Matrix δ δ ℂ)
    (c : Finset ν × δ → V) : Prop := ∀ a,
  matrixTensorOperator (1 : Matrix (Finset ν × δ) (Finset ν × δ) ℂ) (D (B.X a)) c +
    matrixTensorOperator ((1 : Matrix (Finset ν) (Finset ν) ℂ) ⊗ₖ dW (B.X a) + dLam ((B.c a).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) 1 c = 0
def RealCartanDecompositionBases.d (B : RealCartanDecompositionBases ι ν κ) (D : Matrix ι ι ℂ →ₗ[ℝ] Module.End ℂ V) (dW : Matrix ι ι ℂ →ₗ[ℝ] Matrix δ δ ℂ)
    (c : Finset ν × δ → V) : Finset ν × δ → V :=
  ∑ i, (matrixTensorOperator (eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) (D (B.Y i)) c + matrixTensorOperator (eps ℂ i ⊗ₖ dW (B.Y i)) 1 c)
def W1 : Prop := ∀ (ι ν κ δ V : Type) [Fintype ι] [DecidableEq ι] [Fintype ν] [LinearOrder ν] [Fintype κ]
  [Fintype δ] [DecidableEq δ] [AddCommGroup V] [Module ℂ V] (B : RealCartanDecompositionBases ι ν κ)
  (D : Matrix ι ι ℂ →ₗ[ℝ] Module.End ℂ V) (dW : Matrix ι ι ℂ →ₗ[ℝ] Matrix δ δ ℂ), IsRealLieHom D → IsRealLieHom dW →
  (∀ c, B.Inv D dW c → B.d D dW c = 0) → ∀ c, B.Inv D dW c → ∀ (m : ℕ) (S : Finset ν) (p : δ),
    ((holomorphicPartMatrix D) ^ m).trace (c (S, p)) = ∑ q, ((-(holomorphicPartMatrix dW)ᵀ) ^ m).trace p q • c (S, q) ∧
    ((antiholomorphicPartMatrix D) ^ m).trace (c (S, p)) = ∑ q, ((-(antiholomorphicPartMatrix dW)ᵀ) ^ m).trace p q • c (S, q)
end UnitaryBaseChange
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {ι ν κ C : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [LinearOrder ν] [Fintype κ]
  [AddCommGroup C] [Module ℂ C]
abbrev R (C : Type) [AddCommGroup C] [Module ℂ C] := Module.End ℂ C
abbrev ComplexSquareMatrix₂ (ι : Type) := Matrix ι ι ℂ
def adM (Z : ComplexSquareMatrix₂ ι) : ComplexSquareMatrix₂ ι →ₗ[ℝ] ComplexSquareMatrix₂ ι where
  toFun A := Z * A - A * Z
  map_add' A A' := by simp [mul_add, add_mul]; abel
  map_smul' r A := by simp [smul_sub]
variable (B : RealCartanDecompositionBases ι ν κ) (θ : ComplexSquareMatrix₂ ι →ₗ[ℝ] R C) (E I : ν → R C)
def lam (a : κ) : R C := ∑ k, ∑ l, (B.c a k l : ℂ) • (E k * I l)
def Inv (c : C) : Prop := ∀ a, θ (B.X a) c + lam B E I a c = 0
def thp (Z : ComplexSquareMatrix₂ ι) (ψ : ComplexSquareMatrix₂ ι →ₗ[ℝ] C) : ComplexSquareMatrix₂ ι →ₗ[ℝ] C :=
  (θ Z).restrictScalars ℝ ∘ₗ ψ - ψ ∘ₗ adM Z
def Inv' (ψ : ComplexSquareMatrix₂ ι →ₗ[ℝ] C) : Prop := ∀ a, thp θ (B.X a) ψ + (lam B E I a).restrictScalars ℝ ∘ₗ ψ = 0
def ceDifferential (c : C) : C := ∑ i, E i (θ (B.Y i) c)
def ddW' (ψ : ComplexSquareMatrix₂ ι →ₗ[ℝ] C) : ComplexSquareMatrix₂ ι →ₗ[ℝ] C := ∑ i, (E i).restrictScalars ℝ ∘ₗ thp θ (B.Y i) ψ
def hh (c : C) : ComplexSquareMatrix₂ ι →ₗ[ℝ] C := ∑ i, (B.yc i).smulRight (I i c)
variable {B θ E I}
theorem ofReal_smul_matrix_eq_smul (x : ℝ) (M : ComplexSquareMatrix₂ ι) : (x : ℂ) • M = x • M := by ext; simp [Complex.real_smul]
theorem th_r (x : ℝ) (M : ComplexSquareMatrix₂ ι) : θ ((x : ℂ) • M) = (x : ℂ) • θ M := by
  rw [ofReal_smul_matrix_eq_smul, map_smul, Complex.coe_smul]
theorem yc_real_smul (j : ν) (x : ℝ) (M : ComplexSquareMatrix₂ ι) : B.yc j ((x : ℂ) • M) = x * B.yc j M := by
  rw [ofReal_smul_matrix_eq_smul, map_smul, smul_eq_mul]
theorem yc_commutator_Y_Y (i j k : ν) : B.yc j (B.Y i * B.Y k - B.Y k * B.Y i) = 0 := by
  rw [B.brYY, map_sum]; simp [yc_real_smul, B.ycX]
theorem yc_commutator_X_Y (j i : ν) (a : κ) : B.yc j (B.X a * B.Y i - B.Y i * B.X a) = B.c a j i := by
  rw [B.brXY, map_sum]; simp [yc_real_smul, B.ycY]
variable (hc : CanonicalAnticommutationRelations₂ E I) (hE : ∀ Z i, θ Z * E i = E i * θ Z) (hI : ∀ Z i, θ Z * I i = I i * θ Z)
include hc in
theorem lam_I (a : κ) (j : ν) : lam B E I a * I j - I j * lam B E I a = -∑ l, (B.c a j l : ℂ) • I l := by
  simp only [lam, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_sub_distrib,
    ← smul_sub]
  have : ∀ k l, E k * I l * I j - I j * (E k * I l) = -(if j = k then I l else 0) := by
    intro k l
    rw [← mul_assoc, hc.ie, sub_mul, mul_assoc, hc.ii l j]; split_ifs <;> simp <;> noncomm_ring
  simp only [this, smul_neg, smul_ite, smul_zero, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]; simp
include hc hI in
theorem h_inv {c : C} (h : Inv B θ E I c) : Inv' B θ E I (hh B I c) := by
  intro a; ext A
  obtain ⟨x, hx⟩ := B.dec A
  have e1 : B.X a * A - A * B.X a = ∑ j, (B.yc j A : ℂ) • (B.X a * B.Y j - B.Y j * B.X a) +
      ∑ b, (x b : ℂ) • (B.X a * B.X b - B.X b * B.X a) := by
    conv_lhs => rw [hx]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, smul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]; abel
  have e2 : ∀ l, B.yc l (B.X a * A - A * B.X a) = ∑ j, B.yc j A * B.c a l j := by
    intro l; rw [e1, map_add, map_sum, map_sum]; simp [yc_real_smul, yc_commutator_X_Y, B.bracketXX]
  have hA : ∀ A, hh B I c A = ∑ j, (B.yc j A : ℂ) • I j c := fun A => by
    simp [hh, LinearMap.sum_apply, Complex.coe_smul]
  have t : ∀ j, θ (B.X a) (I j c) + lam B E I a (I j c) = -∑ l, (B.c a j l : ℂ) • I l c := by
    intro j
    have e3 : lam B E I a (I j c) = I j (lam B E I a c) + (lam B E I a * I j - I j * lam B E I a) c := by simp
    rw [← Module.End.mul_apply, hI, Module.End.mul_apply, eq_neg_of_add_eq_zero_left (h a), map_neg, e3, lam_I hc]
    simp
  have L1 : ∑ j, (B.yc j A : ℂ) • (θ (B.X a) (I j c) + lam B E I a (I j c)) =
      -∑ l, ∑ j, ((B.yc j A * B.c a j l : ℝ) : ℂ) • I l c := by
    simp only [t, smul_neg, Finset.smul_sum, smul_smul, Finset.sum_neg_distrib, Complex.ofReal_mul]
    rw [Finset.sum_comm]
  have L2 : ∑ l, ((∑ j, B.yc j A * B.c a l j : ℝ) : ℂ) • I l c = ∑ l, ∑ j, ((B.yc j A * B.c a l j : ℝ) : ℂ) • I l c := by
    simp [Finset.sum_smul]
  have key : ∀ l j, ((B.yc j A * B.c a j l : ℝ) : ℂ) • I l c + ((B.yc j A * B.c a l j : ℝ) : ℂ) • I l c = 0 := by
    intro l j
    have := congrFun (congrFun (B.c_anti a) l) j
    simp only [transpose_apply, neg_apply] at this
    rw [← add_smul, this]; simp
  simp only [thp, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    LinearMap.zero_apply, adM, LinearMap.coe_mk, AddHom.coe_mk, hA, map_sum, map_smul, e2]
  rw [sub_add_eq_add_sub, ← Finset.sum_add_distrib]
  simp only [← smul_add]
  rw [L1, L2, ← neg_add', ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, key, Finset.sum_const_zero, neg_zero]
end UnitaryBaseChange.ChevalleyEilenbergAlgebra
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {ι ν κ C : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [LinearOrder ν] [Fintype κ]
  [AddCommGroup C] [Module ℂ C]
variable {B : RealCartanDecompositionBases ι ν κ} {θ : ComplexSquareMatrix₂ ι →ₗ[ℝ] R C} {E I : ν → R C}
def ac (θ : ComplexSquareMatrix₂ ι →ₗ[ℝ] R C) (c : C) : ComplexSquareMatrix₂ ι →ₗ[ℝ] C where
  toFun A := θ A c
  map_add' A A' := by simp
  map_smul' r A := by simp
variable (hc : CanonicalAnticommutationRelations₂ E I) (hE : ∀ Z i, θ Z * E i = E i * θ Z) (hI : ∀ Z i, θ Z * I i = I i * θ Z)
theorem hA (c : C) (A : ComplexSquareMatrix₂ ι) : hh B I c A = ∑ j, (B.yc j A : ℂ) • I j c := by
  simp [hh, LinearMap.sum_apply, Complex.coe_smul]
include hc hI in
theorem cartan_homotopy_formula {c : C} (h : Inv B θ E I c) : ddW' B θ E (hh B I c) + hh B I (ceDifferential B θ E c) = ac θ c := by
  ext A
  obtain ⟨x, hx⟩ := B.dec A
  have e1 : ∀ i, B.Y i * A - A * B.Y i = ∑ k, (B.yc k A : ℂ) • (B.Y i * B.Y k - B.Y k * B.Y i) -
      ∑ b, (x b : ℂ) • (B.X b * B.Y i - B.Y i * B.X b) := by
    intro i
    conv_lhs => rw [hx]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, smul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]; abel
  have e2 : ∀ i j, B.yc j (B.Y i * A - A * B.Y i) = -∑ b, x b * B.c b j i := by
    intro i j; rw [e1, map_sub, map_sum, map_sum]; simp [yc_real_smul, yc_commutator_X_Y, yc_commutator_Y_Y]
  have T1 : ∀ i j, E i (θ (B.Y i) ((B.yc j A : ℂ) • I j c)) + (B.yc j A : ℂ) • I j (E i (θ (B.Y i) c)) =
      if i = j then (B.yc j A : ℂ) • θ (B.Y i) c else 0 := by
    intro i j
    have : E i * I j + I j * E i = if i = j then 1 else 0 := by
      rw [hc.ie j i]; by_cases k : i = j
      · subst k; simp
      · simp [k, Ne.symm k]
    rw [map_smul, map_smul, ← smul_add, ← Module.End.mul_apply (θ _), hI, Module.End.mul_apply,
      ← Module.End.mul_apply (E i), ← Module.End.mul_apply (I j), ← LinearMap.add_apply, this]
    split_ifs <;> simp
  have lx : ∑ b, (x b : ℂ) • lam B E I b c = -∑ i, E i (∑ j, ((∑ b, x b * B.c b j i : ℝ) : ℂ) • I j c) := by
    simp only [lam, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sum, map_smul, Finset.smul_sum,
      smul_smul, Finset.sum_smul, Complex.ofReal_sum, Complex.ofReal_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    have := congrFun (congrFun (B.c_anti b) j) i
    simp only [transpose_apply, Matrix.neg_apply] at this
    rw [← neg_smul, this]; push_cast; ring_nf
  have hθ : θ A c = ∑ j, (B.yc j A : ℂ) • θ (B.Y j) c + ∑ b, (x b : ℂ) • θ (B.X b) c := by
    conv_lhs => rw [hx]
    simp [map_sum, th_r, LinearMap.sum_apply]
  have h2 : ∑ b, (x b : ℂ) • θ (B.X b) c = -∑ b, (x b : ℂ) • lam B E I b c := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [eq_neg_of_add_eq_zero_left (h b), smul_neg]
  have P1 : ddW' B θ E (hh B I c) A = ∑ i, E i (θ (B.Y i) (∑ j, (B.yc j A : ℂ) • I j c)) -
      ∑ i, E i (∑ j, ((-∑ b, x b * B.c b j i : ℝ) : ℂ) • I j c) := by
    simp only [ddW', LinearMap.sum_apply, LinearMap.comp_apply, thp, LinearMap.sub_apply, LinearMap.coe_restrictScalars,
      adM, LinearMap.coe_mk, AddHom.coe_mk, hA, e2]
    simp only [map_sub, Finset.sum_sub_distrib]
  have P2 : hh B I (ceDifferential B θ E c) A = ∑ j, (B.yc j A : ℂ) • I j (∑ i, E i (θ (B.Y i) c)) := by rw [hA, ceDifferential]
  have P3 : ∑ i, E i (θ (B.Y i) (∑ j, (B.yc j A : ℂ) • I j c)) + ∑ j, (B.yc j A : ℂ) • I j (∑ i, E i (θ (B.Y i) c)) =
      ∑ j, (B.yc j A : ℂ) • θ (B.Y j) c := by
    simp only [map_sum, Finset.smul_sum]
    rw [Finset.sum_comm (f := fun j i => (B.yc j A : ℂ) • I j (E i (θ (B.Y i) c))), ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, T1, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [LinearMap.add_apply, P1, P2, sub_add_eq_add_sub, P3]
  simp only [ac, LinearMap.coe_mk, AddHom.coe_mk, hθ, h2, lx, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib,
    map_neg, neg_neg, sub_neg_eq_add]
include hc hI in
theorem nu_zero (hyp : ∀ c, Inv B θ E I c → ceDifferential B θ E c = 0) (N : (ComplexSquareMatrix₂ ι →ₗ[ℝ] C) →+ C)
    (h1 : ∀ Z ψ, N (thp θ Z ψ) = θ Z (N ψ)) (h2 : ∀ i ψ, N ((E i).restrictScalars ℝ ∘ₗ ψ) = E i (N ψ))
    (h3 : ∀ a ψ, N ((lam B E I a).restrictScalars ℝ ∘ₗ ψ) = lam B E I a (N ψ)) {c : C} (h : Inv B θ E I c) :
    N (ac θ c) = 0 := by
  have i1 : Inv B θ E I (N (hh B I c)) := by
    intro a
    rw [← h1, ← h3, ← map_add, h_inv hc hI h a, map_zero]
  rw [← cartan_homotopy_formula hc hI h, hyp c h, map_add]
  have : hh B I 0 = 0 := by ext; simp [hA]
  rw [this, map_zero, add_zero, ddW', map_sum]
  simp only [h2, h1]
  exact hyp _ i1
end UnitaryBaseChange.ChevalleyEilenbergAlgebra
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {ι C : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup C] [Module ℂ C]
def complexLinearPart {M : Type} [AddCommGroup M] [Module ℂ M] (F : ComplexSquareMatrix₂ ι →ₗ[ℝ] M) : ComplexSquareMatrix₂ ι →ₗ[ℂ] M where
  toFun A := (1 / 2 : ℂ) • (F A - Complex.I • F (Complex.I • A))
  map_add' A A' := by simp [smul_add, smul_sub]; abel
  map_smul' z A := by
    obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, z = x + y * Complex.I := ⟨z.re, z.im, (Complex.re_add_im z).symm⟩
    have e : ∀ B : ComplexSquareMatrix₂ ι, F (((x : ℂ) + y * Complex.I) • B) = (x : ℂ) • F B + (y : ℂ) • F (Complex.I • B) := fun B => by
      rw [add_smul, mul_smul, ofReal_smul_matrix_eq_smul, ofReal_smul_matrix_eq_smul, map_add, map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]
    have e2 : Complex.I • ((x : ℂ) + y * Complex.I) • A = ((x : ℂ) + y * Complex.I) • Complex.I • A := smul_comm _ _ _
    have e3 : F (Complex.I • Complex.I • A) = -F A := by rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
    rw [RingHom.id_apply, e, e2, e, e3]
    match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
abbrev RR (C : Type) [AddCommGroup C] [Module ℂ C] := Module.End ℂ C
def adT (T : RR C) (X : Matrix ι ι (RR C)) : Matrix ι ι (RR C) := of fun a b => T * X a b - X a b * T
theorem adT_mul_leibniz (T : RR C) (X Y : Matrix ι ι (RR C)) : adT T (X * Y) = adT T X * Y + X * adT T Y := by
  refine Matrix.ext fun a b => ?_; simp only [adT, of_apply, mul_apply, Matrix.add_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro c _; noncomm_ring
def sc (C : Type) [AddCommGroup C] [Module ℂ C] (M : ComplexSquareMatrix₂ ι) : Matrix ι ι (RR C) := M.map (algebraMap ℂ (RR C))
theorem adT_pow_eq_commutator (T : RR C) (M : ComplexSquareMatrix₂ ι) (P : Matrix ι ι (RR C)) (h : adT T P = sc C M * P - P * sc C M) (k : ℕ) :
    adT T (P ^ k) = sc C M * P ^ k - P ^ k * sc C M := by
  induction k with
  | zero => ext a b; simp [adT, one_apply, sc, mul_apply, Algebra.commutes]
  | succ k ih => rw [pow_succ, adT_mul_leibniz, ih, h]; noncomm_ring
theorem transpose_sc_mul (M : ComplexSquareMatrix₂ ι) (P : Matrix ι ι (RR C)) : (sc C M * P)ᵀ = Pᵀ * (sc C M)ᵀ := by
  refine Matrix.ext fun a b => ?_; simp [mul_apply, sc, Algebra.commutes]
theorem transpose_mul_sc (M : ComplexSquareMatrix₂ ι) (P : Matrix ι ι (RR C)) : (P * sc C M)ᵀ = (sc C M)ᵀ * Pᵀ := by
  refine Matrix.ext fun a b => ?_; simp [mul_apply, sc, Algebra.commutes]
def MatrixContraction (G : Matrix ι ι (RR C)) (Ψ : ι → ι → C) : C := ∑ a, ∑ b, G a b (Ψ a b)
theorem apply_FF_eq_add (T : RR C) (G : Matrix ι ι (RR C)) (Ψ : ι → ι → C) :
    T (MatrixContraction G Ψ) = MatrixContraction (adT T G) Ψ + MatrixContraction G fun a b => T (Ψ a b) := by
  simp [MatrixContraction, adT, map_sum, ← Finset.sum_add_distrib]
theorem FF_matrix_commutator (M : ComplexSquareMatrix₂ ι) (G : Matrix ι ι (RR C)) (Ψ : ι → ι → C) :
    MatrixContraction G (fun a b => ∑ c, M a c • Ψ c b - ∑ d, M d b • Ψ a d) = MatrixContraction ((sc C M)ᵀ * G - G * (sc C M)ᵀ) Ψ := by
  have h1 : ∑ a, ∑ b, G a b (∑ c, M a c • Ψ c b) = ∑ c, ∑ b, ((sc C M)ᵀ * G) c b (Ψ c b) := by
    simp only [map_sum, map_smul, mul_apply, transpose_apply, sc, map_apply, LinearMap.sum_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  have h2 : ∑ a, ∑ b, G a b (∑ d, M d b • Ψ a d) = ∑ a, ∑ d, (G * (sc C M)ᵀ) a d (Ψ a d) := by
    simp only [map_sum, map_smul, mul_apply, transpose_apply, sc, map_apply, LinearMap.sum_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  simp only [MatrixContraction, map_sub, Finset.sum_sub_distrib, h1, h2, Matrix.sub_apply, LinearMap.sub_apply]
theorem FF_equivariant (T : RR C) (M : ComplexSquareMatrix₂ ι) (P Q : Matrix ι ι (RR C)) (hP : adT T P = sc C M * P - P * sc C M)
    (hQ : adT T Q = Q * (sc C M)ᵀ - (sc C M)ᵀ * Q) (Ψ : ι → ι → C) :
    T (MatrixContraction (Pᵀ * Q) Ψ) = MatrixContraction (Pᵀ * Q) (fun a b => T (Ψ a b) - (∑ c, M a c • Ψ c b - ∑ d, M d b • Ψ a d)) := by
  have hPt : adT T Pᵀ = (adT T P)ᵀ := by ext; simp [adT]
  have : MatrixContraction (Pᵀ * Q) (fun a b => T (Ψ a b) - (∑ c, M a c • Ψ c b - ∑ d, M d b • Ψ a d)) =
      MatrixContraction (Pᵀ * Q) (fun a b => T (Ψ a b)) - MatrixContraction (Pᵀ * Q) (fun a b => ∑ c, M a c • Ψ c b - ∑ d, M d b • Ψ a d) := by
    simp [MatrixContraction, ← Finset.sum_sub_distrib]
  have hn : ∀ G : Matrix ι ι (RR C), MatrixContraction (-G) Ψ = -MatrixContraction G Ψ := fun G => by simp [MatrixContraction]
  have e : (Pᵀ * (sc C M)ᵀ - (sc C M)ᵀ * Pᵀ) * Q + Pᵀ * (Q * (sc C M)ᵀ - (sc C M)ᵀ * Q) =
      -((sc C M)ᵀ * (Pᵀ * Q) - Pᵀ * Q * (sc C M)ᵀ) := by noncomm_ring
  rw [this, FF_matrix_commutator, apply_FF_eq_add, adT_mul_leibniz, hPt, hP, hQ, Matrix.transpose_sub, transpose_sc_mul, transpose_mul_sc, e, hn]; abel
end UnitaryBaseChange.ChevalleyEilenbergAlgebra
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {ι ν κ C : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [LinearOrder ν] [Fintype κ]
  [AddCommGroup C] [Module ℂ C]
def LiePreservesCommutator (F : ComplexSquareMatrix₂ ι →ₗ[ℝ] RR C) : Prop := ∀ Z A, F (Z * A - A * Z) = F Z * F A - F A * F Z
theorem complexLinearPart_commutator {F : ComplexSquareMatrix₂ ι →ₗ[ℝ] RR C} (hF : LiePreservesCommutator F) (Z A : ComplexSquareMatrix₂ ι) :
    complexLinearPart F (Z * A - A * Z) = F Z * complexLinearPart F A - complexLinearPart F A * F Z := by
  have : Z * (Complex.I • A) - (Complex.I • A) * Z = Complex.I • (Z * A - A * Z) := by
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  show (1 / 2 : ℂ) • (F (Z * A - A * Z) - Complex.I • F (Complex.I • (Z * A - A * Z))) =
    F Z * ((1 / 2 : ℂ) • (F A - Complex.I • F (Complex.I • A))) - ((1 / 2 : ℂ) • (F A - Complex.I • F (Complex.I • A))) * F Z
  rw [← this, hF, hF]
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, smul_sub]
  abel
theorem commutator_single_eq_sum (Z : ComplexSquareMatrix₂ ι) (a b : ι) : Z * single a b 1 - single a b 1 * Z =
    ∑ c, Z c a • single c b (1 : ℂ) - ∑ d, Z b d • single a d (1 : ℂ) := by
  ext i j
  simp only [Matrix.sub_apply, mul_apply, single_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and, eq_comm]
theorem complexLinearPart_commutator_single {M : Type} [AddCommGroup M] [Module ℂ M] (F : ComplexSquareMatrix₂ ι →ₗ[ℝ] M) (Z : ComplexSquareMatrix₂ ι) (a b : ι) :
    complexLinearPart F (Z * single a b 1 - single a b 1 * Z) =
      ∑ c, Z c a • complexLinearPart F (single c b 1) - ∑ d, Z b d • complexLinearPart F (single a d 1) := by
  rw [commutator_single_eq_sum, map_sub, map_sum, map_sum]; simp only [map_smul]
def LL (F : ComplexSquareMatrix₂ ι →ₗ[ℝ] RR C) : Matrix ι ι (RR C) := of fun a b => complexLinearPart F (single a b 1)
def NegTransposeHolomorphicMatrix (F : ComplexSquareMatrix₂ ι →ₗ[ℝ] RR C) : Matrix ι ι (RR C) := of fun a b => -complexLinearPart F (single b a 1)
def HolomorphicPartOnMatrixUnits (ψ : ComplexSquareMatrix₂ ι →ₗ[ℝ] C) : ι → ι → C := fun a b => complexLinearPart ψ (single a b 1)
theorem sc_t (M : ComplexSquareMatrix₂ ι) : (sc C M)ᵀ = sc C Mᵀ := by ext; simp [sc]
theorem sc_neg (M : ComplexSquareMatrix₂ ι) : sc C (-M) = -sc C M := by ext; simp [sc]
variable {Lo Qo θ : ComplexSquareMatrix₂ ι →ₗ[ℝ] RR C}
theorem hcomm {F : ComplexSquareMatrix₂ ι →ₗ[ℝ] RR C} {T : RR C} (h : ∀ Z, F Z * T = T * F Z) (A : ComplexSquareMatrix₂ ι) :
    complexLinearPart F A * T = T * complexLinearPart F A := by
  simp only [complexLinearPart, LinearMap.coe_mk, AddHom.coe_mk, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, h]
theorem adL (hθ : ∀ Z, θ Z = Lo Z + Qo Z) (hL : LiePreservesCommutator Lo) (hLQ : ∀ Z W, Lo Z * Qo W = Qo W * Lo Z) (Z : ComplexSquareMatrix₂ ι) :
    adT (θ Z) (LL Lo) = sc C Zᵀ * LL Lo - LL Lo * sc C Zᵀ := by
  refine Matrix.ext fun a b => ?_
  have q : Qo Z * complexLinearPart Lo (single a b 1) = complexLinearPart Lo (single a b 1) * Qo Z :=
    (hcomm (fun W => hLQ W Z) _).symm
  simp only [adT, of_apply, hθ, add_mul, mul_add, q, LL]
  rw [show ∀ x y z : RR C, x + z - (y + z) = x - y from fun x y z => by abel, ← complexLinearPart_commutator hL, complexLinearPart_commutator_single]
  simp [mul_apply, sc, Algebra.smul_def, Finset.sum_sub_distrib, Algebra.commutes]
theorem adQ (hθ : ∀ Z, θ Z = Lo Z + Qo Z) (hQ : LiePreservesCommutator Qo) (hLQ : ∀ Z W, Lo Z * Qo W = Qo W * Lo Z) (Z : ComplexSquareMatrix₂ ι) :
    adT (θ Z) (NegTransposeHolomorphicMatrix Qo) = sc C (-Z) * NegTransposeHolomorphicMatrix Qo - NegTransposeHolomorphicMatrix Qo * sc C (-Z) := by
  refine Matrix.ext fun a b => ?_
  have q : Lo Z * complexLinearPart Qo (single b a 1) = complexLinearPart Qo (single b a 1) * Lo Z :=
    (hcomm (F := Qo) (T := Lo Z) (fun W => (hLQ Z W).symm) _).symm
  have e : ∀ x y z : RR C, -(x * y + z * x) - (-(x * y) + -(x * z)) = -(z * x - x * z) := fun x y z => by noncomm_ring
  simp only [adT, of_apply, hθ, add_mul, mul_add, mul_neg, neg_mul, q, NegTransposeHolomorphicMatrix]
  rw [e, ← complexLinearPart_commutator hQ, complexLinearPart_commutator_single]
  simp [mul_apply, sc, Algebra.smul_def, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Algebra.commutes]
theorem Ps_thp_eq_sub (ψ : ComplexSquareMatrix₂ ι →ₗ[ℝ] C) (Z : ComplexSquareMatrix₂ ι) (a b : ι) : HolomorphicPartOnMatrixUnits (thp θ Z ψ) a b =
    θ Z (HolomorphicPartOnMatrixUnits ψ a b) - (∑ c, Zᵀ a c • HolomorphicPartOnMatrixUnits ψ c b - ∑ d, Zᵀ d b • HolomorphicPartOnMatrixUnits ψ a d) := by
  have : HolomorphicPartOnMatrixUnits (thp θ Z ψ) a b = θ Z (HolomorphicPartOnMatrixUnits ψ a b) - complexLinearPart ψ (Z * single a b 1 - single a b 1 * Z) := by
    simp only [HolomorphicPartOnMatrixUnits, thp, complexLinearPart, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.coe_restrictScalars, adM, map_smul, map_sub, mul_smul_comm, smul_mul_assoc, smul_sub]
    module
  rw [this, complexLinearPart_commutator_single]; simp [HolomorphicPartOnMatrixUnits]
end UnitaryBaseChange.ChevalleyEilenbergAlgebra
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {ι ν κ C : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [LinearOrder ν] [Fintype κ]
  [AddCommGroup C] [Module ℂ C]
variable {Lo Qo θ : ComplexSquareMatrix₂ ι →ₗ[ℝ] RR C}
theorem matrixContraction_add (G : Matrix ι ι (RR C)) (Ψ Ψ' : ι → ι → C) : MatrixContraction G (Ψ + Ψ') = MatrixContraction G Ψ + MatrixContraction G Ψ' := by
  simp [MatrixContraction, Finset.sum_add_distrib]
theorem Ps_eq (ψ : ComplexSquareMatrix₂ ι →ₗ[ℝ] C) (a b : ι) :
    HolomorphicPartOnMatrixUnits ψ a b = (1 / 2 : ℂ) • (ψ (single a b 1) - Complex.I • ψ (Complex.I • single a b 1)) := rfl
theorem Ps_add (ψ ψ' : ComplexSquareMatrix₂ ι →ₗ[ℝ] C) : HolomorphicPartOnMatrixUnits (ψ + ψ') = HolomorphicPartOnMatrixUnits ψ + HolomorphicPartOnMatrixUnits ψ' := by
  funext a b; simp only [Pi.add_apply, Ps_eq, LinearMap.add_apply, smul_add, smul_sub]; module
theorem Ps_zero : HolomorphicPartOnMatrixUnits (0 : ComplexSquareMatrix₂ ι →ₗ[ℝ] C) = 0 := by
  funext a b; simp only [Ps_eq, LinearMap.zero_apply, smul_zero, sub_zero, Pi.zero_apply]
theorem matrixContraction_zero (G : Matrix ι ι (RR C)) : MatrixContraction G 0 = 0 := by simp [MatrixContraction]
def nu (Lo Qo : ComplexSquareMatrix₂ ι →ₗ[ℝ] RR C) (m : ℕ) : (ComplexSquareMatrix₂ ι →ₗ[ℝ] C) →+ C where
  toFun ψ := ∑ k ∈ Finset.range m, MatrixContraction ((LL Lo ^ k)ᵀ * NegTransposeHolomorphicMatrix Qo ^ (m - 1 - k)) (HolomorphicPartOnMatrixUnits ψ)
  map_zero' := by simp only [Ps_zero, matrixContraction_zero, Finset.sum_const_zero]
  map_add' ψ ψ' := by simp only [Ps_add, matrixContraction_add, Finset.sum_add_distrib]
theorem adT_pow_eq_zero {T : RR C} {P : Matrix ι ι (RR C)} (h : adT T P = 0) (k : ℕ) : adT T (P ^ k) = 0 := by
  have := adT_pow_eq_commutator T 0 P (by rw [h]; simp [sc]) k
  simpa [sc] using this
theorem adT_transpose_mul_eq_zero {T : RR C} {P Q : Matrix ι ι (RR C)} (h : adT T P = 0) (h' : adT T Q = 0) : adT T (Pᵀ * Q) = 0 := by
  have : adT T Pᵀ = 0 := by
    refine Matrix.ext fun a b => ?_; simpa [adT] using congrFun (congrFun h b) a
  rw [adT_mul_leibniz, this, h']; simp
theorem adT_LL_eq_zero {T : RR C} (h : ∀ Z, Lo Z * T = T * Lo Z) : adT T (LL Lo) = 0 := by
  refine Matrix.ext fun a b => ?_; simp [adT, LL, hcomm h]
theorem adT_negTransposeHolomorphicMatrix_eq_zero {T : RR C} (h : ∀ Z, Qo Z * T = T * Qo Z) : adT T (NegTransposeHolomorphicMatrix Qo) = 0 := by
  refine Matrix.ext fun a b => ?_; simp [adT, NegTransposeHolomorphicMatrix, hcomm h]
theorem nu_T {T : RR C} (hL : ∀ Z, Lo Z * T = T * Lo Z) (hQ : ∀ Z, Qo Z * T = T * Qo Z) (m : ℕ) (ψ : ComplexSquareMatrix₂ ι →ₗ[ℝ] C) :
    nu Lo Qo m (T.restrictScalars ℝ ∘ₗ ψ) = T (nu Lo Qo m ψ) := by
  simp only [nu, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [apply_FF_eq_add, adT_transpose_mul_eq_zero (adT_pow_eq_zero (adT_LL_eq_zero hL) k) (adT_pow_eq_zero (adT_negTransposeHolomorphicMatrix_eq_zero hQ) _)]
  simp only [MatrixContraction, Matrix.zero_apply, LinearMap.zero_apply, Finset.sum_const_zero, zero_add]
  simp [HolomorphicPartOnMatrixUnits, complexLinearPart, map_smul, map_sub]
theorem nu_thp_comm (hθ : ∀ Z, θ Z = Lo Z + Qo Z) (hL : LiePreservesCommutator Lo) (hQ : LiePreservesCommutator Qo) (hLQ : ∀ Z W, Lo Z * Qo W = Qo W * Lo Z)
    (m : ℕ) (Z : ComplexSquareMatrix₂ ι) (ψ : ComplexSquareMatrix₂ ι →ₗ[ℝ] C) : nu Lo Qo m (thp θ Z ψ) = θ Z (nu Lo Qo m ψ) := by
  simp only [nu, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hP := adT_pow_eq_commutator _ _ _ (adL hθ hL hLQ Z) k
  have hQ' := adT_pow_eq_commutator _ _ _ (adQ hθ hQ hLQ Z) (m - 1 - k)
  rw [FF_equivariant (θ Z) Zᵀ _ _ hP (by rw [hQ', sc_t, transpose_transpose, sc_neg]; noncomm_ring)]
  congr 1; funext a b; rw [Ps_thp_eq_sub]
theorem LL_pow_comm_negTransposeHolomorphicMatrix_pow (hLQ : ∀ Z W, Lo Z * Qo W = Qo W * Lo Z) (k r : ℕ) (x y z w : ι) :
    (LL Lo ^ k) x y * (NegTransposeHolomorphicMatrix Qo ^ r) z w = (NegTransposeHolomorphicMatrix Qo ^ r) z w * (LL Lo ^ k) x y := by
  have h1 : ∀ z w, adT ((NegTransposeHolomorphicMatrix Qo) z w) (LL Lo ^ k) = 0 := fun z w => adT_pow_eq_zero (adT_LL_eq_zero fun Z => by
    simp only [NegTransposeHolomorphicMatrix, of_apply, mul_neg, neg_mul, neg_inj]; exact (hcomm (fun W => (hLQ Z W).symm) _).symm) k
  have h2 : adT ((LL Lo ^ k) x y) (NegTransposeHolomorphicMatrix Qo ^ r) = 0 := adT_pow_eq_zero (by
    refine Matrix.ext fun z w => ?_
    have := congrFun (congrFun (h1 z w) x) y
    simp only [adT, of_apply, Matrix.zero_apply] at this ⊢
    rw [sub_eq_zero] at this ⊢; exact this.symm) r
  have := congrFun (congrFun h2 z) w
  simp only [adT, of_apply, Matrix.zero_apply, sub_eq_zero] at this
  exact this
def MixedPowerEntrySum (Lo Qo : ComplexSquareMatrix₂ ι →ₗ[ℝ] RR C) (k r : ℕ) : RR C := ∑ x, ∑ y, (LL Lo ^ k) x y * (NegTransposeHolomorphicMatrix Qo ^ r) x y
theorem nu_ac (hθ : ∀ Z, θ Z = Lo Z + Qo Z) (hLQ : ∀ Z W, Lo Z * Qo W = Qo W * Lo Z) (m : ℕ) (c : C) :
    nu Lo Qo m (ac θ c) = (LL Lo ^ m).trace c - (NegTransposeHolomorphicMatrix Qo ^ m).trace c := by
  have hp : HolomorphicPartOnMatrixUnits (ac θ c) = fun a b => (LL Lo a b - NegTransposeHolomorphicMatrix Qo b a) c := by
    funext a b; simp [HolomorphicPartOnMatrixUnits, ac, complexLinearPart, LL, NegTransposeHolomorphicMatrix, hθ, smul_add, smul_sub]; abel
  have c1 : ∀ r a b z w, LL Lo a b * (NegTransposeHolomorphicMatrix Qo ^ r) z w = (NegTransposeHolomorphicMatrix Qo ^ r) z w * LL Lo a b := fun r a b z w => by
    simpa using LL_pow_comm_negTransposeHolomorphicMatrix_pow hLQ 1 r a b z w
  have step : ∀ k r, MatrixContraction ((LL Lo ^ k)ᵀ * NegTransposeHolomorphicMatrix Qo ^ r) (HolomorphicPartOnMatrixUnits (ac θ c)) = MixedPowerEntrySum Lo Qo (k + 1) r c - MixedPowerEntrySum Lo Qo k (r + 1) c := by
    intro k r
    have e1 : ∀ G : Matrix ι ι (RR C), MatrixContraction G (fun a b => (LL Lo a b - NegTransposeHolomorphicMatrix Qo b a) c) =
        MatrixContraction G (fun a b => LL Lo a b c) - MatrixContraction G (fun a b => NegTransposeHolomorphicMatrix Qo b a c) := fun G => by
      simp only [MatrixContraction, LinearMap.sub_apply, map_sub, Finset.sum_sub_distrib]
    rw [hp, e1, MixedPowerEntrySum, MixedPowerEntrySum, pow_succ, pow_succ]
    congr 1
    · simp only [MatrixContraction, Matrix.mul_apply, transpose_apply, LinearMap.sum_apply, Finset.sum_mul, Module.End.mul_apply, map_sum]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      exact congrArg ((LL Lo ^ k) x a) (LinearMap.congr_fun (c1 r a b x b) c).symm
    · simp only [MatrixContraction, Matrix.mul_apply, transpose_apply, LinearMap.sum_apply, Finset.sum_mul, Module.End.mul_apply, map_sum]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  simp only [nu, AddMonoidHom.coe_mk, ZeroHom.coe_mk, step, ← LinearMap.sub_apply]
  rw [← LinearMap.sum_apply]
  have : ∀ k ∈ Finset.range m, MixedPowerEntrySum Lo Qo (k + 1) (m - 1 - k) - MixedPowerEntrySum Lo Qo k (m - 1 - k + 1) =
      MixedPowerEntrySum Lo Qo (k + 1) (m - (k + 1)) - MixedPowerEntrySum Lo Qo k (m - k) := fun k hk => by
    rw [Finset.mem_range] at hk; congr 2 <;> omega
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun k => MixedPowerEntrySum Lo Qo k (m - k))]
  simp [MixedPowerEntrySum, trace, one_apply]
theorem wigner_lemma_trace_pow_eq {κ : Type} [Fintype κ] {B : RealCartanDecompositionBases ι ν κ} {E I : ν → RR C} (hc : CanonicalAnticommutationRelations₂ E I)
    (hθ : ∀ Z, θ Z = Lo Z + Qo Z) (hL : LiePreservesCommutator Lo) (hQ : LiePreservesCommutator Qo) (hLQ : ∀ Z W, Lo Z * Qo W = Qo W * Lo Z)
    (hLE : ∀ Z i, Lo Z * E i = E i * Lo Z) (hQE : ∀ Z i, Qo Z * E i = E i * Qo Z)
    (hLI : ∀ Z i, Lo Z * I i = I i * Lo Z) (hQI : ∀ Z i, Qo Z * I i = I i * Qo Z)
    (hLl : ∀ Z a, Lo Z * lam B E I a = lam B E I a * Lo Z) (hQl : ∀ Z a, Qo Z * lam B E I a = lam B E I a * Qo Z)
    (hyp : ∀ c, Inv B θ E I c → ceDifferential B θ E c = 0) {c : C} (h : Inv B θ E I c) (m : ℕ) :
    (LL Lo ^ m).trace c = (NegTransposeHolomorphicMatrix Qo ^ m).trace c := by
  have hI : ∀ Z i, θ Z * I i = I i * θ Z := fun Z i => by rw [hθ, add_mul, mul_add, hLI, hQI]
  have := nu_zero hc hI hyp (nu Lo Qo m) (nu_thp_comm hθ hL hQ hLQ m) (fun i ψ => nu_T (hLE · i) (hQE · i) m ψ)
    (fun a ψ => nu_T (hLl · a) (hQl · a) m ψ) h
  rw [nu_ac hθ hLQ] at this
  exact sub_eq_zero.1 this
end UnitaryBaseChange.ChevalleyEilenbergAlgebra
end
end
section
open Matrix
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {J V : Type} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℂ V]
theorem matrixTensorOperator_mul (B B' : Matrix J J ℂ) (M M' : V →ₗ[ℂ] V) : matrixTensorOperator B M * matrixTensorOperator B' M' = matrixTensorOperator (B * B') (M * M') := by
  refine LinearMap.ext fun c => funext fun p => ?_
  simp only [matrixTensorOperator, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.smul_sum, smul_smul,
    mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
theorem matrixTensorOperator_add_left (B B' : Matrix J J ℂ) (M : V →ₗ[ℂ] V) : matrixTensorOperator (B + B') M = matrixTensorOperator B M + matrixTensorOperator B' M := by
  refine LinearMap.ext fun c => funext fun p => ?_; simp [matrixTensorOperator, add_smul, Finset.sum_add_distrib]
theorem matrixTensorOperator_add_right (B : Matrix J J ℂ) (M M' : V →ₗ[ℂ] V) : matrixTensorOperator B (M + M') = matrixTensorOperator B M + matrixTensorOperator B M' := by
  refine LinearMap.ext fun c => funext fun p => ?_; simp [matrixTensorOperator, Finset.sum_add_distrib]
theorem matrixTensorOperator_smul_left (z : ℂ) (B : Matrix J J ℂ) (M : V →ₗ[ℂ] V) : matrixTensorOperator (z • B) M = z • matrixTensorOperator B M := by
  refine LinearMap.ext fun c => funext fun p => ?_; simp [matrixTensorOperator, Finset.smul_sum, smul_smul]
theorem matrixTensorOperator_smul_right (z : ℂ) (B : Matrix J J ℂ) (M : V →ₗ[ℂ] V) : matrixTensorOperator B (z • M) = z • matrixTensorOperator B M := by
  refine LinearMap.ext fun c => funext fun p => ?_; simp [matrixTensorOperator, Finset.smul_sum, smul_comm z]
theorem matrixTensorOperator_neg_left (B : Matrix J J ℂ) (M : V →ₗ[ℂ] V) : matrixTensorOperator (-B) M = -matrixTensorOperator B M := by
  refine LinearMap.ext fun c => funext fun p => ?_; simp [matrixTensorOperator]
theorem matrixTensorOperator_neg_right (B : Matrix J J ℂ) (M : V →ₗ[ℂ] V) : matrixTensorOperator B (-M) = -matrixTensorOperator B M := by
  refine LinearMap.ext fun c => funext fun p => ?_; simp [matrixTensorOperator]
theorem matrixTensorOperator_sum_left {κ : Type} (s : Finset κ) (B : κ → Matrix J J ℂ) (M : V →ₗ[ℂ] V) :
    matrixTensorOperator (∑ k ∈ s, B k) M = ∑ k ∈ s, matrixTensorOperator (B k) M := by
  refine LinearMap.ext fun c => funext fun p => ?_; simp [matrixTensorOperator, Finset.sum_smul, LinearMap.sum_apply, Finset.sum_apply, Matrix.sum_apply]; rw [Finset.sum_comm]
theorem matrixTensorOperator_one : matrixTensorOperator (1 : Matrix J J ℂ) (1 : V →ₗ[ℂ] V) = 1 := by
  refine LinearMap.ext fun c => funext fun p => ?_; simp [matrixTensorOperator, one_apply]
theorem matrixTensorOperator_comm (B : Matrix J J ℂ) (M : V →ₗ[ℂ] V) : matrixTensorOperator B 1 * matrixTensorOperator 1 M = matrixTensorOperator 1 M * matrixTensorOperator B 1 := by
  rw [matrixTensorOperator_mul, matrixTensorOperator_mul]; simp
def oneTensorEndHom : Module.End ℂ V →+* Module.End ℂ (J → V) where
  toFun M := matrixTensorOperator 1 M
  map_one' := matrixTensorOperator_one
  map_mul' M M' := by rw [matrixTensorOperator_mul, one_mul]
  map_zero' := by refine LinearMap.ext fun c => funext fun p => ?_; simp [matrixTensorOperator]
  map_add' M M' := matrixTensorOperator_add_right _ _ _
end UnitaryBaseChange.ChevalleyEilenbergAlgebra
end
end
section
open Matrix
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {ι ν κ δ V : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [LinearOrder ν] [Fintype κ]
  [Fintype δ] [DecidableEq δ] [AddCommGroup V] [Module ℂ V]
abbrev ExteriorIndexedCochains (ν δ V : Type) [AddCommGroup V] := Finset ν × δ → V
abbrev ExteriorComplexMatrix (ν δ : Type) [DecidableEq ν] := Matrix (Finset ν) (Finset ν) ℂ
theorem sum_kronecker_left₂ {κ' : Type} (s : Finset κ') (f : κ' → ExteriorComplexMatrix ν δ) (B : Matrix δ δ ℂ) :
    (∑ k ∈ s, f k) ⊗ₖ B = ∑ k ∈ s, f k ⊗ₖ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_kronecker]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, add_kronecker, ih]
def oneTensorMatrixHom : Matrix δ δ ℂ →+* RR (ExteriorIndexedCochains ν δ V) where
  toFun T := matrixTensorOperator ((1 : ExteriorComplexMatrix ν δ) ⊗ₖ T) 1
  map_one' := by rw [one_kronecker_one, matrixTensorOperator_one]
  map_mul' T T' := by rw [matrixTensorOperator_mul, ← mul_kronecker_mul, one_mul, one_mul]
  map_zero' := by rw [kronecker_zero]; refine LinearMap.ext fun c => funext fun p => ?_; simp [matrixTensorOperator]
  map_add' T T' := by rw [kronecker_add, matrixTensorOperator_add_left]
theorem oneTensorMatrixHom_smul (z : ℂ) (T : Matrix δ δ ℂ) : (oneTensorMatrixHom (z • T) : RR (ExteriorIndexedCochains ν δ V)) = z • oneTensorMatrixHom T := by
  simp only [oneTensorMatrixHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, kronecker_smul, matrixTensorOperator_smul_left]
theorem kc (B : ExteriorComplexMatrix ν δ) (T : Matrix δ δ ℂ) :
    matrixTensorOperator (B ⊗ₖ (1 : Matrix δ δ ℂ)) (1 : Module.End ℂ V) * oneTensorMatrixHom T = oneTensorMatrixHom T * matrixTensorOperator (B ⊗ₖ 1) 1 := by
  simp only [oneTensorMatrixHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, matrixTensorOperator_mul, ← mul_kronecker_mul, one_mul, mul_one]
theorem neg_kronecker_left (A : ExteriorComplexMatrix ν δ) (B : Matrix δ δ ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [kroneckerMap_apply]
theorem sub_kronecker_left (A A' : ExteriorComplexMatrix ν δ) (B : Matrix δ δ ℂ) : (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [kroneckerMap_apply, sub_mul]
theorem matrixTensorOperator_sub_left (X Y : Matrix (Finset ν × δ) (Finset ν × δ) ℂ) :
    matrixTensorOperator (X - Y) (1 : Module.End ℂ V) = matrixTensorOperator X 1 - matrixTensorOperator Y 1 := by
  rw [sub_eq_add_neg, matrixTensorOperator_add_left, matrixTensorOperator_neg_left, ← sub_eq_add_neg]
theorem matrixTensorOperator_zero_left (M : Module.End ℂ V) : matrixTensorOperator (0 : Matrix (Finset ν × δ) (Finset ν × δ) ℂ) M = 0 := by
  refine LinearMap.ext fun c => funext fun p => ?_; simp [matrixTensorOperator]
variable (B : RealCartanDecompositionBases ι ν κ) (D : ComplexSquareMatrix₂ ι →ₗ[ℝ] Module.End ℂ V) (dW : ComplexSquareMatrix₂ ι →ₗ[ℝ] Matrix δ δ ℂ)
def eE (i : ν) : RR (ExteriorIndexedCochains ν δ V) := matrixTensorOperator (eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) 1
def eI (i : ν) : RR (ExteriorIndexedCochains ν δ V) := matrixTensorOperator ((eps ℂ i)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ)) 1
def cLo : ComplexSquareMatrix₂ ι →ₗ[ℝ] RR (ExteriorIndexedCochains ν δ V) where
  toFun Z := oneTensorEndHom (J := Finset ν × δ) (D Z)
  map_add' Z Z' := by rw [map_add, map_add]
  map_smul' r Z := by
    show oneTensorEndHom (D (r • Z)) = r • oneTensorEndHom (J := Finset ν × δ) (D Z)
    rw [map_smul, ← Complex.coe_smul r (D Z), ← Complex.coe_smul r (oneTensorEndHom (J := Finset ν × δ) (D Z))]
    exact matrixTensorOperator_smul_right _ _ _
def coefficientLieAction : ComplexSquareMatrix₂ ι →ₗ[ℝ] RR (ExteriorIndexedCochains ν δ V) where
  toFun Z := oneTensorMatrixHom (ν := ν) (V := V) (dW Z)
  map_add' Z Z' := by rw [map_add, map_add]
  map_smul' r Z := by
    show oneTensorMatrixHom (dW (r • Z)) = r • oneTensorMatrixHom (ν := ν) (V := V) (dW Z)
    rw [map_smul, ← Complex.coe_smul r (dW Z), ← Complex.coe_smul r (oneTensorMatrixHom (ν := ν) (V := V) (dW Z))]
    exact oneTensorMatrixHom_smul _ _
variable {B D dW}
theorem canonicalAnticommutationRelations_eE : CanonicalAnticommutationRelations₂ (eE (ν := ν) (δ := δ) (V := V)) eI where
  ee i j := by
    simp only [eE]; rw [matrixTensorOperator_mul, matrixTensorOperator_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, eq_neg_of_add_eq_zero_left (eps_eps (R := ℂ) i j),
      neg_kronecker_left, matrixTensorOperator_neg_left]
  ii i j := by
    simp only [eI]; rw [matrixTensorOperator_mul, matrixTensorOperator_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← transpose_mul, ← transpose_mul,
      eq_neg_of_add_eq_zero_left (eps_eps (R := ℂ) j i), transpose_neg, neg_kronecker_left, matrixTensorOperator_neg_left]
  ie i j := by
    simp only [eI, eE]
    rw [matrixTensorOperator_mul, matrixTensorOperator_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, eq_sub_of_add_eq' (eps_iota (R := ℂ) j i)]
    simp only [one_mul, mul_one, sub_kronecker_left, matrixTensorOperator_sub_left]
    by_cases h : i = j
    · subst h; simp [one_kronecker_one, matrixTensorOperator_one]
    · simp [h, Ne.symm h, zero_kronecker, matrixTensorOperator_zero_left]
end UnitaryBaseChange.ChevalleyEilenbergAlgebra
end
end
section
open Matrix
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {ι ν κ δ V : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [LinearOrder ν] [Fintype κ]
  [Fintype δ] [DecidableEq δ] [AddCommGroup V] [Module ℂ V]
variable {B : RealCartanDecompositionBases ι ν κ} {D : ComplexSquareMatrix₂ ι →ₗ[ℝ] Module.End ℂ V} {dW : ComplexSquareMatrix₂ ι →ₗ[ℝ] Matrix δ δ ℂ}
theorem cLo_apply (Z : ComplexSquareMatrix₂ ι) : cLo (ν := ν) (δ := δ) D Z = matrixTensorOperator 1 (D Z) := rfl
theorem cQo_apply (Z : ComplexSquareMatrix₂ ι) : coefficientLieAction (ν := ν) (V := V) dW Z = matrixTensorOperator ((1 : ExteriorComplexMatrix ν δ) ⊗ₖ dW Z) 1 := rfl
theorem lam_eq (a : κ) : lam B (eE (ν := ν) (δ := δ) (V := V)) eI a =
    matrixTensorOperator (dLam ((B.c a).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) 1 := by
  simp only [lam, eE, eI, matrixTensorOperator_mul, ← mul_kronecker_mul, mul_one, dLam, sum_kronecker_left₂, ← matrixTensorOperator_smul_left, matrixTensorOperator_sum_left, smul_kronecker,
    map_apply]
theorem kc' (B' : ExteriorComplexMatrix ν δ) (M : Module.End ℂ V) (T : Matrix δ δ ℂ) :
    matrixTensorOperator (B' ⊗ₖ (1 : Matrix δ δ ℂ)) M * matrixTensorOperator ((1 : ExteriorComplexMatrix ν δ) ⊗ₖ T) 1 =
      matrixTensorOperator ((1 : ExteriorComplexMatrix ν δ) ⊗ₖ T) 1 * matrixTensorOperator (B' ⊗ₖ (1 : Matrix δ δ ℂ)) M := by
  simp only [matrixTensorOperator_mul, ← mul_kronecker_mul, one_mul, mul_one]
theorem c1 (X : Matrix (Finset ν × δ) (Finset ν × δ) ℂ) (M : Module.End ℂ V) :
    matrixTensorOperator 1 M * matrixTensorOperator X 1 = matrixTensorOperator X 1 * matrixTensorOperator 1 M := (matrixTensorOperator_comm X M).symm
theorem inv_iff (c : ExteriorIndexedCochains ν δ V) : B.Inv D dW c ↔ Inv B (cLo D + coefficientLieAction dW) eE eI c := by
  refine forall_congr' fun a => ?_
  rw [lam_eq, LinearMap.add_apply, cLo_apply, cQo_apply, matrixTensorOperator_add_left]
  simp only [LinearMap.add_apply, add_assoc]
theorem d_eq (c : ExteriorIndexedCochains ν δ V) : B.d D dW c = ceDifferential B (cLo D + coefficientLieAction dW) eE c := by
  simp only [RealCartanDecompositionBases.d, ceDifferential, LinearMap.add_apply, cLo_apply, cQo_apply, map_add, eE, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, matrixTensorOperator_mul, matrixTensorOperator_mul, ← mul_kronecker_mul]
  simp
theorem oneTensorEndHom_smul (z : ℂ) (M : Module.End ℂ V) :
    oneTensorEndHom (J := Finset ν × δ) (z • M) = z • oneTensorEndHom (J := Finset ν × δ) M := matrixTensorOperator_smul_right _ _ _
theorem operatorMatrix_cochainAction_eq : LL (cLo (ν := ν) (δ := δ) D) = (holomorphicPartMatrix D).map oneTensorEndHom := by
  refine Matrix.ext fun a b => ?_
  show (1 / 2 : ℂ) • (oneTensorEndHom (J := Finset ν × δ) (D (single a b 1)) - Complex.I • oneTensorEndHom (J := Finset ν × δ) (D (Complex.I • single a b 1))) =
    oneTensorEndHom (J := Finset ν × δ) ((1 / 2 : ℂ) • (D (single a b 1) - Complex.I • D (Complex.I • single a b 1)))
  rw [oneTensorEndHom_smul, map_sub, oneTensorEndHom_smul]
theorem QQ_coefficientLieAction_eq : NegTransposeHolomorphicMatrix (coefficientLieAction (ν := ν) (V := V) dW) = (-(holomorphicPartMatrix dW)ᵀ).map oneTensorMatrixHom := by
  refine Matrix.ext fun a b => ?_
  show -((1 / 2 : ℂ) • (oneTensorMatrixHom (ν := ν) (V := V) (dW (single b a 1)) - Complex.I • oneTensorMatrixHom (ν := ν) (V := V) (dW (Complex.I • single b a 1)))) =
    oneTensorMatrixHom (ν := ν) (V := V) (-((1 / 2 : ℂ) • (dW (single b a 1) - Complex.I • dW (Complex.I • single b a 1))))
  rw [map_neg, oneTensorMatrixHom_smul, map_sub, oneTensorMatrixHom_smul]
theorem oneTensorEndHom_apply (M : Module.End ℂ V) (c : ExteriorIndexedCochains ν δ V) (S : Finset ν) (p : δ) :
    oneTensorEndHom (J := Finset ν × δ) M c (S, p) = M (c (S, p)) := by
  simp [oneTensorEndHom, matrixTensorOperator, one_apply]
theorem oneTensorMatrixHom_apply (T : Matrix δ δ ℂ) (c : ExteriorIndexedCochains ν δ V) (S : Finset ν) (p : δ) :
    oneTensorMatrixHom (ν := ν) (V := V) T c (S, p) = ∑ q, T p q • c (S, q) := by
  simp [oneTensorMatrixHom, matrixTensorOperator, kroneckerMap_apply, one_apply, Fintype.sum_prod_type, ite_smul]
theorem tr_map {R S : Type} [Semiring R] [Semiring S] (f : R →+* S) (A : Matrix ι ι R) :
    (A.map f).trace = f A.trace := by simp [trace, map_sum]
theorem wigner_lemma_holomorphic (hD : IsRealLieHom D) (hW : IsRealLieHom dW) (hyp : ∀ c, B.Inv D dW c → B.d D dW c = 0) (c : ExteriorIndexedCochains ν δ V)
    (hc : B.Inv D dW c) (m : ℕ) (S : Finset ν) (p : δ) :
    ((holomorphicPartMatrix D) ^ m).trace (c (S, p)) = ∑ q, ((-(holomorphicPartMatrix dW)ᵀ) ^ m).trace p q • c (S, q) := by
  have hL : LiePreservesCommutator (cLo (ν := ν) (δ := δ) D) := fun Z A => by
    show oneTensorEndHom (J := Finset ν × δ) (D _) = oneTensorEndHom (J := Finset ν × δ) (D Z) * oneTensorEndHom (D A) - oneTensorEndHom (D A) * oneTensorEndHom (D Z)
    rw [hD, map_sub, map_mul, map_mul]
  have hQ : LiePreservesCommutator (coefficientLieAction (ν := ν) (V := V) dW) := fun Z A => by
    show oneTensorMatrixHom (ν := ν) (V := V) (dW _) = oneTensorMatrixHom (dW Z) * oneTensorMatrixHom (dW A) - oneTensorMatrixHom (dW A) * oneTensorMatrixHom (dW Z)
    rw [hW, map_sub, map_mul, map_mul]
  have hLQ : ∀ Z W, cLo (ν := ν) (δ := δ) D Z * coefficientLieAction (V := V) dW W = coefficientLieAction dW W * cLo D Z := fun Z W =>
    (matrixTensorOperator_comm _ _).symm
  have := wigner_lemma_trace_pow_eq canonicalAnticommutationRelations_eE (fun Z => rfl) hL hQ hLQ (fun Z i => c1 _ _) (fun Z i => (kc' _ _ _).symm)
    (fun Z i => c1 _ _) (fun Z i => (kc' _ _ _).symm)
    (fun Z a => by rw [lam_eq]; exact c1 _ _) (fun Z a => by rw [lam_eq]; exact (kc' _ _ _).symm)
    (fun c h => (d_eq c).symm.trans (hyp c ((inv_iff c).2 h))) ((inv_iff c).1 hc) m
  have := congrFun this (S, p)
  rw [operatorMatrix_cochainAction_eq, QQ_coefficientLieAction_eq, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_pow, ← map_pow,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, tr_map, tr_map, oneTensorEndHom_apply, oneTensorMatrixHom_apply] at this
  exact this
end UnitaryBaseChange.ChevalleyEilenbergAlgebra
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {ι ν κ δ V : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [LinearOrder ν] [Fintype κ]
  [Fintype δ] [DecidableEq δ] [AddCommGroup V] [Module ℂ V]
def cj : ComplexSquareMatrix₂ ι →ₗ[ℝ] ComplexSquareMatrix₂ ι where
  toFun A := A.map (starRingEnd ℂ)
  map_add' A A' := by ext; simp
  map_smul' r A := by ext; simp [Complex.real_smul]
theorem entrywiseConj_apply (A : ComplexSquareMatrix₂ ι) : cj A = A.map (starRingEnd ℂ) := rfl
theorem entrywiseConj_mul (A A' : ComplexSquareMatrix₂ ι) : cj (A * A') = cj A * cj A' := by
  simp only [entrywiseConj_apply]; exact ((starRingEnd ℂ).mapMatrix_apply _).symm.trans (by rw [map_mul]; rfl)
theorem entrywiseConj_entrywiseConj (A : ComplexSquareMatrix₂ ι) : cj (cj A) = A := by ext; simp [entrywiseConj_apply]
theorem cj_real_smul (x : ℝ) (A : ComplexSquareMatrix₂ ι) : cj ((x : ℂ) • A) = (x : ℂ) • cj A := by rw [ofReal_smul_matrix_eq_smul, ofReal_smul_matrix_eq_smul, map_smul]
theorem entrywiseConj_sub (A A' : ComplexSquareMatrix₂ ι) : cj (A - A') = cj A - cj A' := map_sub _ _ _
theorem cj_single_one (a b : ι) : cj (single a b (1 : ℂ)) = single a b 1 := by
  ext i j; simp only [entrywiseConj_apply, map_apply, single_apply]; split_ifs <;> simp
theorem cj_I_smul_single (a b : ι) : cj (Complex.I • single a b (1 : ℂ)) = -(Complex.I • single a b 1) := by
  ext i j; simp only [entrywiseConj_apply, map_apply, Matrix.smul_apply, single_apply, Matrix.neg_apply]; split_ifs <;> simp
def _root_.UnitaryBaseChange.RealCartanDecompositionBases.cjB (B : RealCartanDecompositionBases ι ν κ) : RealCartanDecompositionBases ι ν κ where
  X a := cj (B.X a)
  Y i := cj (B.Y i)
  c := B.c
  c_anti := B.c_anti
  brXY a j := by rw [← entrywiseConj_mul, ← entrywiseConj_mul, ← entrywiseConj_sub, B.brXY, map_sum]; simp [cj_real_smul]
  brYY i j := by rw [← entrywiseConj_mul, ← entrywiseConj_mul, ← entrywiseConj_sub, B.brYY, map_sum]; simp [cj_real_smul]
  yc i := B.yc i ∘ₗ cj
  dec Z := by
    obtain ⟨x, hx⟩ := B.dec (cj Z)
    refine ⟨x, ?_⟩
    have := congrArg cj hx
    rw [entrywiseConj_entrywiseConj, map_add, map_sum, map_sum] at this
    simpa [cj_real_smul] using this
  ycY i j := by simp [entrywiseConj_entrywiseConj, B.ycY]
  ycX i a := by simp [entrywiseConj_entrywiseConj, B.ycX]
  bracketXX i a b := by simp only [LinearMap.comp_apply]; rw [← entrywiseConj_mul, ← entrywiseConj_mul, ← entrywiseConj_sub, entrywiseConj_entrywiseConj, B.bracketXX]
theorem lieR_comp_cj {A : Type} [Ring A] [Algebra ℂ A] {F : ComplexSquareMatrix₂ ι →ₗ[ℝ] A} (h : IsRealLieHom F) : IsRealLieHom (F ∘ₗ cj) := fun Z A => by
  simp only [LinearMap.comp_apply]; rw [entrywiseConj_sub, entrywiseConj_mul, entrywiseConj_mul, h]
theorem holomorphicPartMatrix_comp_conj {A : Type} [Ring A] [Algebra ℂ A] (F : ComplexSquareMatrix₂ ι →ₗ[ℝ] A) : holomorphicPartMatrix (F ∘ₗ cj) = antiholomorphicPartMatrix F := by
  ext a b; simp only [holomorphicPartMatrix, antiholomorphicPartMatrix, of_apply, LinearMap.comp_apply, cj_single_one, cj_I_smul_single, map_neg, smul_neg, sub_neg_eq_add]
theorem invariant_comp_conj_iff (B : RealCartanDecompositionBases ι ν κ) (D : ComplexSquareMatrix₂ ι →ₗ[ℝ] Module.End ℂ V) (dW : ComplexSquareMatrix₂ ι →ₗ[ℝ] Matrix δ δ ℂ) (c : ExteriorIndexedCochains ν δ V) :
    B.cjB.Inv (D ∘ₗ cj) (dW ∘ₗ cj) c ↔ B.Inv D dW c := by
  simp [RealCartanDecompositionBases.Inv, RealCartanDecompositionBases.cjB, entrywiseConj_entrywiseConj]
theorem differential_comp_conj (B : RealCartanDecompositionBases ι ν κ) (D : ComplexSquareMatrix₂ ι →ₗ[ℝ] Module.End ℂ V) (dW : ComplexSquareMatrix₂ ι →ₗ[ℝ] Matrix δ δ ℂ) (c : ExteriorIndexedCochains ν δ V) :
    B.cjB.d (D ∘ₗ cj) (dW ∘ₗ cj) c = B.d D dW c := by
  simp [RealCartanDecompositionBases.d, RealCartanDecompositionBases.cjB, entrywiseConj_entrywiseConj]
end UnitaryBaseChange.ChevalleyEilenbergAlgebra
namespace UnitaryBaseChange
open ChevalleyEilenbergAlgebra
theorem w1 : W1 := by
  intro ι ν κ δ V _ _ _ _ _ _ _ _ _ B D dW hD hW hyp c hc m S p
  refine ⟨wigner_lemma_holomorphic hD hW hyp c hc m S p, ?_⟩
  have := wigner_lemma_holomorphic (B := B.cjB) (lieR_comp_cj hD) (lieR_comp_cj hW)
    (fun c h => (differential_comp_conj B D dW c).trans (hyp c ((invariant_comp_conj_iff B D dW c).1 h))) c ((invariant_comp_conj_iff B D dW c).2 hc) m S p
  rwa [holomorphicPartMatrix_comp_conj, holomorphicPartMatrix_comp_conj] at this
end UnitaryBaseChange
end
end
