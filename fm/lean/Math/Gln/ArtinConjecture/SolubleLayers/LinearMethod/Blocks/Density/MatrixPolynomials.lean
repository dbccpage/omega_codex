import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
open MvPolynomial
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk.Dens
variable {ι n k F : Type} [Field F]

abbrev Pol (ι n F : Type) [Field F] := MvPolynomial (ι × n × n) F
abbrev Mat (ι n F : Type) := ι → Matrix n n F

section Minor
variable {V : Type} [Fintype k] [DecidableEq k] {P : k → MvPolynomial V F} {μ : k → V →₀ ℕ}

def minor (P : k → MvPolynomial V F) (μ : k → V →₀ ℕ) : F := (Matrix.of fun b a => coeff (μ a) (P b)).det

theorem indep_of_minor (h : minor P μ ≠ 0) : LinearIndependent F P :=
  .of_comp (LinearMap.pi fun a => lcoeff F (μ a)) (Matrix.linearIndependent_rows_of_det_ne_zero h)

theorem exists_minor (h : LinearIndependent F P) : ∃ μ, minor P μ ≠ 0 := by
  have h1 := h.map' (LinearMap.pi fun m => lcoeff F m) (LinearMap.ker_eq_bot.2 fun _ _ e => ext _ _ (congrFun e))
  have h2 := span_flip_eq_top_iff_linearIndependent.2 h1
  obtain ⟨κ, a, -, s, i⟩ := exists_linearIndependent' F fun m b => coeff m (P b)
  let e := (Pi.basisFun F k).indexEquiv (Module.Basis.mk i (s.trans h2).ge)
  exact ⟨a ∘ e, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 (i.comp e e.injective))).ne_zero⟩

theorem minor_of_span {Q : k → MvPolynomial V F} (h : ∀ b, Q b ∈ Submodule.span F (.range P)) : ∃ c, ∀ μ, minor Q μ = c * minor P μ := by
  choose c h using fun b => (Submodule.mem_span_range_iff_exists_fun F).1 (h b)
  refine ⟨(Matrix.of c).det, fun μ => ?_⟩
  rw [minor, minor, ← Matrix.det_mul]; congr 1; ext b a
  simp [← h, Matrix.mul_apply, CompatibilityTheory.MvPolynomial.coeff_sum]

theorem stable_of_minor (D : MvPolynomial V F →ₗ[F] MvPolynomial V F) (w : (V →₀ ℕ) → ℕ) (hD : ∀ m Q, coeff m (D Q) = w m * coeff m Q)
    (h : minor P μ ≠ 0) (e : ∀ ν, minor P ν ≠ 0 → ∑ a, w (ν a) = ∑ a, w (μ a)) (b) : D (P b) ∈ Submodule.span F (.range P) := by
  let M : Matrix k k F := .of fun b a => coeff (μ a) (P b)
  let Q a := ∑ b, M.adjugate a b • P b
  have c (a m) : coeff m (Q a) = M.cramer (fun b => coeff m (P b)) a := by
    simp [Q, CompatibilityTheory.MvPolynomial.coeff_sum, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]
  have eig (a) : D (Q a) = (w (μ a) : F) • Q a := by
    refine CompatibilityTheory.MvPolynomial.ext _ _ fun m => ?_
    rw [hD, CompatibilityTheory.MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases z : coeff m (Q a) = 0
    · simp [z]
    have := e (Function.update μ a m) (by
      rw [c, Matrix.cramer_apply] at z
      convert z using 2; rw [minor]; congr 1; ext b a'
      by_cases q : a' = a <;> simp [q, M])
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      Finset.sum_congr rfl (g := fun x => w (μ x)) fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]] at this
    rw [show w m = w (μ a) by simpa using this]
  have : M.det • P b = ∑ a, M b a • Q a := by
    ext m
    simpa only [CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_smul, c, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
      (congrFun (M.mulVec_cramer fun b => coeff m (P b)) b).symm
  rw [← Submodule.smul_mem_iff _ (show M.det ≠ 0 from h), ← map_smul, this, map_sum]
  refine sum_mem fun a _ => ?_
  rw [map_smul, eig]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)))
end Minor

variable [Fintype n]

def lin (A : Mat ι n F) (v : ι × n × n) : Pol ι n F := ∑ b, A v.1 v.2.1 b • X (v.1, b, v.2.2)
def subst (A : Mat ι n F) : Pol ι n F →ₐ[F] Pol ι n F := aeval (lin A)
def der (Z : Mat ι n F) : Derivation F (Pol ι n F) (Pol ι n F) := mkDerivation F (lin Z)
def val (B : Mat ι n F) : Pol ι n F →ₐ[F] F := aeval fun v => B v.1 v.2.1 v.2.2

variable {A B Z Z' : Mat ι n F} {P : Pol ι n F} {N N' : Submodule F (Pol ι n F)}

@[simp] theorem subst_X (v) : subst A (X v) = lin A v := aeval_X ..
@[simp] theorem der_X (v) : der A (X v) = lin A v := mkDerivation_X ..
omit [Fintype n] in
@[simp] theorem val_X (v) : val B (X v) = B v.1 v.2.1 v.2.2 := aeval_X ..
theorem lin_mul (v) : lin (A * B) v = ∑ b, A v.1 v.2.1 b • lin B (v.1, b, v.2.2) := by
  simp only [lin, Pi.mul_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm
@[simp] theorem subst_lin (v) : subst B (lin A v) = lin (A * B) v := by rw [lin_mul, lin]; simp
@[simp] theorem der_lin (v) : der B (lin A v) = lin (A * B) v := by rw [lin_mul, lin]; simp
theorem subst_subst : subst B (subst A P) = subst (A * B) P := by induction P using induction_on <;> simp [*]
theorem val_subst : val B (subst A P) = val (A * B) P := by induction P using induction_on <;> simp [*, lin, Matrix.mul_apply]
theorem der_subst (h : A * Z' = Z * A) : der Z' (subst A P) = subst A (der Z P) := by induction P using induction_on <;> simp [*]

def matrixDerivationMap : Mat ι n F →ₗ[F] Derivation F (Pol ι n F) (Pol ι n F) where
  toFun := der
  map_add' _ _ := derivation_ext fun v => by simp [lin, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := derivation_ext fun v => by simp [lin, mul_smul, Finset.smul_sum]
theorem der_add : der (Z + Z') P = der Z P + der Z' P := congr($(matrixDerivationMap.map_add Z Z') P)
theorem der_sub : der (Z - Z') P = der Z P - der Z' P := by rw [eq_sub_iff_add_eq, ← der_add, sub_add_cancel]
theorem der_smul (c : F) : der (c • Z) P = c • der Z P := congr($(matrixDerivationMap.map_smul c Z) P)

variable (N) in
def lie : Submodule F (Mat ι n F) where
  carrier := {Z | ∀ P ∈ N, der Z P ∈ N}
  zero_mem' P _ := by rw [← sub_self (0 : Mat ι n F), der_sub]; simp
  add_mem' a b P h := by rw [der_add]; exact add_mem (a P h) (b P h)
  smul_mem' c _ a P h := by rw [der_smul]; exact N.smul_mem c (a P h)

theorem commutator_mem_lie (a : Z ∈ lie N) (b : Z' ∈ lie N) : Z * Z' - Z' * Z ∈ lie N := fun P h => by
  rw [show der (Z * Z' - Z' * Z) = ⁅der Z', der Z⁆ from derivation_ext fun v => by
    rw [der_sub, Derivation.commutator_apply]; simp, Derivation.commutator_apply]
  exact sub_mem (b _ (a P h)) (a _ (b P h))

theorem lie_map (h : A * Z' = Z * A) (a : Z ∈ lie N) : Z' ∈ lie (N.map (subst A).toLinearMap) := by
  rintro _ ⟨P, hP, rfl⟩; exact ⟨_, a P hP, (der_subst h).symm⟩

def blockDegree₂ (v : ι × n × n) : ι →₀ ℕ := .single v.1 1

theorem hom_subst {d} (h : IsWeightedHomogeneous blockDegree₂ P d) : IsWeightedHomogeneous blockDegree₂ (subst A P) d := by
  have l (v) : IsWeightedHomogeneous blockDegree₂ (lin A v) (blockDegree₂ v) := (weightedHomogeneousSubmodule F blockDegree₂ _).sum_mem fun b _ =>
    Submodule.smul_mem _ _ (isWeightedHomogeneous_X F blockDegree₂ (v.1, b, v.2.2))
  rw [P.as_sum, map_sum]
  refine .sum _ _ _ fun m hm => ?_
  rw [subst, aeval_monomial, ← h (mem_support_iff.1 hm)]
  exact .C_mul (.prod _ _ (fun v => m v • blockDegree₂ v) fun v _ => (l v).pow _) _

omit [Fintype n] in
theorem val_component [Infinite F] (h : ∀ t : ι → F, val (fun i => t i • B i) P = 0) (d) :
    val B (weightedHomogeneousComponent blockDegree₂ d P) = 0 := by
  classical
  let q : Pol ι n F →ₐ[F] MvPolynomial ι F := aeval fun v => monomial (blockDegree₂ v) (B v.1 v.2.1 v.2.2)
  have e (t) (P : Pol ι n F) : eval t (q P) = val (fun i => t i • B i) P := by
    induction P using induction_on with
    | C a => simp
    | add P Q a b => simp [a, b]
    | mul_X P v a => rw [map_mul, map_mul, map_mul, a]; congr 1; simp [q, blockDegree₂, eval_monomial, mul_comm]
  have c (P : Pol ι n F) : val B (weightedHomogeneousComponent blockDegree₂ d P) = coeff d (q P) := by
    induction P using induction_on' with
    | add P Q a b => simp [a, b]
    | monomial m a =>
      have : q (monomial m a) = monomial (Finsupp.weight blockDegree₂ m) (val B (monomial m a)) := by
        simp only [q, val, aeval_monomial, monomial_pow, Finsupp.prod, ← monomial_sum_prod, algebraMap_eq, C_mul_monomial]; rfl
      rw [this, CompatibilityTheory.MvPolynomial.coeff_monomial, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial blockDegree₂ m a rfl)]
      simp +contextual [apply_ite, eq_comm]
  rw [c, show q P = 0 from MvPolynomial.funext fun t => by rw [e, h, map_zero], CompatibilityTheory.MvPolynomial.coeff_zero]

variable [DecidableEq n]

theorem lin_diag (t : ι → n → F) (v) : lin (fun i => .diagonal (t i)) v = t v.1 v.2.1 • X v := by simp [lin, Matrix.diagonal_apply]
@[simp] theorem subst_one : subst 1 P = P := by induction P using induction_on <;> simp [*, lin, Matrix.one_apply]
theorem subst_injective (h : IsUnit A) : Function.Injective (subst A) :=
  Function.LeftInverse.injective (g := subst ↑h.unit⁻¹) fun P => by rw [subst_subst, h.mul_val_inv, subst_one]

variable [Fintype ι] [DecidableEq ι]

theorem coeff_subst_diag (t : ι → n → F) (m) : coeff m (subst (fun i => .diagonal (t i)) P) = (∏ v, t v.1 v.2.1 ^ m v) * coeff m P := by
  induction P using induction_on' with
  | add P Q a b => simp [a, b, mul_add]
  | monomial l a =>
    have : subst (fun i => .diagonal (t i)) (monomial l a) = (∏ v, t v.1 v.2.1 ^ l v) • monomial l a := by
      simp [monomial_eq, lin_diag, smul_pow, Finset.prod_smul]
    rw [this]; by_cases e : l = m <;> simp [e]

theorem coeff_der_diag (t : ι → n → F) (m) : coeff m (der (fun i => .diagonal (t i)) P) = (∑ v, t v.1 v.2.1 * m v) * coeff m P := by
  have : der (fun i => .diagonal (t i)) P = ∑ v : ι × n × n, t v.1 v.2.1 • (X v * pderiv v P) := by
    induction P using induction_on <;>
      simp [*, lin_diag, mul_add, Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum, mul_comm, mul_left_comm]
  rw [this, CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  clear this
  induction P using induction_on' with
  | add P Q a b => simp only [map_add, mul_add, smul_add, CompatibilityTheory.MvPolynomial.coeff_add, a, b]
  | monomial l a => rw [X_mul_pderiv_monomial, CompatibilityTheory.MvPolynomial.coeff_smul, CompatibilityTheory.MvPolynomial.coeff_smul]; by_cases e : l = m <;> simp [e, mul_assoc]

def rdeg (a : n) (m : ι × n × n →₀ ℕ) : ℕ := ∑ i, ∑ s, m (i, a, s)

omit [DecidableEq n] in
theorem weight_bdeg_eq_sum (m : ι × n × n →₀ ℕ) (i) : Finsupp.weight blockDegree₂ m i = ∑ a, ∑ s, m (i, a, s) := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, blockDegree₂, Finsupp.single_apply, Fintype.sum_prod_type]

omit [DecidableEq n] in
theorem sum_rowDegree {d m} (h : IsWeightedHomogeneous blockDegree₂ P d) (k : coeff m P ≠ 0) : ∑ a, rdeg a m = ∑ i, d i := by
  simp only [← h k, weight_bdeg_eq_sum]; exact Finset.sum_comm

def proj (a : n) : Mat ι n F := fun _ => .diagonal (Pi.single a 1)

theorem coeff_der_proj (a : n) (m) : coeff m (der (proj a) P) = rdeg a m * coeff m P :=
  (coeff_der_diag _ m).trans (by simp only [Fintype.sum_prod_type]; simp [rdeg, Pi.single_apply])

theorem coeff_subst_row (t : n → F) (m) : coeff m (subst (fun _ => .diagonal t) P) = (∏ a, t a ^ rdeg a m) * coeff m P := by
  rw [coeff_subst_diag]; simp only [Fintype.prod_prod_type, rdeg, ← Finset.prod_pow_eq_pow_sum]; rw [Finset.prod_comm]

theorem der_block {d} (h : IsWeightedHomogeneous blockDegree₂ P d) (i) : der (Pi.single i 1) P = (d i : F) • P := by
  rw [show (Pi.single i 1 : Mat ι n F) = fun j => .diagonal fun _ => (Pi.single i 1 : ι → F) j by
    funext j; by_cases e : j = i <;> simp [e]]
  refine CompatibilityTheory.MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_der_diag, CompatibilityTheory.MvPolynomial.coeff_smul]
  by_cases z : coeff m P = 0
  · simp [z]
  simp only [Fintype.sum_prod_type]; simp [← h z, weight_bdeg_eq_sum, Pi.single_apply]

theorem eq_zero_of_lie [CharZero F] (h : ∀ (i : ι) (a b : n), (Pi.single i (Matrix.single a b 1) : Mat ι n F) ∈ lie N)
    (z : ∀ P ∈ N, val 1 P = 0) (hP : P ∈ N) : P = 0 := by
  obtain ⟨sh, sX⟩ : ∃ sh : Pol ι n F →ₐ[F] Pol ι n F, ∀ v, sh (X v) = X v + C ((1 : Matrix n n F) v.2.1 v.2.2) := ⟨aeval _, aeval_X _⟩
  have s0 (P) : constantCoeff (sh P) = val 1 P := by induction P using induction_on <;> simp [*]
  have si (P) : aeval (fun v : ι × n × n => X v - C ((1 : Matrix n n F) v.2.1 v.2.2)) (sh P) = P := by
    induction P using induction_on <;> simp [*, -aeval_eq_bind₁]
  have sd (i a b P) : sh (der (Pi.single i (Matrix.single a b 1)) P) =
      pderiv (i, a, b) (sh P) + ∑ s, X (i, b, s) * pderiv (i, a, s) (sh P) := by
    induction P using induction_on with
    | C a => simp
    | add P Q a b => simp only [map_add, a, b, mul_add, Finset.sum_add_distrib]; ring
    | mul_X P v ih =>
      have : sh (der (Pi.single i (Matrix.single a b 1)) (X v)) =
          pderiv (i, a, b) (sh (X v)) + ∑ s, X (i, b, s) * pderiv (i, a, s) (sh (X v)) := by
        obtain ⟨j, c, s⟩ := v
        simp only [sX, map_add, pderiv_C, add_zero, pderiv_X, der_X, lin]
        by_cases e : j = i
        · by_cases f : c = a
          · simp [e, f, Matrix.single_apply, Pi.single_apply, sX, Matrix.one_apply, add_comm, eq_comm]
          · simp [e, f, Ne.symm f]
        · simp [e]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, ih, this, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
        mul_left_comm (X _)]
      ring
  have key (d : ℕ) : ∀ m : ι × n × n →₀ ℕ, m.degree < d → ∀ P ∈ N, coeff m (sh P) = 0 := by
    induction d with
    | zero => simp
    | succ d ih =>
      intro m hm P hP
      obtain rfl | ne := eq_or_ne m 0
      · exact (s0 P).trans (z P hP)
      obtain ⟨⟨i, a, b⟩, hv⟩ := Finsupp.ne_iff.1 ne
      have ex {m : ι × n × n →₀ ℕ} {v} (h : m v ≠ 0) : ∃ l, m = l + .single v 1 := ⟨_, (Finsupp.sub_add_single_one_cancel h).symm⟩
      obtain ⟨m, rfl⟩ := ex hv
      replace hm : m.degree < d := by simpa using hm
      have := ih m hm _ (h i a b P hP)
      rw [sd, CompatibilityTheory.MvPolynomial.coeff_add, CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_eq_zero, add_zero, CompatibilityTheory.MvPolynomial.coeff_pderiv] at this
      · exact (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)
      intro s _
      rw [CompatibilityTheory.MvPolynomial.coeff_X_mul', ite_eq_right_iff]
      intro q
      obtain ⟨l, rfl⟩ := ex (Finsupp.mem_support_iff.1 q)
      rw [CompatibilityTheory.MvPolynomial.coeff_pderiv, ih _ (by simpa using hm) P hP, zero_mul]
  rw [← si P, show sh P = 0 from ext _ _ fun m => key _ m (Nat.lt_succ_self _) P hP, map_zero]

end ArtinSoluble.L.Blk.Dens
