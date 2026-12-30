import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.Iteration
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PointwiseOrbitStep
open ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

theorem sig_delta : Q.σ Q.δv = -Q.δv := by
  unfold QL.δv
  rw [Q.ext, G.δσ, map_neg]

theorem conjMatrix_add₄ {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (A + B) = Q.entrywiseConjugate A + Q.entrywiseConjugate B := by
  ext i j; simp [QL.entrywiseConjugate]

theorem conjMatrix_sub₂ {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (A - B) = Q.entrywiseConjugate A - Q.entrywiseConjugate B := by
  ext i j; simp [QL.entrywiseConjugate]

theorem conjMatrix_mul₇ {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (A * B) = Q.entrywiseConjugate A * Q.entrywiseConjugate B := by
  ext i j; simp [QL.entrywiseConjugate, Matrix.mul_apply]

theorem conjMatrix_smul₄ {n : ℕ} (c : Q.x.K) (A : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (c • A) = Q.σ c • Q.entrywiseConjugate A := by
  ext i j; simp [QL.entrywiseConjugate]

theorem conjMatrix_one₆ {n : ℕ} : Q.entrywiseConjugate (1 : Matrix (Fin n) (Fin n) Q.x.K) = 1 := by
  ext i j; simp [QL.entrywiseConjugate, Matrix.one_apply]

theorem act_fix {n : ℕ} (g E : Matrix (Fin n) (Fin n) Q.x.K) (hg : Q.entrywiseConjugate g = g) (hE : Q.entrywiseConjugate E = E)
    (hEE : E * E = 0) (hu : IsUnit (g + Q.δv • (E * g - g * E)).det) :
    Q.act (1 + (2 * Q.δv) • E) (g + Q.δv • (E * g - g * E)) = 1 + (2 * Q.δv) • E := by
  unfold QL.act
  have hb : Q.entrywiseConjugate (g + Q.δv • (E * g - g * E)) = g - Q.δv • (E * g - g * E) := by
    rw [conjMatrix_add₄, conjMatrix_smul₄, conjMatrix_sub₂, conjMatrix_mul₇, conjMatrix_mul₇, hg, hE, sig_delta, neg_smul, ← sub_eq_add_neg]
  have key : (1 + (2 * Q.δv) • E) * (g - Q.δv • (E * g - g * E)) =
      (g + Q.δv • (E * g - g * E)) * (1 + (2 * Q.δv) • E) := by
    have h3 : E * (E * g) = 0 := by rw [← Matrix.mul_assoc, hEE, Matrix.zero_mul]
    have h4 : g * E * E = 0 := by rw [Matrix.mul_assoc, hEE, Matrix.mul_zero]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_smul, h3, h4, smul_zero, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E g E]
    module
  rw [Matrix.mul_assoc, hb, key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

def LowerBlock (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i j =>
  if h : r ≤ i.val ∧ j.val < r then Q.e.f (X ⟨i.val - r, by omega⟩ ⟨j.val, h.2⟩) else 0

theorem orbitPoint_eq_one_add_smul_lowerBlock₂ (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : Q.sX n r X = 1 + (2 * Q.δv) • LowerBlock Q n r X := by
  refine Matrix.ext fun i j => ?_
  simp only [QL.sX, LowerBlock, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; split_ifs with h1 <;> first | (exfalso; omega) | simp
  · simp only [h, if_false, zero_add]; split_ifs <;> ring

theorem lowerBlock_sq (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : LowerBlock Q n r X * LowerBlock Q n r X = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [LowerBlock, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem fixF (a : Q.y.K) : Q.σ (Q.e.f a) = Q.e.f a := (Q.fix _).2 ⟨a, rfl⟩

theorem lowerBlock_bar (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : Q.entrywiseConjugate (LowerBlock Q n r X) = LowerBlock Q n r X := by
  refine Matrix.ext fun a b => ?_
  simp only [QL.entrywiseConjugate, Matrix.map_apply, LowerBlock, of_apply]
  split_ifs <;> simp [fixF]

theorem act_act {n : ℕ} (s g h : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.act (Q.act s g) h = Q.act s (g * h) := by
  unfold QL.act
  rw [conjMatrix_mul₇, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

def zc (r l : ℕ) (c : Fin l → Q.y.K) : Fin r → Q.x.K := fun i =>
  if h : i.val < l then Q.e.f (c ⟨i.val, h⟩) else 0

def StepSuperdiagonalColumnMatrix (n l : ℕ) (c : Fin l → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i k =>
  if h : i.val < l ∧ k.val = l then Q.e.f (c ⟨i.val, h.1⟩) else 0

def StepPartialColumnMatrix (n j l : ℕ) (c : Fin l → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i k =>
  if h : k.val = j ∧ i.val < l then Q.e.f (c ⟨i.val, h.2⟩) else 0

def uR (r l : ℕ) (c : Fin l → Q.y.K) : Matrix (Fin r) (Fin r) Q.x.K := of fun i k =>
  if i = k then 1 else if h : i.val < l ∧ k.val = l then Q.δv * Q.e.f (c ⟨i.val, h.1⟩) else 0

theorem columnUnipotent_eq_one_add_stepPartialColumnMatrix {n r j l : ℕ} (hlr : l < r) (hrj : r ≤ j) (c : Fin l → Q.y.K) :
    Q.nCol n r j (zc Q r l c) = 1 + StepPartialColumnMatrix Q n j l c := by
  refine Matrix.ext fun i k => ?_
  simp only [QL.nCol, zc, StepPartialColumnMatrix, of_apply, Matrix.add_apply, Matrix.one_apply]
  by_cases h : i = k
  · subst h; split_ifs <;> first | (exfalso; omega) | simp
  · simp only [h, if_false, zero_add]; split_ifs <;> first | (exfalso; omega) | rfl

theorem upperLeft_eq_one_add_smul_stepSuperdiagonalColumn {n r l : ℕ} (hlr : l < r) (c : Fin l → Q.y.K) :
    Q.ul n (uR Q r l c) = 1 + Q.δv • StepSuperdiagonalColumnMatrix Q n l c := by
  refine Matrix.ext fun i k => ?_
  simp only [QL.ul, uR, StepSuperdiagonalColumnMatrix, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = k
  · subst h; split_ifs <;> first | (exfalso; omega) | simp
  · simp only [h, if_false, zero_add]
    split_ifs with h1 h2 h3 <;> first | (exfalso; simp [Fin.ext_iff] at *; omega) | rfl | simp


section stab
variable {n r j l : ℕ}

theorem lowerBlock_mul_stepPartialColumnMatrix (hl : j + r = n + l) (c : Fin l → Q.y.K) : LowerBlock Q n r (Q.eJ n r j) * StepPartialColumnMatrix Q n j l c = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [LowerBlock, QL.eJ, StepPartialColumnMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem stepPartialColumn_mul_stepSuperdiagonalColumn (hlr : l < r) (hrj : r ≤ j) (c : Fin l → Q.y.K) : StepPartialColumnMatrix Q n j l c * StepSuperdiagonalColumnMatrix Q n l c = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [StepSuperdiagonalColumnMatrix, StepPartialColumnMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem stepSuperdiagonalColumnMatrix_mul_self (c : Fin l → Q.y.K) : StepSuperdiagonalColumnMatrix Q n l c * StepSuperdiagonalColumnMatrix Q n l c = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [StepSuperdiagonalColumnMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem stepPartialColumnMatrix_mul_self (hlr : l < r) (hrj : r ≤ j) (c : Fin l → Q.y.K) : StepPartialColumnMatrix Q n j l c * StepPartialColumnMatrix Q n j l c = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [StepPartialColumnMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem stepPartialColumnMatrix_mul_lowerBlock (hl : j + r = n + l) (h2r : 2 * r ≤ n) (hjn : j < n) (hlr : l < r) (c : Fin l → Q.y.K) :
    StepPartialColumnMatrix Q n j l c * LowerBlock Q n r (Q.eJ n r j) = StepSuperdiagonalColumnMatrix Q n l c := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j, hjn⟩]
  · simp only [LowerBlock, QL.eJ, StepPartialColumnMatrix, StepSuperdiagonalColumnMatrix, of_apply, true_and]
    split_ifs <;> first | (exfalso; omega) | simp
  · intro t _ ht
    have : t.val ≠ j := fun h => ht (Fin.ext h)
    simp only [StepPartialColumnMatrix, of_apply]
    split_ifs <;> first | (exfalso; omega) | simp
  · simp

theorem conj_stepPartialColumnMatrix (c : Fin l → Q.y.K) : Q.entrywiseConjugate (StepPartialColumnMatrix Q n j l c) = StepPartialColumnMatrix Q n j l c := by
  refine Matrix.ext fun a b => ?_
  simp only [QL.entrywiseConjugate, Matrix.map_apply, StepPartialColumnMatrix, of_apply]
  split_ifs <;> simp [fixF]

theorem stab_col (hl : j + r = n + l) (h2r : 2 * r ≤ n) (hjn : j < n) (hlr : l < r) (hrj : r ≤ j)
    (c : Fin l → Q.y.K) (B : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.act (Q.sX n r (Q.eJ n r j)) (Q.ul n (uR Q r l c) * B) =
      Q.act (Q.sX n r (Q.eJ n r j)) (Q.nCol n r j (zc Q r l c) * B) := by
  set E := LowerBlock Q n r (Q.eJ n r j) with hE
  set Z := StepPartialColumnMatrix Q n j l c
  set C := StepSuperdiagonalColumnMatrix Q n l c
  have hg : Q.nCol n r j (zc Q r l c) = 1 + Z := columnUnipotent_eq_one_add_stepPartialColumnMatrix Q hlr hrj c
  have hEZ : E * Z = 0 := lowerBlock_mul_stepPartialColumnMatrix Q hl c
  have hZE : Z * E = C := stepPartialColumnMatrix_mul_lowerBlock Q hl h2r hjn hlr c
  have hk : (1 + Z) + Q.δv • (E * (1 + Z) - (1 + Z) * E) = (1 + Z) - Q.δv • C := by
    rw [Matrix.mul_add, Matrix.add_mul, hEZ, hZE, Matrix.mul_one, Matrix.one_mul]
    simp only [add_zero, sub_add_eq_sub_sub, sub_self, zero_sub, smul_neg, ← sub_eq_add_neg]
  have hkc : ((1 + Z) - Q.δv • C) * (1 + Q.δv • C) = 1 + Z := by
    have h1 : Z * C = 0 := stepPartialColumn_mul_stepSuperdiagonalColumn Q hlr hrj c
    have h2 : C * C = 0 := stepSuperdiagonalColumnMatrix_mul_self Q c
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, h1, h2, smul_zero]
    abel
  have hinv : (1 + Z) * (1 - Z) = 1 := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, stepPartialColumnMatrix_mul_self Q hlr hrj c]; abel
  have hu : IsUnit ((1 + Z) + Q.δv • (E * (1 + Z) - (1 + Z) * E)).det := by
    rw [hk]
    refine Matrix.isUnit_det_of_right_inverse (B := (1 + Q.δv • C) * (1 - Z)) ?_
    rw [← Matrix.mul_assoc, hkc, hinv]
  have hbar : Q.entrywiseConjugate (1 + Z) = 1 + Z := by rw [conjMatrix_add₄, conjMatrix_one₆, conj_stepPartialColumnMatrix]
  have hfix := act_fix Q (1 + Z) E hbar (lowerBlock_bar Q n r _) (lowerBlock_sq Q n r _) hu
  rw [← orbitPoint_eq_one_add_smul_lowerBlock₂, hk] at hfix
  rw [hg, ← hkc, Matrix.mul_assoc, ← act_act Q _ (1 + Z - Q.δv • C), hfix, upperLeft_eq_one_add_smul_stepSuperdiagonalColumn Q hlr]

end stab

end ArtinGaloisProofs.PointwiseOrbitStep
