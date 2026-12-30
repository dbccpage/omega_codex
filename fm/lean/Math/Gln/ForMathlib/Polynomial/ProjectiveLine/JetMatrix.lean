import Gln.ForMathlib.LinearAlgebra.Determinant.Pivoting
import Gln.ForMathlib.LinearAlgebra.MatrixOnTuples
import Gln.ForMathlib.Polynomial.ProjectiveLine.Expansion

open Polynomial OnePoint
open MvPolynomial (bind₁)

namespace ParabolicBundle

variable {A B κ ρ : Type} [CommRing A] [CommRing B]

noncomputable def formRows (ℓ : ρ → A[X,Y] →ₗ[A] A) (e : ℕ) : Matrix ρ (Fin e) A :=
  .of fun r i => ℓ r (monomials e i)

noncomputable def jetAt (γ : Matrix (Fin 2) (Fin 2) A) (j : ℕ) : A[X,Y] →ₗ[A] A :=
  lcoeff A j ∘ₗ (expansion γ).toLinearMap

noncomputable def coeffMatrix (e : ℕ) (F : κ → A[X,Y]) : Matrix (Fin e) κ A :=
  .of fun j k => jetAt 1 j (F k)

noncomputable def formMatrix (T : A[X,Y] →ₗ[A] A[X,Y]) (e e' : ℕ) : Matrix (Fin e') (Fin e) A :=
  formRows (fun j : Fin e' => jetAt 1 j ∘ₗ T) e

noncomputable def mulMatrix (Q : A[X,Y]) (e e' : ℕ) : Matrix (Fin e') (Fin e) A :=
  formMatrix (.mulLeft A Q) e e'

noncomputable def substMatrix (γ : Matrix (Fin 2) (Fin 2) A) (e q : ℕ) : Matrix (Fin q) (Fin e) A :=
  formRows (fun j : Fin q => jetAt γ j) e

noncomputable def jetMatrix (s : OnePoint A) (e q : ℕ) : Matrix (Fin q) (Fin e) A :=
  substMatrix (frame s) e q

noncomputable def jointJetMatrix {ι : Type} (ν : ι → OnePoint A) (q : ι → ℕ) (e : ℕ) :
    Matrix (Σ v, Fin (q v)) (Fin e) A :=
  formRows (fun r => jetAt (frame (ν r.1)) r.2) e

noncomputable def jetRow (s : OnePoint A) (e j : ℕ) : Matrix Unit (Fin e) A :=
  formRows (fun _ => jetAt (frame s) j) e

noncomputable abbrev moduleJet {T : Type*} [AddCommGroup T] [Module A T] (s : OnePoint A) {e : ℕ}
    (x : Fin e → T) (j : ℕ) : T :=
  (jetRow s e j).onTuples T x ()

noncomputable def evalMatrix (s : OnePoint A) (e : ℕ) : Matrix Unit (Fin e) A := jetRow s e 0

noncomputable def homogeneousEvalMatrix (s Q : A) (e : ℕ) : Matrix Unit (Fin e) A :=
  formRows (fun _ => (MvPolynomial.aeval ![s, Q]).toLinearMap) e

variable {s : OnePoint A} {γ δ : Matrix (Fin 2) (Fin 2) A} {e e' q k : ℕ} {F : κ → A[X,Y]}
  {P Q : A[X,Y]} (ℓ : ρ → A[X,Y] →ₗ[A] A)

theorem jetAt_frame (j : ℕ) : jetAt (frame s) j P = (localExpansion s P).coeff j := rfl

theorem jetRow_apply (j : ℕ) (u i) : jetRow s e j u i = jetMatrix s e (j + 1) (.last j) i := rfl

theorem formRows_mul_coeffMatrix (hF : ∀ k, IsSection e (F k)) :
    formRows ℓ e * coeffMatrix e F = .of fun r k => ℓ r (F k) := by
  ext r k
  simpa [formRows, coeffMatrix, jetAt, Matrix.mul_apply, mul_comm] using
    congr(ℓ r $((hF k).eq_sum_monomials)).symm

theorem formRows_mul_formMatrix {T : A[X,Y] →ₗ[A] A[X,Y]}
    (hT : ∀ P, IsSection e P → IsSection e' (T P)) :
    formRows ℓ e' * formMatrix T e e' = formRows (ℓ · ∘ₗ T) e :=
  formRows_mul_coeffMatrix ℓ fun i => hT _ (isSection_monomials i)

theorem formRows_mul_substMatrix :
    formRows ℓ e * substMatrix γ e e = formRows
      (ℓ · ∘ₗ (bind₁ γ.toMvPolynomial).toLinearMap) e := by
  rw [← formRows_mul_formMatrix ℓ fun _ hP => hP.bind₁ γ]
  simp [substMatrix, formRows, formMatrix, jetAt, expansion_bind₁, -expansion_one]

theorem substMatrix_mul_substMatrix :
    substMatrix δ e q * substMatrix γ e e = substMatrix (γ * δ) e q := by
  rw [substMatrix, formRows_mul_substMatrix]
  simp [substMatrix, formRows, jetAt, expansion_bind₁]

theorem substMatrix_apply (l : Fin q) (m : Fin e) : substMatrix γ e q l m =
    ((C (γ 0 1) + γ 0 0 • X) ^ (m : ℕ) * (C (γ 1 1) + γ 1 0 • X) ^ (e - 1 - m) : A[X]).coeff l := by
  simp [substMatrix, formRows, jetAt, monomials, expansion]

theorem substMatrix_diagonal (a d : A) :
    substMatrix !![a, 0; 0, d] e e = .diagonal fun l => a ^ (l : ℕ) * d ^ (e - 1 - l) := by
  ext l m
  simp +contextual [substMatrix_apply, _root_.smul_pow, ← C_pow, Matrix.diagonal_apply, Fin.ext_iff,
    -map_pow]

theorem substMatrix_one : substMatrix (1 : Matrix _ _ A) e e = 1 := by
  simp [Matrix.one_fin_two, substMatrix_diagonal]

theorem pow_sub_dvd_substMatrix {π : A} (fixes : π ∣ γ 0 1) (l : Fin q) (m : Fin e) :
    π ^ (m - l : ℕ) ∣ substMatrix γ e q l m := by
  rw [substMatrix_apply]
  exact pow_sub_dvd_coeff (by simpa) ..

theorem substMatrix_map (f : A →+* B) : (substMatrix γ e q).map f = substMatrix (γ.map f) e q := by
  ext l m
  simp [substMatrix_apply, ← coeff_map]

theorem isUnit_jetMatrix (s : OnePoint A) (e : ℕ) : IsUnit (jetMatrix s e e) :=
  .of_mul_eq_one _ (by rw [jetMatrix, substMatrix_mul_substMatrix, Units.inv_mul, substMatrix_one])

variable (s) in
theorem onTuples_formRows_eq_sum {W : Type*} [AddCommGroup W] [Module A W] (x : Fin e → W) (r) :
    (formRows ℓ e).onTuples W x r = ∑ j : Fin e,
      ℓ r (localParameter s ^ (j : ℕ) * localUnit s ^ (e - 1 - j)) • moduleJet s x j := by
  let γ := frame s
  have inverse : substMatrix γ⁻¹.1 e e * jetMatrix s e e = 1 := by
    rw [jetMatrix, substMatrix_mul_substMatrix, Units.mul_inv, substMatrix_one]
  have values : formRows ℓ e * substMatrix γ⁻¹.1 e e =
      .of fun r j => ℓ r (localParameter s ^ (j : ℕ) * localUnit s ^ (e - 1 - j)) := by
    rw [formRows_mul_substMatrix, toMvPolynomial_inv_frame]
    simp [formRows, monomials]
  rw [← (formRows ℓ e).mul_one, ← inverse, ← Matrix.mul_assoc, values, Matrix.onTuples_mul]
  rfl

theorem jetMatrix_zero : jetMatrix ((0 : A) : OnePoint A) e e = 1 := by
  simp [jetMatrix, val_frame, substMatrix_diagonal]

theorem jetMatrix_apply (j : Fin q) (i : Fin e) :
    jetMatrix s e q j i = (s.elim (X ^ (e - 1 - i)) fun c => (X + C c) ^ (i : ℕ)).coeff j := by
  cases s <;> simp [jetMatrix, substMatrix_apply, val_frame, add_comm]

theorem jetMatrix_map (f : A →+* B) (s : OnePoint A) (e q : ℕ) :
    (jetMatrix s e q).map f = jetMatrix (s.map f) e q := by
  rw [jetMatrix, substMatrix_map, map_frame, jetMatrix]

theorem jetRow_map (f : A →+* B) (s : OnePoint A) (e j : ℕ) :
    (jetRow s e j).map f = jetRow (s.map f) e j :=
  Matrix.ext fun _ => congrFun₂ (jetMatrix_map f s e (j + 1)) (.last j)

theorem jetRow_eq_zero {j : ℕ} (le : e ≤ j) : jetRow s e j = 0 := by
  ext u i
  have lt : i < j := i.2.trans_le le
  cases s <;> simp [jetRow_apply, jetMatrix_apply, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt lt,
    show j ≠ e - 1 - i by omega]

theorem jetMatrix_coe_apply (c : A) (j : Fin q) (i : Fin e) :
    jetMatrix (c : OnePoint A) e q j i = c ^ (i - j : ℕ) * (i : ℕ).choose j := by
  simp [jetMatrix_apply, coeff_X_add_C_pow]

theorem jetMatrix_coe_mulVec (c : A) {P : A[X]} (hP : P.natDegree < e) (j : Fin q) :
    (jetMatrix (c : OnePoint A) e q).mulVec (P.coeff ·) j = (taylor c P).coeff j := by
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow' hP, Finset.sum_range]
  simp [Matrix.mulVec, dotProduct, jetMatrix_apply, taylor_mul, mul_comm (P.coeff _)]

theorem jetMatrix_infty_apply (j i : Fin e) :
    jetMatrix (∞ : OnePoint A) e e j i = if i = j.rev then 1 else 0 := by
  have index_iff : j = e - 1 - i ↔ i = j.rev := by grind
  simp [jetMatrix_apply, index_iff]

theorem mulMatrix_apply (r : Fin e') (i : Fin e) :
    mulMatrix Q e e' r i = (Q.aeval ![X, 1] * X ^ (i : ℕ) : A[X]).coeff r := by
  simp [mulMatrix, formMatrix, formRows, jetAt, monomials]

theorem mulMatrix_one : mulMatrix (1 : A[X,Y]) e e = 1 := by
  simpa [mulMatrix, formMatrix] using! substMatrix_one

theorem mulMatrix_C_mul (c : A) (P : A[X,Y]) :
    mulMatrix (.C c * P) e e' = c • mulMatrix P e e' := by
  ext r i
  simp [mulMatrix_apply, mul_assoc]

theorem mulMatrix_map (f : A →+* B) (Q : A[X,Y]) (e e' : ℕ) :
    (mulMatrix Q e e').map f = mulMatrix (Q.map f) e e' := by
  have dehomogenized : (Q.aeval ![X, 1] : A[X]).map f = (Q.map f).aeval ![X, 1] := by
    induction Q using MvPolynomial.induction_on with
    | mul_X Q i ih => fin_cases i <;> simp [ih]
    | _ => simp [*]
  ext j i
  simp [mulMatrix_apply, ← coeff_map, dehomogenized]

open MvPolynomial (isHomogeneous_C_mul_X) in
theorem exists_mul_mulMatrix_pow_eq_one_of_isCoprime {s Q : A} (coprime : IsCoprime s Q)
    {e n E : ℕ} (eq : e + n = E) :
    ∃ w : Matrix (Fin e) (Fin E) A, w * mulMatrix ((.C Q * .X 0 - .C s * .X 1) ^ n) e E = 1 := by
  obtain ⟨a, b, bezout⟩ := coprime
  set t : A[X,Y] := .C Q * .X 0 - .C s * .X 1
  let γ := !![b, s; -a, Q]
  have inverse : γ * γ.adjugate = 1 := by
    rw [Matrix.mul_adjugate]
    simp [γ, add_comm, mul_comm s, bezout]
  have coordinate : expansion γ t = X := by
    have line : expansion γ t = (a * s + b * Q) • X := by
      simp [t, γ, expansion, smul_eq_C_mul]
      ring
    rw [line, bezout, one_smul]
  have degree : (t ^ n).IsHomogeneous (1 * n) :=
    .pow (.sub (isHomogeneous_C_mul_X ..) (isHomogeneous_C_mul_X ..)) n
  let shift := formRows (fun j : Fin e => jetAt γ (j + n)) E
  have shifts : shift * mulMatrix (t ^ n) e E = substMatrix γ e e :=
    (formRows_mul_formMatrix _ fun _ hP => hP.mul degree (by omega)).trans
      (by simp [formRows, jetAt, substMatrix, coordinate])
  use substMatrix γ.adjugate e e * shift
  rw [Matrix.mul_assoc, shifts, substMatrix_mul_substMatrix, inverse, substMatrix_one]

variable (s) in
theorem jetRow_mul_mulMatrix {n : ℕ} (degree : e + n = e') (j : ℕ) :
    jetRow s e' j * mulMatrix (localParameter s ^ n) e e' =
      if n ≤ j then jetRow s e (j - n) else 0 := by
  refine (formRows_mul_formMatrix _ fun _ hP =>
    hP.mul ((isHomogeneous_localParameter s).pow n) (by omega)).trans (Matrix.ext fun _ i => ?_)
  split_ifs <;> simp [coeff_X_pow_mul', jetRow, formRows, jetAt_frame, *]

variable (hQ : Q.IsHomogeneous k)
include hQ

theorem mulMatrix_mul_mulMatrix :
    mulMatrix P (e + k) e' * mulMatrix Q e (e + k) = mulMatrix (P * Q) e e' :=
  (formRows_mul_formMatrix _ fun _ hF => hF.mul hQ).trans
    (by simp [mulMatrix, formMatrix, LinearMap.comp_assoc])

theorem moduleJet_mulMatrix {W : Type*} [AddCommGroup W] [Module A W] (x : Fin e → W) (j : ℕ) :
    moduleJet s ((mulMatrix Q e (e + k)).onTuples W x) j =
      ∑ i ∈ .range (j + 1), (localExpansion s Q).coeff (j - i) • moduleJet s x i := by
  let c (i) := (localExpansion s Q).coeff (j - i)
  have scalar (F : A[X,Y]) : (localExpansion s (Q * F)).coeff j =
      ∑ i ∈ .range (j + 1), c i * (localExpansion s F).coeff i := by
    rw [mul_comm Q, map_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  have rows : jetRow s (e + k) j * mulMatrix Q e (e + k) =
      ∑ i ∈ .range (j + 1), c i • jetRow s e i := by
    refine (formRows_mul_formMatrix _ fun _ hF => hF.mul hQ).trans (Matrix.ext fun _ l => ?_)
    rw [Matrix.sum_apply]
    exact scalar (monomials e l)
  calc moduleJet s ((mulMatrix Q e (e + k)).onTuples W x) j
    _ = ∑ l, ∑ i ∈ .range (j + 1), c i • jetRow s e i () l • x l := by
        rw [moduleJet, ← Matrix.onTuples_mul, rows]
        simp only [Matrix.onTuples_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_smul,
          smul_assoc]
    _ = ∑ i ∈ .range (j + 1), c i • moduleJet s x i := by
        rw [Finset.sum_comm]
        simp only [moduleJet, Matrix.onTuples_apply, Finset.smul_sum]

theorem evalMatrix_mul_mulMatrix :
    evalMatrix s (e + k) * mulMatrix Q e (e + k) = valueAt s Q • evalMatrix s e :=
  (formRows_mul_formMatrix _ fun _ hF => hF.mul hQ).trans
    (Matrix.ext (by simp [evalMatrix, jetRow, formRows, jetAt_frame, valueAt_apply]))

omit hQ

theorem det_jets_ne_zero [IsDomain A] [Fintype κ] [DecidableEq κ] {s : κ → OnePoint A}
    {n level : κ → ℕ}
    (exact : ∀ k, ∃ G, F k = localParameter (s k) ^ n k * G ∧ valueAt (s k) G ≠ 0)
    (higher : ∀ i k, k ≠ i → level k ≤ level i → localParameter (s i) ^ (n i + 1) ∣ F k) :
    (Matrix.of fun i k => jetAt (frame (s i)) (n i) (F k)).det ≠ 0 := by
  rw [Matrix.det_eq_prod_diag_of_triangular (OrderDual.toDual ∘ level), Finset.prod_ne_zero_iff]
  · intro i _
    obtain ⟨G, eq, value⟩ := exact i
    simpa [jetAt_frame, eq, coeff_X_pow_mul'] using! value
  · intro i k ne
    by_contra! lower
    have vanishes : X ^ (n i + 1) ∣ localExpansion (s i) (F k) := by
      simpa using map_dvd (localExpansion (s i)) (higher i k lower.1.symm lower.2)
    exact ne (X_pow_dvd_iff.1 vanishes _ (lt_add_one _))

theorem exists_jointJetMatrix_mul_eq_one {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (ν : ι ↪ OnePoint K) {m : ι → ℕ} {n : ℕ} (hn : ∑ v, m v ≤ n) :
    ∃ w : Matrix (Fin n) (Σ v, Fin (m v)) K, jointJetMatrix ν m n * w = 1 := by
  obtain ⟨d, degree⟩ := Nat.exists_eq_add_of_le hn
  let P (v) := ∏ w ∈ {v}ᶜ, localParameter (ν w) ^ m w
  let F (c : Σ v, Fin (m v)) :=
    P c.1 * (localParameter (ν c.1) ^ (c.2 : ℕ) * localUnit (ν c.1) ^ (m c.1 + d - 1 - c.2))
  have isSection (c) : IsSection n (F c) :=
    ⟨_, by grind [Fintype.sum_eq_add_sum_compl c.1 m], (isHomogeneous_prod_localParameter ..).mul
      (((isHomogeneous_localParameter _).pow _).mul ((isHomogeneous_localUnit _).pow _))⟩
  have exact (c) : ∃ G, F c = localParameter (ν c.1) ^ (c.2 : ℕ) * G ∧ valueAt (ν c.1) G ≠ 0 :=
    ⟨_, mul_left_comm .., by simp +contextual [P, Finset.prod_eq_zero_iff, eq_comm (a := c.1)]⟩
  have higher : ∀ r c : Σ v, Fin (m v), c ≠ r → m c.1 - c.2 ≤ m r.1 - r.2 →
      localParameter (ν r.1) ^ (r.2 + 1 : ℕ) ∣ F c := by
    rintro ⟨v, i⟩ ⟨w, j⟩ ne le
    obtain rfl | other := eq_or_ne v w
    · have lt : (i : ℕ) < j := by grind
      exact ((pow_dvd_pow _ lt).mul_right _).mul_left _
    · have dvd : localParameter (ν v) ^ m v ∣ P w :=
        Finset.dvd_prod_of_mem (fun v => localParameter (ν v) ^ m v) (by simpa)
      exact (pow_dvd_pow _ i.2).trans (dvd.mul_right _)
  have unit : IsUnit (jointJetMatrix ν m n * coeffMatrix n F) := by
    rw [jointJetMatrix, formRows_mul_coeffMatrix _ isSection, Matrix.isUnit_iff_isUnit_det]
    exact (det_jets_ne_zero exact higher).isUnit
  obtain ⟨w, inverse⟩ := unit.exists_right_inv
  exact ⟨coeffMatrix n F * w, by rwa [← Matrix.mul_assoc]⟩

end ParabolicBundle
