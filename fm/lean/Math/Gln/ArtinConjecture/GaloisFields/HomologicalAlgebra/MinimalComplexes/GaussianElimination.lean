import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.MinimalComplexes.MatrixComplexes
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MinimalModelGaussianElimination
variable {A : Type} [CommRing A] {a : ℕ → ℕ}

def unitInverseHomotopy (a : ℕ → ℕ) (i₀ p q : ℕ) (w : A) : ∀ i, Matrix (Fin (a i)) (Fin (a (i + 1))) A :=
  fun i => Matrix.of fun x y => if i = i₀ ∧ x.val = q ∧ y.val = p then w else 0

def isNonPivotIndex (a : ℕ → ℕ) (i₀ p q : ℕ) (i : ℕ) (x : Fin (a i)) : Prop :=
  ¬(i = i₀ ∧ x.val = q) ∧ ¬(i = i₀ + 1 ∧ x.val = p)

theorem hmat_apply_eq_zero_of_row_ne {i₀ p q : ℕ} {w : A} {i : ℕ} {x : Fin (a i)} (h : ¬(i = i₀ ∧ x.val = q)) (y : Fin (a (i + 1))) :
    unitInverseHomotopy a i₀ p q w i x y = 0 :=
  if_neg fun e => h ⟨e.1, e.2.1⟩

theorem hmat_apply_eq_zero_of_col_ne {i₀ p q : ℕ} {w : A} {i : ℕ} {y : Fin (a (i + 1))} (h : ¬(i = i₀ ∧ y.val = p)) (x : Fin (a i)) :
    unitInverseHomotopy a i₀ p q w i x y = 0 :=
  if_neg fun e => h ⟨e.1, e.2.2⟩

theorem hmat_eq_zero_of_ne {i₀ p q : ℕ} {w : A} {i : ℕ} (h : i ≠ i₀) : unitInverseHomotopy a i₀ p q w i = 0 := by
  ext x y; exact if_neg fun e => h e.1

variable {i₀ : ℕ} {p : Fin (a (i₀ + 1))} {q : Fin (a i₀)} {w : A}

theorem hmat_mul_apply_eq_ite {n : ℕ} (M : Matrix (Fin (a (i₀ + 1))) (Fin n) A) (x : Fin (a i₀)) (z : Fin n) :
    (unitInverseHomotopy a i₀ p.val q.val w i₀ * M) x z = if x = q then w * M p z else 0 := by
  rw [Matrix.mul_apply]
  by_cases hx : x = q
  · subst hx
    rw [if_pos rfl, Finset.sum_eq_single p]
    · simp [unitInverseHomotopy]
    · intro y _ hy
      rw [hmat_apply_eq_zero_of_col_ne (fun e => hy (Fin.ext e.2)), zero_mul]
    · simp
  · rw [if_neg hx]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [hmat_apply_eq_zero_of_row_ne (fun e => hx (Fin.ext e.2)), zero_mul]

theorem mul_hmat_apply_eq_ite {n : ℕ} (M : Matrix (Fin n) (Fin (a i₀)) A) (x : Fin n) (z : Fin (a (i₀ + 1))) :
    (M * unitInverseHomotopy a i₀ p.val q.val w i₀) x z = if z = p then M x q * w else 0 := by
  rw [Matrix.mul_apply]
  by_cases hz : z = p
  · subst hz
    rw [if_pos rfl, Finset.sum_eq_single q]
    · simp [unitInverseHomotopy]
    · intro y _ hy
      rw [hmat_apply_eq_zero_of_row_ne (fun e => hy (Fin.ext e.2)), mul_zero]
    · simp
  · rw [if_neg hz]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [hmat_apply_eq_zero_of_col_ne (fun e => hz (Fin.ext e.2)), mul_zero]

variable {d : ∀ i, Matrix (Fin (a (i + 1))) (Fin (a i)) A}

theorem hmat_mul_d_mul_hmat (hw : d i₀ p q * w = 1) (i : ℕ) :
    unitInverseHomotopy a i₀ p.val q.val w i * d i * unitInverseHomotopy a i₀ p.val q.val w i = unitInverseHomotopy a i₀ p.val q.val w i := by
  by_cases hi : i = i₀
  · subst hi
    ext x z
    rw [Matrix.mul_assoc, hmat_mul_apply_eq_ite, mul_hmat_apply_eq_ite]
    by_cases hx : x = q
    · by_cases hz : z = p
      · subst hx hz; simp [unitInverseHomotopy, hw]
      · rw [if_pos hx, if_neg hz, mul_zero, hmat_apply_eq_zero_of_col_ne (fun e => hz (Fin.ext e.2))]
    · rw [if_neg hx, hmat_apply_eq_zero_of_row_ne (fun e => hx (Fin.ext e.2))]
  · rw [hmat_eq_zero_of_ne hi, Matrix.mul_zero]

theorem hmat_mul_hmat_succ (i : ℕ) : unitInverseHomotopy a i₀ p.val q.val w i * unitInverseHomotopy a i₀ p.val q.val w (i + 1) = 0 := by
  by_cases hi : i = i₀
  · rw [hmat_eq_zero_of_ne (show i + 1 ≠ i₀ by omega), Matrix.mul_zero]
  · rw [hmat_eq_zero_of_ne hi, Matrix.zero_mul]

def proj (d : ∀ i, Matrix (Fin (a (i + 1))) (Fin (a i)) A) (H : ∀ i, Matrix (Fin (a i)) (Fin (a (i + 1))) A) :
    ∀ i, Matrix (Fin (a i)) (Fin (a i)) A
  | 0 => 1 - H 0 * d 0
  | i + 1 => 1 - (d i * H i + H (i + 1) * d (i + 1))

variable {H : ∀ i, Matrix (Fin (a i)) (Fin (a (i + 1))) A}

theorem proj_chain (dd : ∀ i, d (i + 1) * d i = 0) (i : ℕ) : proj d H (i + 1) * d i = d i * proj d H i := by
  cases i with
  | zero =>
    simp only [proj, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
      dd, Matrix.mul_zero, add_zero]
  | succ i =>
    simp only [proj, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, dd, Matrix.mul_zero, add_zero]
    rw [← Matrix.mul_assoc (d (i + 1)) (d i), dd, Matrix.zero_mul, zero_add]

theorem proj_idem (dd : ∀ i, d (i + 1) * d i = 0) (h1 : ∀ i, H i * d i * H i = H i) (h2 : ∀ i, H i * H (i + 1) = 0)
    (i : ℕ) : proj d H i * proj d H i = proj d H i := by
  cases i with
  | zero =>
    have e : H 0 * d 0 * (H 0 * d 0) = H 0 * d 0 := by rw [← Matrix.mul_assoc, h1]
    simp only [proj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, e, sub_self, sub_zero]
  | succ i =>
    have e1 : d i * H i * (d i * H i) = d i * H i := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (H i), h1]
    have e2 : H (i + 1) * d (i + 1) * (H (i + 1) * d (i + 1)) = H (i + 1) * d (i + 1) := by
      rw [← Matrix.mul_assoc, h1]
    have e3 : d i * H i * (H (i + 1) * d (i + 1)) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (H i), h2, Matrix.zero_mul, Matrix.mul_zero]
    have e4 : H (i + 1) * d (i + 1) * (d i * H i) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (d (i + 1)), dd, Matrix.zero_mul, Matrix.mul_zero]
    simp only [proj, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      e1, e2, e3, e4]
    abel

theorem keep_col {i : ℕ} {x : Fin (a i)} (h : isNonPivotIndex a i₀ p.val q.val i x) (y : Fin (a i)) :
    (∀ j, (e : i = j + 1) → ∀ z, unitInverseHomotopy a i₀ p.val q.val w j z (Fin.cast (congrArg a e) x) = 0) ∧
      (unitInverseHomotopy a i₀ p.val q.val w i * d i) x y = 0 := by
  refine ⟨fun j e z => hmat_apply_eq_zero_of_col_ne (fun f => h.2 ⟨by omega, f.2⟩) z, ?_⟩
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun z _ => by rw [hmat_apply_eq_zero_of_row_ne h.1, zero_mul]

theorem proj_keep {i : ℕ} {x y : Fin (a i)} (hx : isNonPivotIndex a i₀ p.val q.val i x) (hy : isNonPivotIndex a i₀ p.val q.val i y) :
    proj d (unitInverseHomotopy a i₀ p.val q.val w) i x y = (1 : Matrix (Fin (a i)) (Fin (a i)) A) x y := by
  cases i with
  | zero => rw [proj, Matrix.sub_apply, (keep_col hx y).2, sub_zero]
  | succ i =>
    rw [proj, Matrix.sub_apply, Matrix.add_apply, (keep_col hx y).2, add_zero, sub_eq_self, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun z _ => by rw [hmat_apply_eq_zero_of_col_ne (fun f => hy.2 ⟨by omega, f.2⟩), mul_zero]

theorem proj_q (hw : d i₀ p q * w = 1) (y : Fin (a i₀)) :
    proj d (unitInverseHomotopy a i₀ p.val q.val w) i₀ y q = 0 := by
  have e : (unitInverseHomotopy a i₀ p.val q.val w i₀ * d i₀) y q = (1 : Matrix (Fin (a i₀)) (Fin (a i₀)) A) y q := by
    rw [hmat_mul_apply_eq_ite, Matrix.one_apply, mul_comm, hw]
  cases i₀ with
  | zero => rw [proj, Matrix.sub_apply, e, sub_self]
  | succ j =>
    rw [proj, Matrix.sub_apply, Matrix.add_apply, e, hmat_eq_zero_of_ne (show j ≠ j + 1 by omega), Matrix.mul_zero,
      Matrix.zero_apply, zero_add, sub_self]

theorem proj_p (hw : d i₀ p q * w = 1) (z : Fin (a (i₀ + 1))) :
    proj d (unitInverseHomotopy a i₀ p.val q.val w) (i₀ + 1) p z = 0 := by
  have e : (d i₀ * unitInverseHomotopy a i₀ p.val q.val w i₀) p z = (1 : Matrix (Fin (a (i₀ + 1))) (Fin (a (i₀ + 1))) A) p z := by
    rw [mul_hmat_apply_eq_ite, hw, Matrix.one_apply]
    simp only [eq_comm]
  rw [proj, Matrix.sub_apply, Matrix.add_apply, e, hmat_eq_zero_of_ne (show i₀ + 1 ≠ i₀ by omega), Matrix.zero_mul,
    Matrix.zero_apply, add_zero, sub_self]

theorem split_step (dd : ∀ i, d (i + 1) * d i = 0) (hu : IsUnit (d i₀ p q)) :
    ∃ (b : ℕ → ℕ) (d' : ∀ i, Matrix (Fin (b (i + 1))) (Fin (b i)) A) (dd' : ∀ i, d' (i + 1) * d' i = 0)
      (I : toCC b d' dd' ⟶ toCC a d dd) (Pr : toCC a d dd ⟶ toCC b d' dd'),
      (∀ i, b i ≤ a i) ∧ b i₀ < a i₀ ∧
        Nonempty (Homotopy (I ≫ Pr) (𝟙 _)) ∧ Nonempty (Homotopy (Pr ≫ I) (𝟙 _)) := by
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  let π := proj d (unitInverseHomotopy a i₀ p.val q.val w)
  let K := fun i => isNonPivotIndex a i₀ p.val q.val i
  let b : ℕ → ℕ := fun i => Fintype.card {x // K i x}
  let s : ∀ i, Fin (b i) → Fin (a i) := fun i k => ((Fintype.equivFin {x // K i x}).symm k).val
  have hs : ∀ i k, K i (s i k) := fun i k => ((Fintype.equivFin {x // K i x}).symm k).2
  have inj : ∀ i, Function.Injective (s i) := fun i =>
    Subtype.val_injective.comp (Fintype.equivFin {x // K i x}).symm.injective
  let u : ∀ i, Matrix (Fin (a i)) (Fin (b i)) A := fun i => (π i).submatrix id (s i)
  let v : ∀ i, Matrix (Fin (b i)) (Fin (a i)) A := fun i => (π i).submatrix (s i) id
  have hπ : ∀ i, π i * π i = π i := proj_idem dd (hmat_mul_d_mul_hmat hw) hmat_mul_hmat_succ
  have hc : ∀ i, π (i + 1) * d i = d i * π i := proj_chain dd
  have hvu : ∀ i, v i * u i = 1 := fun i => by
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hπ]
    ext k l
    have e : π i (s i k) (s i l) = (1 : Matrix (Fin (a i)) (Fin (a i)) A) (s i k) (s i l) := proj_keep (hs i k) (hs i l)
    rw [Matrix.submatrix_apply, e, Matrix.one_apply, Matrix.one_apply]
    simp only [(inj i).eq_iff]
  have huv : ∀ i, u i * v i = π i := fun i => by
    ext y z
    have hrm : ∀ x, ¬ K i x → π i y x * π i x z = 0 := by
      intro x hx
      rcases Classical.em (i = i₀ ∧ x.val = q.val) with ⟨rfl, e⟩ | h1
      · have e0 : π i y q = 0 := proj_q hw y
        rw [show x = q from Fin.ext e, e0, zero_mul]
      · rcases Classical.em (i = i₀ + 1 ∧ x.val = p.val) with ⟨rfl, e⟩ | h2
        · have e0 : π (i₀ + 1) p z = 0 := proj_p hw z
          rw [show x = p from Fin.ext e, e0, mul_zero]
        · exact absurd ⟨h1, h2⟩ hx
    conv_rhs => rw [← hπ i]
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_equiv (Fintype.equivFin {x // K i x}).symm
      (fun k => u i y k * v i k z) (fun x => π i y x.val * π i x.val z) (fun _ => rfl),
      ← Finset.sum_subtype (Finset.univ.filter (K i)) (by simp) (fun x => π i y x * π i x z)]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hrm x ?_
    simpa using hx
  have hπu : ∀ i, π i * u i = u i := fun i => by rw [← huv i, Matrix.mul_assoc, hvu, Matrix.mul_one]
  have hvπ : ∀ i, v i * π i = v i := fun i => by rw [← huv i, ← Matrix.mul_assoc, hvu, Matrix.one_mul]
  let d' : ∀ i, Matrix (Fin (b (i + 1))) (Fin (b i)) A := fun i => v (i + 1) * d i * u i
  have hI : ∀ i, d i * u i = u (i + 1) * d' i := fun i => by
    simp only [d', ← Matrix.mul_assoc, huv, hc]
    rw [Matrix.mul_assoc, hπu]
  have hP : ∀ i, d' i * v i = v (i + 1) * d i := fun i => by
    simp only [d', Matrix.mul_assoc, huv, ← hc]
    rw [← Matrix.mul_assoc, hvπ]
  have dd' : ∀ i, d' (i + 1) * d' i = 0 := fun i => by
    have e : d' (i + 1) * d' i = v (i + 1 + 1) * d (i + 1) * (u (i + 1) * d' i) := Matrix.mul_assoc _ _ _
    rw [e, ← hI, ← Matrix.mul_assoc, Matrix.mul_assoc (v _) (d (i + 1)), dd, Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨b, d', dd', hom2 d' dd' d dd u hI, hom2 d dd d' dd' v hP, fun i => ?_, ?_,
    ⟨Homotopy.ofEq (hom2_comp_one hvu)⟩, hom2_comp_htpy (unitInverseHomotopy a i₀ p.val q.val w) (huv 0) (fun i => huv (i + 1))⟩
  · exact (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le
  · exact (Fintype.card_subtype_lt (x := q) fun h => h.1 ⟨rfl, rfl⟩).trans_eq (Fintype.card_fin _)

end ArtinGaloisProofs.MinimalModelGaussianElimination
