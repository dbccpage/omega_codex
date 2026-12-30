import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.FiniteModelHecke
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.LimitComplexComparison
open ArtinGalois.Fam
variable {R S : Type} [CommRing R] [CommRing S] {a b c : ℕ → ℕ}

abbrev MatrixFamily (R : Type) (a b : ℕ → ℕ) : Type := ∀ i, Matrix (Fin (b i)) (Fin (a i)) R
abbrev DifferentialFamily (R : Type) (a : ℕ → ℕ) : Type := ∀ i, Matrix (Fin (a (i + 1))) (Fin (a i)) R
abbrev EndomorphismFamily (R : Type) (a : ℕ → ℕ) : Type := ∀ i, Matrix (Fin (a i)) (Fin (a i)) R
def cmp (G : MatrixFamily R b c) (F : MatrixFamily R a b) : MatrixFamily R a c := fun i => G i * F i
def mp (φ : R →+* S) {a b : ℕ → ℕ} (F : MatrixFamily R a b) : MatrixFamily S a b := fun i => (F i).map φ
def dp (φ : R →+* S) {a : ℕ → ℕ} (d : DifferentialFamily R a) : DifferentialFamily S a := fun i => (d i).map φ

variable {da : DifferentialFamily R a} {db : DifferentialFamily R b} {dc : DifferentialFamily R c} {F F' F'' : MatrixFamily R a b}

theorem cm_one : IsCM da da (fun _ => 1) := fun i => by rw [Matrix.mul_one, Matrix.one_mul]

theorem cm_cmp {G : MatrixFamily R b c} (hG : IsCM db dc G) (hF : IsCM da db F) : IsCM da dc (cmp G F) := by
  intro i
  simp only [cmp]
  rw [← Matrix.mul_assoc, hG i, Matrix.mul_assoc, hF i, ← Matrix.mul_assoc]

theorem h_refl (F : MatrixFamily R a b) : MatrixFamiliesHomotopic da db F F :=
  ⟨fun _ => 0, by simp, fun i => by simp⟩

theorem h_symm (h : MatrixFamiliesHomotopic da db F F') : MatrixFamiliesHomotopic da db F' F := by
  obtain ⟨k, h0, hk⟩ := h
  refine ⟨fun i => -k i, ?_, fun i => ?_⟩
  · rw [Matrix.neg_mul, ← h0, neg_sub]
  · rw [Matrix.neg_mul, Matrix.mul_neg, ← neg_sub (F (i + 1)), hk i]; abel

theorem h_trans (h : MatrixFamiliesHomotopic da db F F') (h' : MatrixFamiliesHomotopic da db F' F'') : MatrixFamiliesHomotopic da db F F'' := by
  obtain ⟨k, h0, hk⟩ := h
  obtain ⟨l, l0, hl⟩ := h'
  refine ⟨fun i => k i + l i, ?_, fun i => ?_⟩
  · rw [Matrix.add_mul, ← h0, ← l0]; abel
  · rw [Matrix.add_mul, Matrix.mul_add, ← sub_add_sub_cancel _ (F' (i + 1)), hk i, hl i]; abel

theorem h_left {G : MatrixFamily R b c} (hG : IsCM db dc G) (h : MatrixFamiliesHomotopic da db F F') : MatrixFamiliesHomotopic da dc (cmp G F) (cmp G F') := by
  obtain ⟨k, h0, hk⟩ := h
  refine ⟨fun i => G i * k i, ?_, fun i => ?_⟩
  · simp only [cmp]; rw [← Matrix.mul_sub, h0, Matrix.mul_assoc]
  · simp only [cmp]
    rw [← Matrix.mul_sub, hk i, Matrix.mul_add, ← Matrix.mul_assoc, ← hG i, Matrix.mul_assoc, Matrix.mul_assoc]

theorem h_right {G G' : MatrixFamily R b c} (hF : IsCM da db F) (h : MatrixFamiliesHomotopic db dc G G') : MatrixFamiliesHomotopic da dc (cmp G F) (cmp G' F) := by
  obtain ⟨k, h0, hk⟩ := h
  refine ⟨fun i => k i * F (i + 1), ?_, fun i => ?_⟩
  · simp only [cmp]; rw [← Matrix.sub_mul, h0, Matrix.mul_assoc, hF 0, ← Matrix.mul_assoc]
  · simp only [cmp]
    rw [← Matrix.sub_mul, hk i, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc (k (i + 1)) (db (i + 1)),
      hF (i + 1)]
    simp only [Matrix.mul_assoc]

theorem cmp_assoc {d : ℕ → ℕ} (H : MatrixFamily R c d) (G : MatrixFamily R b c) (F : MatrixFamily R a b) : cmp (cmp H G) F = cmp H (cmp G F) :=
  funext fun i => Matrix.mul_assoc _ _ _

theorem mp_cmp (φ : R →+* S) (G : MatrixFamily R b c) (F : MatrixFamily R a b) : mp φ (cmp G F) = cmp (mp φ G) (mp φ F) :=
  funext fun _ => Matrix.map_mul

theorem mp_one (φ : R →+* S) : mp φ (fun _ => 1 : MatrixFamily R a a) = fun _ => 1 :=
  funext fun _ => Matrix.map_one _ (map_zero _) (map_one _)

theorem h_mp (φ : R →+* S) (h : MatrixFamiliesHomotopic da db F F') : MatrixFamiliesHomotopic (dp φ da) (dp φ db) (mp φ F) (mp φ F') := by
  obtain ⟨k, h0, hk⟩ := h
  refine ⟨fun i => (k i).map φ, ?_, fun i => ?_⟩
  · simp only [mp, dp]
    rw [← Matrix.map_mul, ← h0, Matrix.map_sub _ (map_sub φ)]
  · simp only [mp, dp]
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ), ← hk i, Matrix.map_sub _ (map_sub φ)]

theorem cohomologyMap_mk₇ (hF : IsCM da db F) (i : ℕ) (x : Cy da i) :
    cohomologyMapOfChainMap hF i (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨F i *ᵥ (x : Fin (a i) → R), mulVec_mem_matrixComplexCycles hF i x x.2⟩ := rfl

theorem hmapF_eq_of_homotopic (hF : IsCM da db F) (hF' : IsCM da db F') (h : MatrixFamiliesHomotopic da db F F') (i : ℕ) : cohomologyMapOfChainMap hF i = cohomologyMapOfChainMap hF' i := by
  obtain ⟨k, h0, hk⟩ := h
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [cohomologyMap_mk₇, cohomologyMap_mk₇, Submodule.Quotient.eq, Submodule.mem_comap]
  show F i *ᵥ (x : Fin (a i) → R) - F' i *ᵥ (x : Fin (a i) → R) ∈ Bd db i
  have hx : da i *ᵥ (x : Fin (a i) → R) = 0 := x.2
  cases i with
  | zero => rw [← Matrix.sub_mulVec, h0, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]; exact zero_mem _
  | succ i =>
    refine ⟨k i *ᵥ (x : Fin (a (i + 1)) → R), ?_⟩
    rw [Matrix.mulVecLin_apply, ← Matrix.sub_mulVec, hk i, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hx, Matrix.mulVec_zero, add_zero]

theorem cohomologyMap_comp {G : MatrixFamily R b c} (hG : IsCM db dc G) (hF : IsCM da db F) (hGF : IsCM da dc (cmp G F)) (i : ℕ) :
    cohomologyMapOfChainMap hGF i = cohomologyMapOfChainMap hG i ∘ₗ cohomologyMapOfChainMap hF i := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [LinearMap.comp_apply, cohomologyMap_mk₇, cohomologyMap_mk₇, cohomologyMap_mk₇]
  congr 1
  apply Subtype.ext
  exact (Matrix.mulVec_mulVec (x : Fin (a i) → R) (G i) (F i)).symm

theorem cohomologyMap_congr₄ (e : F = F') (hF : IsCM da db F) (hF' : IsCM da db F') (i : ℕ) : cohomologyMapOfChainMap hF i = cohomologyMapOfChainMap hF' i := by
  subst e; rfl

theorem cohomologyMap_one₃ (h : IsCM da da (fun _ => 1)) (i : ℕ) : cohomologyMapOfChainMap h i = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [cohomologyMap_mk₇, LinearMap.id_apply]
  congr 1
  exact Subtype.ext (Matrix.one_mulVec _)

section ends
variable {d : DifferentialFamily R a} {x y : EndomorphismFamily R a}
theorem cm_mul (hx : IsCM d d x) (hy : IsCM d d y) : IsCM d d (x * y) := cm_cmp hx hy
theorem cm_unit : IsCM d d (1 : EndomorphismFamily R a) := cm_one
theorem cm_sub (hx : IsCM d d x) (hy : IsCM d d y) : IsCM d d (x - y) := fun i => by
  rw [Pi.sub_apply, Pi.sub_apply, Matrix.mul_sub, Matrix.sub_mul, hx i, hy i]
theorem cm_pow (hx : IsCM d d x) : ∀ n : ℕ, IsCM d d (x ^ n)
  | 0 => by rw [pow_zero]; exact cm_unit
  | n + 1 => by rw [pow_succ]; exact cm_mul (cm_pow hx n) hx
theorem cohomologyMap_mul₃ (hx : IsCM d d x) (hy : IsCM d d y) (h : IsCM d d (x * y)) (i : ℕ) :
    cohomologyMapOfChainMap h i = cohomologyMapOfChainMap hx i * cohomologyMapOfChainMap hy i := cohomologyMap_comp hx hy h i
theorem cohomologyMap_pow (hx : IsCM d d x) (i : ℕ) : ∀ n : ℕ, cohomologyMapOfChainMap (cm_pow hx n) i = cohomologyMapOfChainMap hx i ^ n
  | 0 => by
    rw [cohomologyMap_congr₄ (pow_zero x) (cm_pow hx 0) cm_unit i, pow_zero]; exact cohomologyMap_one₃ _ i
  | n + 1 => by
    rw [cohomologyMap_congr₄ (pow_succ x n) (cm_pow hx (n + 1)) (cm_mul (cm_pow hx n) hx) i,
      cohomologyMap_mul₃ (cm_pow hx n) hx (cm_mul (cm_pow hx n) hx) i, cohomologyMap_pow hx i n, ← pow_succ]
theorem cohomologyMap_sub (hx : IsCM d d x) (hy : IsCM d d y) (h : IsCM d d (x - y)) (i : ℕ) :
    cohomologyMapOfChainMap h i = cohomologyMapOfChainMap hx i - cohomologyMapOfChainMap hy i := by
  apply LinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [LinearMap.sub_apply, cohomologyMap_mk₇, cohomologyMap_mk₇, cohomologyMap_mk₇, ← Submodule.Quotient.mk_sub]
  congr 1
  apply Subtype.ext
  exact Matrix.sub_mulVec (x i) (y i) (v : Fin (a i) → R)
theorem h_pow (hx : IsCM d d x) (h : MatrixFamiliesHomotopic d d (x * x) x) : ∀ n : ℕ, MatrixFamiliesHomotopic d d (x ^ (n + 1)) x
  | 0 => by rw [pow_one]; exact h_refl _
  | n + 1 => by rw [pow_succ]; exact h_trans (h_right hx (h_pow hx h n)) h
theorem homotopy_pow_commute (hx : IsCM d d x) (hy : IsCM d d y) (h : MatrixFamiliesHomotopic d d (x * y) (y * x)) :
    ∀ n : ℕ, MatrixFamiliesHomotopic d d (x ^ n * y) (y * x ^ n)
  | 0 => by rw [pow_zero, one_mul, mul_one]; exact h_refl _
  | n + 1 => by
    have e1 : x ^ (n + 1) * y = x ^ n * (x * y) := by rw [pow_succ, mul_assoc]
    have e2 : x ^ n * (y * x) = (x ^ n * y) * x := by rw [mul_assoc]
    have e3 : (y * x ^ n) * x = y * x ^ (n + 1) := by rw [mul_assoc, pow_succ]
    rw [e1, ← e3]
    refine h_trans (h_left (cm_pow hx n) h) ?_
    show MatrixFamiliesHomotopic d d (x ^ n * (y * x)) ((y * x ^ n) * x)
    rw [e2]
    exact h_right hx (homotopy_pow_commute hx hy h n)
theorem mp_mul (φ : R →+* S) (x y : EndomorphismFamily R a) : mp φ (x * y) = mp φ x * mp φ y := mp_cmp φ x y
theorem mp_pow (φ : R →+* S) (x : EndomorphismFamily R a) : ∀ n : ℕ, mp φ (x ^ n) = mp φ x ^ n
  | 0 => by rw [pow_zero, pow_zero]; exact mp_one φ
  | n + 1 => by rw [pow_succ, pow_succ, mp_mul, mp_pow φ x n]
end ends
end ArtinGaloisProofs.LimitComplexComparison
