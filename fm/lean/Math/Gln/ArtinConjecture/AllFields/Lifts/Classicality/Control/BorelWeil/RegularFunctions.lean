import Gln.ArtinConjecture.AllFields.Lifts.Classicality.Control.BorelWeil.HermitianFunctions
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.ExistenceUniqueness
noncomputable section
open scoped ComplexConjugate
namespace ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.BorelWeil₃
open Matrix
variable {N m : ℕ} {F : Type} [Field F] {τ : Fin m → F →+* ℂ}

abbrev ComplexGLProduct₃ (N m : ℕ) : Type := Fin m → GL (Fin N) ℂ

variable (N m) in
def reg : Subalgebra ℂ (ComplexGLProduct₃ N m → ℂ) := Algebra.adjoin ℂ {f | ∃ i, (∃ j k, f = fun x => (x i).val j k) ∨ f = fun x => (x i).val.det⁻¹}

variable {f w : ComplexGLProduct₃ N m → ℂ}

theorem reg_ent (i j k) : (fun x => (x i).val j k) ∈ reg N m := Algebra.subset_adjoin ⟨i, .inl ⟨j, k, rfl⟩⟩
theorem reg_det (i) : (fun x => (x i).val.det⁻¹) ∈ reg N m := Algebra.subset_adjoin ⟨i, .inr rfl⟩
theorem reg_const (c : ℂ) : (fun _ => c) ∈ reg N m := algebraMap_mem _ c
theorem reg_mul (a : f ∈ reg N m) (b : w ∈ reg N m) : (fun x => f x * w x) ∈ reg N m := mul_mem a b
theorem reg_sum {ι : Type} [Fintype ι] {f : ι → ComplexGLProduct₃ N m → ℂ} (h : ∀ i, f i ∈ reg N m) : (fun x => ∑ i, f i x) ∈ reg N m := by
  rw [← Finset.sum_fn]; exact sum_mem fun i _ => h i
theorem reg_prod {ι : Type} [Fintype ι] {f : ι → ComplexGLProduct₃ N m → ℂ} (h : ∀ i, f i ∈ reg N m) : (fun x => ∏ i, f i x) ∈ reg N m := by
  rw [← Finset.prod_fn]; exact prod_mem fun i _ => h i
theorem reg_eval {ι : Type} {f : ι → ComplexGLProduct₃ N m → ℂ} (h : ∀ i, f i ∈ reg N m) (P : MvPolynomial ι ℂ) : (fun x => P.eval (f · x)) ∈ reg N m := by
  induction P using MvPolynomial.induction_on <;> simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  next c => exact reg_const c
  next a b => exact add_mem a b
  next a => exact reg_mul a (h _)

theorem reg_move (h : f ∈ reg N m) (a b) : (fun x => f (a * x * b)) ∈ reg N m := by
  induction h using Algebra.adjoin_induction with
  | algebraMap c => exact reg_const c
  | add _ _ _ _ u v => exact add_mem u v
  | mul _ _ _ _ u v => exact mul_mem u v
  | mem _ h =>
    obtain ⟨i, ⟨j, k, rfl⟩ | rfl⟩ := h <;> simp only [Pi.mul_apply, Units.val_mul, Matrix.mul_apply, det_mul, mul_inv]
    exacts [reg_sum fun _ => reg_mul (reg_sum fun _ => reg_mul (reg_const _) (reg_ent _ _ _)) (reg_const _), reg_mul (reg_mul (reg_const _) (reg_det i)) (reg_const _)]

theorem isCoef (h : f ∈ reg N m) : IsCoef f := by
  induction h using Algebra.adjoin_induction with
  | algebraMap c => simpa using! isCoef_char (G := ComplexGLProduct₃ N m) (f := 1) c (by simp) (by simp)
  | add _ _ _ _ u v => exact u.add v
  | mul _ _ _ _ u v => exact u.mul v
  | mem _ h =>
    obtain ⟨i, ⟨j, k, rfl⟩ | rfl⟩ := h
    · exact ⟨Fin N, inferInstance, fun x => (x i).val, Pi.single j 1, Pi.single k 1, fun _ _ => rfl, fun _ => rfl, by simp⟩
    · simpa using isCoef_char (f := fun x : ComplexGLProduct₃ N m => (x i).val.det⁻¹) 1 (by simp [mul_comm]) (by simp [star_eq_conjTranspose])

def ev (x : Fin m → Matrix (Fin N) (Fin N) ℂ) : MvPolynomial (Fin m × Fin N × Fin N) ℂ →+* ℂ := MvPolynomial.eval fun z => x z.1 z.2.1 z.2.2

def minor {k : ℕ} (i : Fin m) (e : Fin k → Fin N) : MvPolynomial (Fin m × Fin N × Fin N) ℂ := (of fun a b => MvPolynomial.X (i, e a, e b)).det

theorem ev_minor {k : ℕ} (x) (i : Fin m) (e : Fin k → Fin N) : ev x (minor i e) = ((x i).submatrix e e).det := by
  rw [minor, RingHom.map_det]; congr 1; ext; simp [ev]

theorem exists_pol (h : f ∈ reg N m) : ∃ (D : ℕ) (P : _), ∀ x : ComplexGLProduct₃ N m, f x * (∏ i, (x i).val.det) ^ D = ev (fun i => (x i).val) P := by
  induction h using Algebra.adjoin_induction with
  | algebraMap c => exact ⟨0, .C c, by simp [ev]⟩
  | add _ _ _ _ u v =>
    obtain ⟨⟨D, P, u⟩, E, Q, v⟩ := u, v
    exact ⟨D + E, P * (∏ i, minor i id) ^ E + Q * (∏ i, minor i id) ^ D, fun x => by simp [ev_minor, ← u, ← v]; ring⟩
  | mul _ _ _ _ u v =>
    obtain ⟨⟨D, P, u⟩, E, Q, v⟩ := u, v
    exact ⟨D + E, P * Q, fun x => by simp [← u, ← v]; ring⟩
  | mem _ h =>
    obtain ⟨i, ⟨j, k, rfl⟩ | rfl⟩ := h
    · exact ⟨0, .X (i, j, k), by simp [ev]⟩
    · exact ⟨1, ∏ j ∈ {i}ᶜ, minor j id, fun x => by rw [Fintype.prod_eq_mul_prod_compl i]; simp [ev_minor, (x i).det_ne_zero]⟩

variable (τ) in
def up : GL (Fin N) F →* ComplexGLProduct₃ N m := MonoidHom.pi fun i => GeneralLinearGroup.map (τ i)

variable (inj : Function.Injective τ)
include inj

theorem dense (Z : Fin N → Fin N → Prop) (irr : ∀ j, ¬ Z j j) (Q) (one : ev (N := N) (m := m) 1 Q ≠ 0) (h : f ∈ reg N m) (k : w ∈ reg N m)
    (o : ∀ y : GL (Fin N) F, (∀ j k, Z j k → y.val j k = 0) → ev (fun i => (up τ y i).val) Q ≠ 0 → f (up τ y) = w (up τ y))
    (x : ComplexGLProduct₃ N m) (z : ∀ i j k, Z j k → (x i).val j k = 0) : f x = w x := by
  classical
  obtain ⟨D, P, e⟩ := exists_pol (sub_mem h k)
  obtain ⟨μ, hμ⟩ : ∃ μ : MvPolynomial (Fin m × Fin N × Fin N) ℂ →ₐ[ℂ] _, ∀ (x : Fin m → Matrix (Fin N) (Fin N) ℂ) P,
      ev x (μ P) = ev (fun i => of fun j k => if Z j k then 0 else x i j k) P :=
    ⟨MvPolynomial.aeval fun z => if Z z.2.1 z.2.2 then 0 else .X z, fun x P => by
      induction P using MvPolynomial.induction_on with
      | C => simp [ev]
      | add _ _ a b => simp only [map_add, a, b]
      | mul_X _ z a => simp only [map_mul, a]; by_cases c : Z z.2.1 z.2.2 <;> simp [ev, c]⟩
  have fix {P} (e : μ P = 0) (x : Fin m → Matrix (Fin N) (Fin N) ℂ) (z : ∀ i j k, Z j k → x i j k = 0) : ev x P = 0 := by
    rw [← (ev x).map_zero, ← e, hμ]; congr 2; ext i j k; by_cases c : Z j k <;> simp [c, z]
  have : μ (P * (Q * ∏ i, minor i id)) = 0 := eq_zero_of_emb inj fun y => by
    let Y : Matrix (Fin N) (Fin N) F := of fun j k => if Z j k then 0 else y (j, k)
    refine (hμ (fun i => of fun j k => τ i (y (j, k))) _).trans ((congrArg (ev · _)
      (show _ = fun i => (τ i).mapMatrix Y by ext i j k; simp [Y, apply_ite (τ i)])).trans (by_contra fun n => ?_))
    simp only [map_mul, map_prod, ev_minor, submatrix_id_id, ← RingHom.map_det, mul_eq_zero, not_or] at n
    obtain ⟨g, a, b⟩ : ∃ g : GL (Fin N) F, (∀ j k, Z j k → g.val j k = 0) ∧ (fun i => (τ i).mapMatrix Y) = fun i => (up τ g i).val := by
      obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin m)
      · exact ⟨1, fun j k c => one_apply_ne fun e => irr k (e ▸ c), Subsingleton.elim ..⟩
      · exact ⟨.mkOfDetNeZero Y fun z => n.2.2 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [z, map_zero])), fun j k c => if_pos c, rfl⟩
    rw [b, ← e] at n
    exact n.1 (by simp [o g a n.2.1])
  obtain c | c := mul_eq_zero.1 ((map_mul μ _ _).symm.trans this)
  · exact sub_eq_zero.1 ((mul_eq_zero.1 ((e x).trans (fix c _ z))).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (x i).det_ne_zero)))
  · exact (one (by simpa [ev_minor] using fix c 1 fun _ j k c => one_apply_ne fun e => irr k (e ▸ c))).elim

theorem lift_eqv (h : f ∈ reg N m) (k : w ∈ reg N m) (e : ∀ x b : GL (Fin N) F, b.val.BlockTriangular id → f (up τ (x * b)) = w (up τ b) * f (up τ x))
    (b : ComplexGLProduct₃ N m) (t : ∀ i, (b i).val.BlockTriangular id) (x) : f (x * b) = w b * f x :=
  dense (f := fun b => f (x * b)) inj (· > ·) lt_irrefl 1 (by simp) (by simpa using reg_move h x 1) (reg_mul k (reg_const (f x))) (fun b t _ =>
    dense (f := fun x => f (x * up τ b)) inj (fun _ _ => False) nofun 1 (by simp) (by simpa using reg_move h 1 (up τ b)) (reg_mul (reg_const (w (up τ b))) h)
      (fun x _ _ => by simpa using e x b t) x nofun) b fun i _ _ c => t i c

theorem big_cell (h : f ∈ reg N m) (k : w ∈ reg N m)
    (e : ∀ a b : ComplexGLProduct₃ N m, (∀ i, (a i).val.BlockTriangular id) → (∀ i, (b i).val.BlockTriangular id) → f (star a * b) = w (star a * b)) : f = w := by
  refine funext fun x => dense inj (fun _ _ => False) nofun (∏ i, ∏ k : Fin (N + 1), minor i (Fin.castLE k.is_le))
    (by simp [ev_minor, submatrix_one _ (Fin.castLE_injective _)]) h k (fun y _ => ?_) x nofun
  generalize up τ y = x
  simp only [map_prod, ev_minor, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]
  intro n
  have lu i : ∃ a b : GL (Fin N) ℂ, a.val.BlockTriangular id ∧ b.val.BlockTriangular id ∧ x i = star a * b := by
    obtain ⟨L, U, l, -, u, e⟩ := ChangeOfWeight.IwahoriLUDecomposition.exists_LU (g := (x i).val) fun k hk => n i ⟨k, by omega⟩
    obtain ⟨⟨L, rfl⟩, U, rfl⟩ := IsUnit.mul_iff.1 (e ▸ (x i).isUnit)
    exact ⟨star L, U, fun j k c => star_eq_zero.2 (l c), u.1, by rw [star_star]; exact Units.ext e⟩
  choose a b s t q using lu
  rw [show x = star a * b from funext q, e a b s t]

theorem mem_translateSpan_of_borel_equivariant (h : f ∈ reg N m) (k : w ∈ reg N m) (ne : w ≠ 0) {χ : ComplexGLProduct₃ N m → ℂ}
    (ef : ∀ b : ComplexGLProduct₃ N m, (∀ i, (b i).val.BlockTriangular id) → ∀ x, f (x * b) = χ b * f x)
    (ew : ∀ b : ComplexGLProduct₃ N m, (∀ i, (b i).val.BlockTriangular id) → ∀ x, w (x * b) = χ b * w x) : f ∈ sp w := by
  have key {f} (h : f ∈ reg N m) (e : ∀ b : ComplexGLProduct₃ N m, (∀ i, (b i).val.BlockTriangular id) → ∀ x, f (x * b) = χ b * f x) : ∃ Δ ∈ sp f, f ∈ sp Δ ∧ Δ ∈ reg N m ∧
      ∀ a b : ComplexGLProduct₃ N m, (∀ i, (a i).val.BlockTriangular id) → (∀ i, (b i).val.BlockTriangular id) → Δ (star a * b) = χ b * conj (χ a * Δ 1) := by
    obtain ⟨Δ, u, v, s⟩ := (isCoef h).herm
    exact ⟨Δ, u, v, translateSpan_le (U := (reg N m).toSubmodule) (fun g => by simpa using reg_move h g 1) u, fun a b x y => by
      rw [right_stability u (e b y), s, ← right_stability u (e a x), one_mul]⟩
  obtain ⟨Δ, -, u, r, e⟩ := key h ef
  obtain ⟨Θ, v, v', r', e'⟩ := key k ew
  have n : conj (Θ 1) ≠ 0 := fun z => by
    obtain rfl := big_cell inj r' (zero_mem _) fun a b x y => by simp [e' a b x y, z]
    exact ne ((Submodule.mem_bot ℂ).1 (translateSpan_le (f := (0 : ComplexGLProduct₃ N m → ℂ)) (U := ⊥) (fun _ => Submodule.zero_mem _) v'))
  refine translateSpan_le_of_mem₄ ?_ u
  rw [big_cell inj r (Subalgebra.smul_mem _ r' (conj (Δ 1) / conj (Θ 1))) fun a b x y => by
    simp only [Pi.smul_apply, smul_eq_mul, e a b x y, e' a b x y, map_mul]; field_simp]
  exact Submodule.smul_mem _ _ v

end ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.BorelWeil₃
