import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.LeftDerivations
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

namespace FormsAsCovers.Infinity.Capelli

open Finset Equiv Newton
open scoped ContDiff Matrix

variable {n : ℕ}

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A] {L : Matrix (Fin n) (Fin n) A} {u k : Matrix (Fin n) (Fin n) ℂ}

def between (u k : Matrix (Fin n) (Fin n) ℂ) (L : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A :=
  .of fun i j => ∑ a, ∑ b, (u i a * k b j) • L a b

lemma less_between (h : u * k = 1) (z : A) : less (between u k L) z = between u k (less L z) := by
  ext i j
  simp [less_apply, between, smul_sub, ← Finset.sum_smul, ← Matrix.mul_apply, h, Matrix.one_apply]

lemma sum_cons {M : Type*} [AddCommMonoid M] {r : ℕ} (F : (Fin (r + 1) → Fin n) → M) :
    ∑ i, F i = ∑ a, ∑ i, F (Fin.cons a i) :=
  ((Fin.consEquiv _).sum_comp F).symm.trans (Fintype.sum_prod_type _)

lemma word_between (h : u * k = 1) {r : ℕ} (i j : Fin r → Fin n) : word (between u k L) i j =
    ∑ a : Fin r → Fin n, ∑ b : Fin r → Fin n, ((∏ t, u (i t) (a t)) * ∏ t, k (b t) (j t)) • word L a b := by
  induction r generalizing L with
  | zero => simp [word]
  | succ r ih =>
    rw [word, less_between h, ih]
    simp only [sum_cons, between, Matrix.of_apply, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
    rw [smul_mul_smul_comm, Fin.prod_univ_succ, Fin.prod_univ_succ, mul_mul_mul_comm]
    rfl

lemma sum_injective {M : Type*} [AddCommMonoid M] (F : (Fin n → Fin n) → M)
    (h : ∀ i a b, a ≠ b → i a = i b → F i = 0) : ∑ i, F i = ∑ σ : Perm (Fin n), F σ := by
  refine (Fintype.sum_of_injective _ DFunLike.coe_injective _ F (fun i m => ?_) fun _ => rfl).symm
  obtain ⟨a, b, e, ne⟩ := Function.not_injective_iff.1 fun j : Function.Injective i =>
    m ⟨.ofBijective i j.bijective_of_finite, rfl⟩
  exact h i a b ne e

theorem cap_between (g : HasGLCommutators L) (h : u * k = 1) : cap (between u k L) = cap L := by
  have col (a : Fin n → Fin n) : ∑ b, (k.submatrix b id).det • word L a b = k.det • minor L a := by
    rw [sum_injective _ fun b s t ne e => by
      rw [Matrix.det_zero_of_row_eq ne (by ext; simp [e]), zero_smul], minor, smul_sum]
    simp only [Matrix.det_permute, mul_comm _ k.det, mul_smul, Int.cast_smul_eq_zsmul]
  have row : ∑ a : Fin n → Fin n, (∏ t, u t (a t)) • minor L a = u.det • cap L := by
    rw [sum_injective _ fun a s t ne e => ?_, ← u.det_transpose, Matrix.det_apply', Finset.sum_smul]
    · refine sum_congr rfl fun σ _ => ?_
      rw [mul_comm, mul_smul, Int.cast_smul_eq_zsmul]
      exact congrArg _ (minor_perm g σ id)
    have z := minor_perm g (swap s t) a
    rw [show a ∘ swap s t = a from funext (apply_swap_eq_self e), Perm.sign_swap ne] at z
    rw [eq_zero_of_neg (x := minor L a) (by simpa using z), smul_zero]
  have : cap (between u k L) = ∑ a : Fin n → Fin n, (∏ t, u t (a t)) • ∑ b, (k.submatrix b id).det • word L a b := by
    simp only [cap, minor, word_between h, smul_sum, ← (k.submatrix _ id).det_transpose]
    simp only [Matrix.det_apply', Finset.sum_smul, smul_sum]
    refine sum_comm.trans (sum_congr rfl fun a _ => sum_comm.trans (sum_congr rfl fun b _ => sum_congr rfl fun σ _ => ?_))
    rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul, smul_smul, mul_left_comm]
    rfl
  simp only [this, col, smul_comm _ k.det, ← smul_sum, row]
  rw [smul_smul, mul_comm, ← Matrix.det_mul, h, Matrix.det_one, one_smul]

theorem commute_capAt {L : Fin n → Fin n → A} (g : HasGLCommutators (traceless L)) (h : u * k = 1) {t : A}
    (e : ∀ i j, L i j * t = t * between u k (.of L) i j) (c) : Commute (capAt (traceless L) c) t := by
  let S : Subalgebra ℂ (A × A) :=
    { carrier := {B | SemiconjBy t B.2 B.1}
      mul_mem' := fun a b => a.mul_right b
      add_mem' := fun a b => a.add_right b
      algebraMap_mem' := fun c => (Algebra.commutes c t).symm }
  have s : t * capAt (traceless fun i j => between u k (.of L) i j) c = capAt (traceless L) c * t :=
    capAt_pair (traceless_pair (S := S) fun i j => (e i j).symm) c
  have r : ∑ i, between u k (.of L) i i = ∑ i, L i i := by
    simp only [between, Matrix.of_apply]
    refine sum_comm.trans (sum_congr rfl fun a _ => sum_comm.trans ?_)
    simp [← Finset.sum_smul, mul_comm (u _ _), ← Matrix.mul_apply, mul_eq_one_comm.1 h, Matrix.one_apply]
  have b : (traceless fun i j => between u k (.of L) i j) = between u k (traceless L) := by
    rw [traceless, traceless, r]; exact less_between h _
  rw [b, capAt, less_between h, cap_between (g.less fun _ _ => Algebra.commutes c _) h] at s
  exact s.symm

open Polynomial in
omit [Algebra ℂ A] in
lemma word_degree {r : ℕ} (i j : Fin r → Fin n) : (word (less (L.map C) X) i j).natDegree ≤ r ∧
    (word (less (L.map C) X) i j).coeff r = if i = j then (-1) ^ r else 0 := by
  induction r generalizing L with
  | zero => simp [word, Subsingleton.elim i j]
  | succ r ih =>
    have e : less (less (L.map C) X) 1 = less ((less L 1).map C) X := by
      refine Matrix.ext fun a b => ?_
      by_cases h : a = b <;> simp [less_apply, h, sub_right_comm]
    have d : (less (L.map C) X (i 0) (j 0)).natDegree ≤ 1 := by
      rw [less_apply, Matrix.map_apply]; split_ifs <;> compute_degree!
    obtain ⟨a, b⟩ := ih (L := less L 1) (i ∘ Fin.succ) (j ∘ Fin.succ)
    rw [word, e]
    refine ⟨(natDegree_mul_le_of_le d a).trans (by omega), ?_⟩
    have c := coeff_mul_add_eq_of_natDegree_le d a
    have q : i = j ↔ i 0 = j 0 ∧ i ∘ Fin.succ = j ∘ Fin.succ := by simp [funext_iff, Fin.forall_fin_succ]
    rw [add_comm 1] at c
    rw [c, b, less_apply]
    by_cases h : i 0 = j 0 <;> simp [q, h, pow_succ']

open Polynomial in
theorem exists_parameters {M : Type*} [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M] {f : M}
    (ne : f ≠ 0) {l : ℂ → ℂ} (h : ∀ c, capAt L c • f = l c • f) : ∃ μ : Fin n → ℂ, ∀ c, l c = ∏ i, (μ i - c) := by
  obtain ⟨φ, o⟩ := Module.Projective.exists_dual_eq_one ℂ ne
  let w := cap (less (L.map C) X)
  have d : w.natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans (word_degree _ _).1
  have top : w.coeff n = algebraMap ℂ A ((-1) ^ n) := by
    have (σ : Perm (Fin n)) : id = ⇑σ ↔ 1 = σ := DFunLike.coe_fn_eq (f := (1 : Perm (Fin n))) (g := σ)
    simp only [w, cap, minor, finsetSum_coeff, coeff_smul, (word_degree _ _).2, this]
    simp
  let P : ℂ[X] := X ^ n + ∑ r : Fin n, C ((-1) ^ n * φ (w.coeff r • f)) * X ^ (r : ℕ)
  have m : P.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have deg : P.natDegree = n := natDegree_eq_of_degree_eq_some
    ((degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _)).trans (degree_X_pow n))
  have ev (c) : l c = (-1) ^ n * P.eval c := by
    let v : A[X] →+* A := eval₂RingHom' (.id A) (algebraMap ℂ A c) fun x => Algebra.commute_algebraMap_right c _
    have hv (w) : v w = eval₂ (.id A) (algebraMap ℂ A c) w := rfl
    have e : capAt L c = v w := by
      rw [cap_map, less_map, capAt]
      congr 2
      · ext a b; simp [hv]
      · simp [hv]
    have t (r) : φ ((w.coeff r * algebraMap ℂ A c ^ r) • f) = φ (w.coeff r • f) * c ^ r := by
      rw [← map_pow, ← Algebra.commutes, mul_smul, algebraMap_smul]; simp [mul_comm]
    have := congrArg φ (h c)
    rw [e, hv, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le d), Finset.sum_smul, map_sum] at this
    simp only [RingHom.id_apply, t] at this
    rw [sum_range_succ, top, algebraMap_smul, map_smul, map_smul, o, sum_range] at this
    simp only [P, eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_assoc, ← mul_sum]
    have s : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [pow_right_comm]; simp
    simp only [smul_eq_mul] at this
    linear_combination -this - (∑ r : Fin n, φ (w.coeff r • f) * c ^ (r : ℕ)) * s
  have s := IsAlgClosed.splits P
  obtain ⟨r, e⟩ : ∃ r : List ℂ, ↑r = P.roots := Quot.exists_rep _
  have len : r.length = n := by rw [← deg, s.natDegree_eq_card_roots, ← e]; rfl
  refine ⟨fun i => r[i.1], fun c => ?_⟩
  have p := prod_neg (s := univ) fun i : Fin n => c - r[i.1]
  simp only [neg_sub, card_univ, Fintype.card_fin] at p
  rw [ev, p, s.eval_eq_prod_roots_of_monic m, ← e, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem]
  exact congrArg _ (Fintype.prod_equiv (finCongr len) _ _ fun _ => rfl)

end Algebra

lemma hasGLCommutators_leftFunDerivation (e) : HasGLCommutators (leftFunDerivation (n := n) e) := by
  have g : HasGLCommutators (.of (leftDer (n := n) e)) := fun a b c d => LinearMap.ext fun f => Weights.ext fun g z => by
    have l (i j) (f : Weights n) : (weyl e).L i j (toForm f) = toForm (leftDer e i j f) := Forms.ext fun x hx => by
      simp [L_apply e i j _ hx, wirtinger_toForm e f hx, hx, leftDer_apply hx.2, leftVectorField]
    have hx : (g, 1, 0) ∈ dom n := ⟨Function.ne_iff.2 ⟨a, one_ne_zero⟩, z⟩
    have := congrArg (fun B : FormOperator n => B (toForm f) (g, 1, 0) ∅) ((weyl e).L_L a b c d)
    split_ifs at this ⊢ <;> simpa [br, l, hx, exteriorUnit] using! this
  refine g.less fun a b => Commute.smul_left (commutator_eq_zero_iff_commute.1 ?_) _
  have (i : Fin n) : br (leftDer e i i) (leftDer e a b) = _ := g i i a b
  simp [sum_bracket, this]

def sandwich (h k : GL (Fin n) ℂ) : Mat n →ₗ[ℂ] Mat n where
  toFun g := Matrix.of.symm (h.1 * .of g * k.1)
  map_add' a b := show h.1 * (.of a + .of b) * k.1 = h.1 * .of a * k.1 + h.1 * .of b * k.1 by noncomm_ring
  map_smul' c a := show h.1 * (c • Matrix.of a) * k.1 = c • (h.1 * .of a * k.1) by
    rw [Matrix.mul_smul, Matrix.smul_mul]

lemma det_sandwich (h k : GL (Fin n) ℂ) {g : Mat n} :
    (Matrix.of (sandwich h k g)).det = 0 ↔ (Matrix.of g).det = 0 := by
  change (h.1 * Matrix.of g * k.1).det = 0 ↔ _
  simp [h.det_ne_zero, k.det_ne_zero]

def translate (h k : GL (Fin n) ℂ) : Module.End ℂ (Weights n) where
  toFun f := ⟨fun g => f (sandwich h k g), fun g d => (f.smooth (mt (det_sandwich h k).1 d)).comp g
    ((sandwich h k).toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt,
    fun _ d => f.eq_zero ((det_sandwich h k).2 d)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Weights.on (g : GL (Fin n) ℂ) : Weights n →ₗ[ℂ] ℂ where
  toFun f := f (Matrix.of.symm g.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma Weights.ext_on {f f' : Weights n} (h : ∀ g, f.on g = f'.on g) : f = f' :=
  Weights.ext fun g d => h (.mkOfDetNeZero (.of g) d)

@[simp] lemma on_translate (h k g : GL (Fin n) ℂ) (f : Weights n) : (translate h k f).on g = f.on (h * g * k) := rfl

lemma leftDer_translate (h k : GL (Fin n) ℂ) (e i j) :
    leftDer e i j * translate h k = 
      translate h k * between (h.1.map (tw e))ᵀ (h⁻¹.1.map (tw e))ᵀ (.of (leftDer e)) i j := by
  refine LinearMap.ext fun f => Weights.ext fun g d => ?_
  have d' := mt (det_sandwich h k).1 d
  have t (f : Weights n) (g) : translate h k f g = f (sandwich h k g) := rfl
  have v : sandwich h k (leftField i j g) = ∑ a, ∑ b, (h.1 a i * h⁻¹.1 j b) • leftField a b (sandwich h k g) := by
    have r (l) : ∑ b, h⁻¹.1 j b * sandwich h k g b l = ∑ s, g j s * k.1 s l := by
      change (h⁻¹.1 * (h.1 * Matrix.of g * k.1)) j l = (Matrix.of g * k.1) j l
      rw [mul_assoc, Units.inv_mul_cancel_left]
    ext a l
    rw [sum_comm]
    simp only [Finset.sum_apply, Pi.smul_apply, leftField, ite_mul, one_mul, zero_mul, smul_eq_mul, mul_ite, mul_zero,
      sum_ite_eq, mem_univ, ite_true, mul_assoc, ← mul_sum, r]
    simp [sandwich, Matrix.mul_apply, leftField, mul_sum, mul_assoc]
  rw [Module.End.mul_apply, leftDer_apply d, wirtinger_eq_of_eq_on_line (w := sandwich h k (leftField i j g))
    ((translate h k f).diff d) (f.diff d') (fun c => by rw [t, map_add, map_smul]), v, Module.End.mul_apply, t]
  simp only [wirtinger_sum_right, wirtinger_smul_right]
  simp [between, leftDer_apply d']

theorem capAt_translate (h k : GL (Fin n) ℂ) (e c) : Commute (capAt (leftFunDerivation e) c) (translate h k) := by
  refine commute_capAt (hasGLCommutators_leftFunDerivation e) ?_ (leftDer_translate h k e) c
  rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.inv_mul]; simp

variable (n) in
def envelope : Subalgebra ℂ (Module.End ℂ (Weights n)) := Algebra.adjoin ℂ {B | ∃ e i j, leftDer e i j = B}

lemma capAt_envelope (e c) : capAt (leftFunDerivation e) c ∈ envelope n :=
  capAt_mem (envelope n) (traceless_mem (L := leftDer e) fun i j => Algebra.subset_adjoin (by exact ⟨e, i, j, rfl⟩)) c

lemma envelope_translate {B} (b : B ∈ envelope n) (k) : Commute (translate 1 k) B := by
  refine mem_centralizer_singleton.1 (Algebra.adjoin_le ?_ b)
  rintro _ ⟨e, i, j, rfl⟩
  exact mem_centralizer_singleton.2 ((leftDer_translate 1 k e i j).trans (by simp [between, Matrix.one_apply])).symm

end FormsAsCovers.Infinity.Capelli
