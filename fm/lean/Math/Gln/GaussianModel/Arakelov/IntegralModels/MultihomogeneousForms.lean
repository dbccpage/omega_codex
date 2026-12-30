import Gln.GaussianModel.Arakelov.Statement.Heights
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section
namespace Arakelov.Statement
open MvPolynomial Finset
variable {σ σ' ι ι' A B K : Type} {b : σ → ι} {b' : σ' → ι'} [CommRing A] [CommRing B] {a a' c : ι → ℤ} {f g : MvPolynomial σ A}

open Classical in
def hyper (i : ι) : ι → ℤ := Pi.single i 1

theorem hyper_eq [DecidableEq ι] (i : ι) : hyper i = Pi.single i 1 := by rw [hyper]; congr!

@[simp] theorem sum_hyper [Fintype ι] (a : ι → ℤ) : ∑ i, a i • hyper i = a := by classical ext; simp [hyper_eq, Pi.single_apply]

namespace forms

theorem cast (h : f ∈ forms b A a) (e : a = c) : f ∈ forms b A c := e ▸ h

theorem X_mem (s) : X s ∈ forms b A (hyper (b s)) := isWeightedHomogeneous_X ..

theorem C_mem (t) : C t ∈ forms b A 0 := isWeightedHomogeneous_C ..

theorem one_mem : 1 ∈ forms b A 0 := C_mem 1

theorem mul_mem (h : f ∈ forms b A a) (k : g ∈ forms b A a') : f * g ∈ forms b A (a + a') := IsWeightedHomogeneous.mul h k

theorem pow_mem (h : f ∈ forms b A a) (n : ℕ) : f ^ n ∈ forms b A (n • a) := IsWeightedHomogeneous.pow h n

theorem prod_mem {J : Type} (s : Finset J) {f : J → _} {a : J → _} (h : ∀ j ∈ s, f j ∈ forms b A (a j)) : ∏ j ∈ s, f j ∈ forms b A (∑ j ∈ s, a j) :=
  IsWeightedHomogeneous.prod _ _ _ h

@[elab_as_elim] theorem induction {p : (ι → ℤ) → MvPolynomial σ A → Prop} (h : f ∈ forms b A a) (zero : ∀ a, p a 0) (const : ∀ t, p 0 (C t))
    (add : ∀ a f g, p a f → p a g → p a (f + g)) (mul : ∀ a s, ∀ f ∈ forms b A a, p a f → p (a + hyper (b s)) (f * X s)) : p a f := by
  classical
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => apply zero
  | add _ _ _ _ h k => exact add _ _ _ h k
  | monomial d t e =>
    subst e
    obtain ⟨d, rfl⟩ := Multiset.toFinsupp.surjective d
    induction d using Multiset.induction with
    | empty => simpa using const t
    | cons s d ih =>
      rw [← Multiset.singleton_add, add_comm, map_add, map_add, Multiset.toFinsupp_singleton, monomial_add_single, Finsupp.weight_single, one_smul, pow_one]
      exact mul _ s _ (isWeightedHomogeneous_monomial _ _ _ rfl) ih

theorem hom_mem {F : Type} [FunLike F (MvPolynomial σ A) (MvPolynomial σ' B)] [RingHomClass F _ _] (h : f ∈ forms b A a) (φ : F) (e : (ι → ℤ) →+ ι' → ℤ)
    (const : ∀ t, φ (C t) ∈ forms b' B 0) (var : ∀ s, φ (X s) ∈ forms b' B (e (hyper (b s)))) : φ f ∈ forms b' B (e a) :=
  induction h (fun _ => map_zero φ ▸ zero_mem _) (e.map_zero ▸ const) (fun _ _ _ => map_add φ .. ▸ add_mem) fun _ s _ _ h => by
    rw [map_add, map_mul]; exact mul_mem h (var s)

theorem aeval_mem [Algebra A B] (h : f ∈ forms b A a) {u : σ → MvPolynomial σ' B} (e : (ι → ℤ) →+ ι' → ℤ) (var : ∀ s, u s ∈ forms b' B (e (hyper (b s)))) :
    aeval u f ∈ forms b' B (e a) := hom_mem h (aeval u) e (fun t => aeval_C u t ▸ C_mem _) fun s => aeval_X (R := A) u s ▸ var s

theorem map_mem (h : f ∈ forms b A a) (φ : A →+* B) : MvPolynomial.map φ f ∈ forms b B a :=
  hom_mem h (MvPolynomial.map φ) (.id _) (fun _ => map_C φ _ ▸ C_mem _) fun s => map_X φ s ▸ X_mem s

theorem homogeneous [Algebra B A] {p : MvPolynomial σ' B} {n} (h : p.IsHomogeneous n) {u : σ' → _} (m : ∀ j, u j ∈ forms b A a) : aeval u p ∈ forms b A (n • a) := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d k => cast (mul_mem (C_mem _) (prod_mem _ fun j _ => pow_mem (m j) _)) (by rw [zero_add, ← sum_smul, h.degree_eq_sum_deg_support k])

theorem isHomogeneous [Fintype ι] (h : f ∈ forms b A a) : f.IsHomogeneous (∑ i, a i).toNat := fun d k => by
  classical
  rw [← h k, Finsupp.weight_apply, Finsupp.weight_apply]
  simp [Finsupp.sum, sum_comm (s := univ), Pi.single_apply, ← Nat.cast_sum]

theorem mul_component (h : f ∈ forms b A a) (c g) :
    f * weightedHomogeneousComponent (hyper <| b ·) c g = weightedHomogeneousComponent (hyper <| b ·) (a + c) (f * g) := by
  classical
  induction g using MvPolynomial.induction_on' with
  | add _ _ p q => simp only [map_add, mul_add, p, q]
  | monomial d t =>
    have k := isWeightedHomogeneous_monomial (hyper <| b ·) d t rfl
    simp [weightedHomogeneousComponent_of_mem k, weightedHomogeneousComponent_of_mem (w := (hyper <| b ·)) (mul_mem h k)]

theorem nonneg (h : f ∈ forms b A a) (n : f ≠ 0) : 0 ≤ a := by
  classical
  obtain ⟨d, k⟩ := exists_coeff_ne_zero n
  rw [← h k, Finsupp.weight_apply]; exact sum_nonneg fun _ _ => nsmul_nonneg (Pi.single_nonneg.2 zero_le_one) _

theorem ne_of_mem_vars (h : f ∈ forms b A a) {i s} (z : a i = 0) (m : s ∈ f.vars) : b s ≠ i := by
  classical
  obtain ⟨d, k, m⟩ := (mem_vars_iff_mem_support _).1 m
  rw [← h (mem_support_iff.1 k), Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, sum_eq_zero_iff_of_nonneg fun _ _ => by simp [Pi.single_apply]; positivity] at z
  rintro rfl; exact Finsupp.mem_support_iff.1 m (by simpa using z s m)

theorem det_mem {J : Type} [Fintype J] [DecidableEq J] {M : Matrix J J _} {a : J → _} (h : ∀ i j, M i j ∈ forms b A (a i)) : M.det ∈ forms b A (∑ i, a i) := by
  rw [← M.det_transpose, Matrix.det_apply]
  exact sum_mem fun _ _ => zsmul_mem (prod_mem _ fun _ _ => h ..) _

theorem scale [Fintype ι] [Field K] [Algebra A K] (h : f ∈ forms b A a) {t : ι → K} (n : ∀ i, t i ≠ 0) (v : σ → K) :
    aeval (fun s => t (b s) * v s) f = (∏ i, t i ^ a i) * aeval v f := by
  classical
  refine induction h (by simp) (by simp) (by simp +contextual [mul_add]) fun a s f _ e => ?_
  simp [e, zpow_add₀, n, prod_mul_distrib, hyper_eq, Pi.single_apply, -mul_ite]; ring

end forms

theorem mem_of_vanishes {k : Type} [Finite σ] [Fintype ι] [Field k] [Field K] [Algebra k K] [IsAlgClosed K] {S : Set (MvPolynomial σ k)}
    {q : Ideal (MvPolynomial σ k)} [p : q.IsPrime] (l : S ⊆ q) (n : ∀ i, ∃ s, b s = i ∧ X s ∉ q) {f} (h : ∀ v ∈ zeros b K S, aeval v f = 0) : f ∈ q := by
  choose s e n using n
  refine (p.mem_or_mem (y := ∏ i, X (s i)) ?_).resolve_right (by simpa [Ideal.IsPrime.prod_mem_iff])
  rw [← p.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := K)]
  refine fun v m => by_contra fun z => ?_
  simp only [map_mul, map_prod, mul_eq_zero, prod_eq_zero_iff, not_or] at z
  exact z.1 (h v ⟨fun i => ⟨_, e i, fun k => z.2 ⟨i, by simpa⟩⟩, fun f k => m f (l k)⟩)

theorem aeval_of_vanishes {k L : Type} [Finite σ] [Fintype ι] [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [Field L] [Algebra k L]
    {S : Set (MvPolynomial σ k)} {u} (m : u ∈ zeros b L S) {f : MvPolynomial σ k} (h : ∀ v ∈ zeros b K S, aeval v f = 0) : aeval u f = 0 :=
  mem_of_vanishes (p := RingHom.ker_isPrime (aeval u)) m.2 (by simpa using m.1) h

theorem scale_mem_zeros [Fintype ι] [Field K] [Algebra A K] {S} (h : ∀ f ∈ S, ∃ a, f ∈ forms b A a) {v} (m : v ∈ zeros b K S) {t : ι → K} (n : ∀ i, t i ≠ 0) :
    (fun s => t (b s) * v s) ∈ zeros b K S :=
  ⟨by simpa [n] using m.1, fun f k => by rw [forms.scale (h f k).choose_spec n, m.2 f k, mul_zero]⟩

theorem aeval_int_of_vanishes [Finite σ] [Fintype ι] [Field K] [CharZero K] {S : Set (MvPolynomial σ ℤ)} {u} (m : u ∈ zeros b K S) {f : MvPolynomial σ ℤ}
    (h : ∀ v ∈ zeros b GaussianVarieties.Qbar S, aeval v f = 0) : aeval u f = 0 := by
  have := aeval_of_vanishes (b := b) (K := GaussianVarieties.Qbar) (S := map (algebraMap ℤ ℚ) '' S) (u := u) (f := map (algebraMap ℤ ℚ) f)
  simp only [zeros, Set.forall_mem_image, aeval_map_algebraMap] at this
  exact this m h

theorem aeval_component [Fintype ι] [Field K] [Infinite K] [Algebra A K] {v : σ → K} (h : ∀ t : ι → Kˣ, aeval (fun s => t (b s) * v s) f = 0) (a) :
    aeval v (weightedHomogeneousComponent (hyper <| b ·) a f) = 0 := by
  classical
  let χ (a : ι → ℤ) : (ι → Kˣ) →* K := (Units.coeHom K).comp (∏ i, Pi.evalMonoidHom _ i ^ a i)
  have inj : χ.Injective := fun a c e => funext fun i => by_contra fun n => by
    have (t : Kˣ) : t ^ (a i - c i).natAbs = 1 := by
      have := congr($e (Pi.mulSingle i t))
      simp only [χ, MonoidHom.comp_apply, Units.coeHom_apply, Units.val_inj] at this
      simpa [Pi.mulSingle_apply, zpow_sub, mul_inv_eq_one] using this
    obtain ⟨t, k⟩ := Infinite.exists_notMem_finset (insert 0 (Polynomial.nthRootsFinset (a i - c i).natAbs (1 : K)))
    rw [mem_insert, not_or, Polynomial.mem_nthRootsFinset (by omega)] at k
    exact k.2 congr($(this (.mk0 t k.1)))
  obtain z | z := eq_or_ne (weightedHomogeneousComponent (hyper <| b ·) a f) 0; · simp [z]
  have fin := weightedHomogeneousComponent_finsupp (w := (hyper <| b ·)) f
  refine linearIndependent_iff'.1 ((linearIndependent_monoidHom _ K).comp χ inj) fin.toFinset (aeval v <| weightedHomogeneousComponent (hyper <| b ·) · f)
    (funext fun t => .trans ?_ (h t)) a (fin.mem_toFinset.2 z)
  conv_rhs => rw [← sum_weightedHomogeneousComponent (hyper <| b ·) f, finsum_eq_sum _ fin, map_sum]
  refine (Finset.sum_apply ..).trans (sum_congr rfl fun a _ => .trans ?_ (forms.scale (weightedHomogeneousComponent_mem ..) (t · |>.ne_zero) v).symm)
  simp [χ, mul_comm, hyper]

variable {l m n : Type} [Fintype l] [Fintype m] [Fintype n] [Field K] [Algebra A K] {r : ℕ}

def valueAt (v : σ → K) (M : Matrix n m (MvPolynomial σ A)) := (M.map (aeval v)).mulVecLin

section
variable (v : σ → K) (M M' : Matrix n m (MvPolynomial σ A))

theorem valueAt_apply (x i) : valueAt v M x i = ∑ j, aeval v (M i j) * x j := rfl

@[simp] theorem valueAt_mul (N : Matrix m l _) : valueAt v (M * N) = valueAt v M ∘ₗ valueAt (A := A) v N := by simp [valueAt, Matrix.map_mul]

@[simp] theorem valueAt_sub : valueAt v (M - M') = valueAt v M - valueAt v M' := LinearMap.ext fun _ => by ext; simp [valueAt_apply, sub_mul]

@[simp] theorem valueAt_add : valueAt v (M + M') = valueAt v M + valueAt v M' := LinearMap.ext fun _ => by ext; simp [valueAt_apply, add_mul, sum_add_distrib]

@[simp] theorem valueAt_smul (f : MvPolynomial σ A) : valueAt v (f • M) = aeval v f • valueAt v M :=
  LinearMap.ext fun _ => by ext; simp [valueAt_apply, mul_sum, mul_assoc]

@[simp] theorem valueAt_one [DecidableEq n] : valueAt v (1 : Matrix n n (MvPolynomial σ A)) = .id := by simp [valueAt]

theorem valueAt_mulVec (s : m → MvPolynomial σ A) : valueAt v M (aeval v <| s ·) = (aeval v <| M.mulVec s ·) := by
  ext; simp [valueAt_apply, Matrix.mulVec, dotProduct]

variable {M} in
theorem valueAt_scale [Fintype ι] (h : ∀ i j, M i j ∈ forms b A a) {t : ι → K} (z : ∀ i, t i ≠ 0) :
    valueAt (fun s => t (b s) * v s) M = (∏ i, t i ^ a i) • valueAt v M :=
  LinearMap.ext fun _ => by ext; simp [valueAt_apply, mul_sum, mul_assoc, forms.scale (h _ _) z]
end

theorem exists_rows (M : Matrix n m K) (h : M.rank = r) : ∃ p : Fin r → n, LinearIndependent K (M.submatrix p id).row := by
  obtain ⟨J, p, i, e, l⟩ := exists_linearIndependent' K M.row
  have := Fintype.ofInjective p i
  rw [M.rank_eq_finrank_span_row, ← e, finrank_span_eq_card l] at h
  exact ⟨p ∘ (Fintype.equivFinOfCardEq h).symm, l.comp _ (Equiv.injective _)⟩

theorem exists_minor (M : Matrix n m K) (h : M.rank = r) : ∃ (p : Fin r → n) (q : _), (M.submatrix p q).det ≠ 0 := by
  obtain ⟨p, l⟩ := exists_rows M h
  obtain ⟨q, l⟩ := exists_rows (r := r) (M.submatrix p id).transpose (by rw [Matrix.rank_transpose, l.rank_matrix, Fintype.card_fin])
  exact ⟨p, q, Matrix.det_transpose (M.submatrix p q) ▸ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 l)).ne_zero⟩

theorem exists_inverse {M : Matrix n m (MvPolynomial σ A)} (h : ∀ i j, M i j ∈ forms b A a) (v : σ → K) :
    ∃ c, ∃ δ ∈ forms b A (a + c), ∃ H : Matrix m n _, (∀ i j, H i j ∈ forms b A c) ∧ aeval v δ ≠ 0 ∧ ∀ u : σ → K,
      Module.finrank K (valueAt u M).range ≤ Module.finrank K (valueAt v M).range →
        ∀ x, valueAt u M (valueAt u H (valueAt u M x)) = aeval u δ • valueAt u M x := by
  classical
  generalize e : Module.finrank K (valueAt v M).range = r
  obtain ⟨p, q, z⟩ := exists_minor (M.map (aeval v)) e
  let P := (1 : Matrix n n (MvPolynomial σ A)).submatrix p id; let Q := (1 : Matrix m m (MvPolynomial σ A)).submatrix id q
  have sub : P * M * Q = M.submatrix p q := by ext : 1; simp [P, Q, Matrix.mul_apply, Matrix.one_apply]
  have d : (M.submatrix p q).det ∈ forms b A (∑ _ : Fin r, a) := forms.det_mem fun _ _ => h ..
  have adj (i j) : (M.submatrix p q).adjugate i j ∈ forms b A (∑ _ : Fin r, a - a) := by
    rw [Matrix.adjugate_apply]
    refine forms.cast (forms.det_mem (a := fun l => a - if l = j then a else 0) fun l k => ?_) (by rw [sum_sub_distrib]; simp)
    rw [Matrix.updateRow_apply, Pi.single_apply]
    split_ifs; exacts [forms.cast forms.one_mem (by simp), zero_mem _, forms.cast (h ..) (by simp)]
  refine ⟨_, _, forms.cast (forms.mul_mem d d) (by abel : _ = a + (∑ _ : Fin r, a + (∑ _ : Fin r, a - a))), (M.submatrix p q).det • (Q * (M.submatrix p q).adjugate * P),
    fun i j => forms.mul_mem d ?_, by simpa [AlgHom.map_det, Matrix.submatrix_map] using z, fun u l x => ?_⟩
  · simp only [Matrix.mul_apply, P, Q, Matrix.submatrix_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
    exact sum_mem fun _ _ => ite_mem.2 ⟨fun _ => sum_mem fun _ _ => ite_mem.2 ⟨fun _ => adj .., fun _ => zero_mem _⟩, fun _ => zero_mem _⟩
  obtain z | z := eq_or_ne (aeval u (M.submatrix p q).det) 0; · simp [z]
  have k (y) := congr(valueAt u $((congrArg (· * (M.submatrix p q).adjugate) sub).trans (M.submatrix p q).mul_adjugate) y)
  simp only [valueAt_mul, LinearMap.comp_apply, valueAt_smul, valueAt_one, LinearMap.smul_apply, LinearMap.id_apply] at k
  have s : Function.Surjective ((valueAt u P).domRestrict (valueAt u M).range) := fun y => ⟨⟨_, _, rfl⟩, (k _).trans (smul_inv_smul₀ z y)⟩
  have i := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm (by simpa) (LinearMap.finrank_le_finrank_of_surjective s))).2 s
  rw [← map_smul]
  exact Subtype.ext_iff.1 (@i ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (by simp [k, mul_smul]))

end Arakelov.Statement
