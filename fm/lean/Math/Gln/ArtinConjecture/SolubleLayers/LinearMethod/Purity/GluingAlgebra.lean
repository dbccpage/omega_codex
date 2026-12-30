import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Defs
import Gln.ArtinConjecture.SolubleLayers.GaussianForms.GaussianCriterion
import Gln.ArtinConjecture.SolubleLayers.GaussianForms.GaussianClosure
import Gln.ArtinConjecture.SolubleLayers.GaussianForms.Hessian
namespace ArtinSoluble.L.Purity₂.Glue
open Matrix Lin Polynomial
variable {k X V m ι : Type} [Field k] [AddCommGroup V] [Module k V] [Fintype m] [DecidableEq m] {s : m → ι}
  {f : (X → V) → k} {x : X → V} {d u : m → m → X → V}

def lc (d : m → m → X → V) (w : Matrix m m k) : X → V := ∑ i, ∑ j, w i j • d i j

@[simp] theorem lc_zero : lc d (0 : Matrix m m k) = 0 := by simp [lc]
@[simp] theorem lc_add (w v : Matrix m m k) : lc d (w + v) = lc d w + lc d v := by simp [lc, add_smul, Finset.sum_add_distrib]
@[simp] theorem lc_single (i j) (t : k) : lc d (single i j t) = t • d i j := by simp [lc, single, ite_and]

theorem lc_mem {U : Submodule k (X → V)} (h : ∀ i j, s i = s j → d i j ∈ U) {w : Matrix m m k} (b : Blk s s w) : lc d w ∈ U :=
  sum_mem fun i _ => sum_mem fun j _ => by by_cases e : s i = s j; exacts [U.smul_mem _ (h i j e), by simp [b i j e]]

theorem blk_single {i j} (h : s i = s j) (t : k) : Blk s s (single i j t) := fun _ _ n => if_neg (by rintro ⟨rfl, rfl⟩; exact n h)

variable (s f x d u) in
structure Chart : Prop where
  form : ∀ v : Matrix m m k, ∃ F, IsForm F ∧ ∀ w : Matrix m m k, Blk s s w → f (x + lc u v + lc d w) = F w
  pure : ∀ w : Matrix m m k, Blk s s w → f (x + lc d w) ≠ 0 → ∃ G : Matrix m m k, ∀ v : Matrix m m k,
    f (x + lc d w + lc u v) = f (x + lc d w) * (1 + v * G).det

def test {R : Type} [CommRing R] (D : m → m → Matrix m m R) (i j : m) : Matrix m m R := D i i * (∑ a, D a a).adjugate * D i j

variable [IsAlgClosed k]

theorem Chart.main (h : Chart s f x d u) (ne : f x ≠ 0) (D : m → m → Matrix m m k)
    (hD : ∀ i j, s i = s j → ∀ a b, D i j a b = mix f x (d i j) (u b a)) : (∀ i, ∃ p q, D i i = vecMulVec p q) ∧
    ((∑ a, D a a).det ≠ 0 → (∀ i j, s i = s j → test D i j = 0 → D i j j i * D j i i j = D i i i i * D j j j j) ∧
      ((∀ i j, i ≠ j → s i = s j → test D i j ≠ 0) → IsGaussian s s fun w => f (x + lc d w))) := by
  choose F hF eF using h.form
  choose! G hG using h.pure
  have b0 : Blk s s (0 : Matrix m m k) := fun _ _ _ => rfl
  have e0 : ∀ w, Blk s s w → F 0 w = f (x + lc d w) := fun w b => by simp [← eF _ _ b]
  have p : Pencil s (fun w v => (f x)⁻¹ * F v w) G := ⟨fun v => (hF v).smul _, by simp [e0 _ b0, ne], fun w b n v => by
    rw [e0 _ b] at n ⊢
    rw [← eF _ _ b, add_right_comm, hG w b (right_ne_zero_of_mul n), det_one_add_mul_comm, mul_assoc]⟩
  obtain ⟨L, hL⟩ := p.exists_der
  have eL : ∀ i j, s i = s j → D i j = f x ^ 2 • L (single i j 1) := fun i j e => by
    have bl := blk_single (k := k) e
    have af : ∀ v t, F v (single i j t) = F v 0 + t * (F v (single i j 1) - F v 0) := fun v t => by
      simpa [← single_eq_single_vecMulVec_single] using (hF v).affine 0 (Pi.single i 1) (Pi.single j 1) t
    obtain ⟨H, H0, hH⟩ := hL _ (bl 1)
    obtain ⟨P, hP⟩ := (hF 0).line 0 (single i j 1)
    simp only [zero_add, smul_single, smul_eq_mul, mul_one] at hP hH
    ext a b
    suffices C (D i j a b) = C (f x ^ 2) * H a b by simpa [← H0] using congrArg (eval 0) this
    refine poly_eq (f := .X * P) (mul_ne_zero X_ne_zero fun z => ne (by simpa [z, e0 _ b0] using (hP 0).symm)) fun t n => ?_
    rw [eval_mul, eval_X, hP, mul_ne_zero_iff] at n
    have ds : ∀ G : Matrix m m k, (1 + single b a 1 * G).det = 1 + G a b := fun G => by
      rw [single_eq_single_vecMulVec_single, vecMulVec_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]; simp
    have h1 := congrFun₂ (hH t (mul_ne_zero (inv_ne_zero ne) n.2)) a b
    have h2 := hG _ (bl t) (e0 _ (bl t) ▸ n.2) (single b a 1)
    have h3 := hG _ b0 (by simpa) (single b a 1)
    have h4 := af 0 t
    have h5 := af (single b a 1) t
    simp only [ds, ← eF _ _ (bl _), ← eF _ _ b0, lc_zero, lc_single, add_zero, one_smul, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply,
      smul_eq_mul, mul_assoc, inv_mul_eq_iff_eq_mul₀ ne, add_right_comm x (u b a)] at h1 h2 h3 h4 h5
    rw [eval_mul, eval_C, eval_C, hD i j e, mix]
    apply mul_left_cancel₀ n.1
    linear_combination f x * (h1 + h2 - h5) - f (x + t • d i j) * h3 + f (x + u b a) * h4
  refine ⟨fun i => ?_, fun dt => ?_⟩
  · obtain ⟨a, b, e⟩ := p.rank_one hL (single_eq_single_vecMulVec_single (α := k) i i ▸ blk_single rfl 1)
    exact ⟨f x ^ 2 • a, b, by rw [eL i i rfl, single_eq_single_vecMulVec_single, e, smul_vecMulVec]⟩
  have e1 : ∑ a, D a a = f x ^ 2 • L 1 := by simp only [fun i => eL i i rfl, ← Finset.smul_sum, ← map_sum, sum_single_one]
  obtain ⟨T, g, P, Q, H⟩ := lemma7 p hL (rank_of_isUnit _ (by rw [e1, det_smul] at dt; exact (isUnit_iff_isUnit_det _).2 (right_ne_zero_of_mul dt).isUnit))
  have fl : ∀ i j, s i = s j → flipAt s T (single i j (1 : k)) = if T (s i) then single j i 1 else single i j 1 := fun i j e => by
    clear * - e; ext a b; split_ifs <;> simp only [flipAt, single, of_apply] <;> grind
  obtain ⟨A, B, eD⟩ : ∃ A B : Matrix m m k, ∀ i j, s i = s j → D i j = A * (if T (s i) then single j i 1 else single i j 1) * B := by
    have o : P * L 1 * Q = 1 := (H 1 .one).1.trans (Matrix.ext fun i j => ite_eq_right_iff.2 fun _ => isSymm_one.apply i j)
    refine ⟨f x ^ 2 • (L 1 * Q), P * L 1, fun i j e => ?_⟩
    rw [eL i j e, ← fl i j e, ← (H _ (blk_single e 1)).1, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc (P * _), mul_eq_one_comm.1 o,
      mul_one, ← mul_assoc, mul_eq_one_comm.1 ((mul_assoc ..).symm.trans o), one_mul]
  have dg : ∀ i, D i i = A * single i i 1 * B := fun i => by rw [eD i i rfl, ite_self]
  replace e1 : ∑ a, D a a = A * B := by simp only [dg, ← Finset.sum_mul, ← Finset.mul_sum, sum_single_one, mul_one]
  rw [e1, det_mul, mul_ne_zero_iff] at dt
  have ts : ∀ i j, s i = s j → (test D i j = 0 ↔ single i i (1 : k) * (if T (s i) then single j i 1 else single i j 1) = 0) := fun i j e => by
    have : ∀ E E' : Matrix m m k, A * E * B * (B.adjugate * A.adjugate) * (A * E' * B) = A * (E * (B * B.adjugate) * (A.adjugate * A) * E') * B := by
      simp only [mul_assoc, implies_true]
    rw [test, e1, dg, eD i j e, adjugate_mul_distrib, this, (B.isUnit_iff_isUnit_det.2 dt.2.isUnit).mul_left_eq_zero,
      (A.isUnit_iff_isUnit_det.2 dt.1.isUnit).mul_right_eq_zero]
    simp only [mul_adjugate, adjugate_mul, mul_smul_one, smul_mul_assoc, smul_eq_zero, dt, false_or]
  refine ⟨fun i j e z => ?_, fun n => ⟨f x, 1, g.toBlocks₁₁, fun w b => ?_⟩⟩
  · have t : T (s i) := by_contra fun t => by simpa [t] using congrFun₂ ((ts i j e).1 z) i j
    rw [dg, dg, eD i j e, eD j i e.symm, ← e]
    simp [t, mul_apply, single, ite_and]; ring
  have e : flipAt s T w = w := Matrix.ext fun i j => ite_eq_right_iff.2 fun t => by
    obtain rfl | ij := eq_or_ne i j; · rfl
    have : s i ≠ s j := fun e => n i j ij e (by simp [ts i j e, t, ij])
    rw [b _ _ this, b _ _ this.symm]
  have := (H w b).2 0
  rw [e, e0 _ b, inv_mul_eq_iff_eq_mul₀ ne, det_one_add_mul_comm, ← fromBlocks_toBlocks g, ← fromBlocks_one, fromBlocks_multiply, fromBlocks_add] at this
  simpa using this

theorem gen {g : k → k} {P : k[X]} (e : ∀ t, g t = P.eval t) {t} (n : g t ≠ 0) : ∀ᶠ t in .cofinite, g t ≠ 0 := by
  simpa [e] using P.finite_setOf_isRoot fun z => n (by simp [e, z])

variable [Fintype ι]

theorem closed {F : k → Matrix m m k → k} (p : ∀ w, Blk s s w → ∃ P : k[X], ∀ t, F t w = P.eval t)
    (h : ∀ᶠ t in .cofinite, IsGaussian s s (F t)) (t) : IsGaussian s s (F t) := lemma6 fun Q z => by
  choose P hP using Subtype.forall'.1 p
  have e : ∀ t, Q.eval (fun w => F t w.1) = (Q.aeval P).eval t := fun t => by
    rw [← coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]; simp [hP]
  by_contra n
  obtain ⟨t, a, b⟩ := (h.and (gen e n)).exists
  exact b (z _ a)

theorem line {x : k → X → V} {d : k → m → m → X → V} (h : ∀ t, Chart s f (x t) (d t) u)
    (p : ∀ v w : Matrix m m k, Blk s s w → ∃ P : k[X], ∀ t, f (x t + lc (d t) w + lc u v) = P.eval t)
    (ne : f (x 0) ≠ 0) (c : ∀ i, mix f (x 0) (d 0 i i) (u i i) ≠ 0) (z : ∀ i a b, a ≠ b → mix f (x 0) (d 0 i i) (u a b) = 0)
    (odd : ∀ i j, i ≠ j → s i = s j → mix f (x 0) (d 0 i j) (u i j) = 0) : ∀ t, IsGaussian s s fun w => f (x t + lc (d t) w) := by
  refine closed (by simpa using p 0) ?_
  choose! P hP using p
  have P0 := fun v => hP v 0 fun _ _ _ => rfl
  let E (i j : m) : Matrix m m k[X] := of fun a b => P 0 0 * P (single b a 1) (single i j 1) - P 0 (single i j 1) * P (single b a 1) 0
  obtain ⟨D, eD⟩ : ∃ D : k → m → m → Matrix m m k, ∀ t i j, (evalRingHom t).mapMatrix (E i j) = D t i j := ⟨_, fun _ _ _ => rfl⟩
  have hD : ∀ t i j, s i = s j → ∀ a b, D t i j a b = mix f (x t) (d t i j) (u b a) := fun t i j e a b => by
    simp [← eD, E, ← P0, ← hP _ _ (blk_single e 1), mix]
  obtain ⟨r, H⟩ := (h 0).main ne _ (hD 0)
  simp only [← fun i => hD 0 i i rfl] at c z
  have dt : (∑ a, D 0 a a).det ≠ 0 := by
    suffices ∑ a, D 0 a a = diagonal fun i => D 0 i i i i by rw [this, det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => c i
    ext a b
    rw [Matrix.sum_apply]
    obtain n | rfl := ne_or_eq a b; · simp [n, z _ _ _ n.symm]
    rw [diagonal_apply_eq]
    refine Fintype.sum_eq_single a fun i n => mul_left_cancel₀ (c i) ?_
    obtain ⟨p, q, e⟩ := r i
    have := z i i a n
    simp only [e, vecMulVec_apply] at this ⊢
    linear_combination p i * q a * this
  have ts : ∀ᶠ t in .cofinite, ∀ i j, i ≠ j → s i = s j → test (D t) i j ≠ 0 := by
    simp only [Filter.eventually_all]
    intro i j n e
    obtain ⟨a, b, n⟩ : ∃ a b, test (D 0) i j a b ≠ 0 := by
      by_contra! z
      exact mul_ne_zero (c i) (c j) (by rw [← (H dt).1 i j e (Matrix.ext z), hD 0 i j e, odd i j n e, zero_mul])
    have : ∀ t, test (D t) i j = (evalRingHom t).mapMatrix (test E i j) := fun t => by
      simp only [test, _root_.map_mul, RingHom.map_adjugate, map_sum, eD]
    exact (gen (g := fun t => test (D t) i j a b) (P := test E i j a b) (fun t => congrFun₂ (this t) a b) n).mono fun t n z => n (congrFun₂ z a b)
  filter_upwards [ts, gen (g := fun t => f (x t)) (P := P 0 0) (by simp [← P0]) ne,
    gen (g := fun t => (∑ a, D t a a).det) (P := (∑ a, E a a).det) (fun t => by simp only [← eD, ← map_sum, ← RingHom.map_det]; rfl) dt] with t a b c
  exact (((h t).main b _ (hD t)).2 c).2 a

end ArtinSoluble.L.Purity₂.Glue
