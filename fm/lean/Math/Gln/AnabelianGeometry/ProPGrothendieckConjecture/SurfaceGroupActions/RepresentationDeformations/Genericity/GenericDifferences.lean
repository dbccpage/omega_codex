import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Filter Matrix Topology Polynomial
section
variable {K E : Type} [NontriviallyNormedField K] [AddCommGroup E] [Module K E] [TopologicalSpace E]
theorem c1_line [ContinuousAdd E] [ContinuousSMul K E] (D : Set E) (h : ∀ x, ∃ (v : E) (q : K[X]), q ≠ 0 ∧ ∀ s, q.eval s ≠ 0 → x + s • v ∈ D) : Dense D := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  obtain ⟨v, q, q0, hq⟩ := h x
  have c : Continuous fun s : K => x + s • v := by fun_prop
  have f : Set.Finite {s | q.IsRoot s} := by
    by_contra f
    exact q0 (q.eq_zero_of_infinite_isRoot f)
  obtain ⟨s, s1, s2⟩ := (dense_univ.sdiff_finite f).inter_open_nonempty _ (hU.preimage c) ⟨0, by simpa using hx⟩
  exact ⟨_, s1, hq s s2.2⟩
def continuousPolynomialOnLines (f : E → K) : Prop := Continuous f ∧ ∀ x v, ∃ q : K[X], ∀ s, q.eval s = f (x + s • v)
theorem continuousPolynomialOnLines.res [ContinuousAdd E] [ContinuousSMul K E] {f : E → K} (h : continuousPolynomialOnLines f) (y : E) (hy : f y ≠ 0) : ∀ᶠ x in residual E, f x ≠ 0 :=
  residual_of_dense_open (isOpen_ne_fun h.1 continuous_const) <| c1_line (K := K) _ fun x => by
    obtain ⟨q, hq⟩ := h.2 x (y - x)
    refine ⟨y - x, q, ?_, fun s hs => by simpa [hq] using hs⟩
    rintro rfl
    have := hq 1
    simp at this
    exact hy this.symm
theorem continuousPolynomialOnLines.const (c : K) : continuousPolynomialOnLines fun _ : E => c := ⟨continuous_const, fun _ _ => ⟨C c, by simp⟩⟩
theorem continuousPolynomialOnLines.add {f g : E → K} (h : continuousPolynomialOnLines f) (k : continuousPolynomialOnLines g) : continuousPolynomialOnLines fun x => f x + g x :=
  ⟨h.1.add k.1, fun x v => let ⟨q, a⟩ := h.2 x v; let ⟨r, b⟩ := k.2 x v; ⟨q + r, by simp [a, b]⟩⟩
theorem continuousPolynomialOnLines.sub {f g : E → K} (h : continuousPolynomialOnLines f) (k : continuousPolynomialOnLines g) : continuousPolynomialOnLines fun x => f x - g x :=
  ⟨h.1.sub k.1, fun x v => let ⟨q, a⟩ := h.2 x v; let ⟨r, b⟩ := k.2 x v; ⟨q - r, by simp [a, b]⟩⟩
theorem continuousPolynomialOnLines.mul {f g : E → K} (h : continuousPolynomialOnLines f) (k : continuousPolynomialOnLines g) : continuousPolynomialOnLines fun x => f x * g x :=
  ⟨h.1.mul k.1, fun x v => let ⟨q, a⟩ := h.2 x v; let ⟨r, b⟩ := k.2 x v; ⟨q * r, by simp [a, b]⟩⟩
theorem continuousPolynomialOnLines.pow {f : E → K} (h : continuousPolynomialOnLines f) (m : ℕ) : continuousPolynomialOnLines fun x => f x ^ m :=
  ⟨h.1.pow m, fun x v => let ⟨q, a⟩ := h.2 x v; ⟨q ^ m, by simp [a]⟩⟩
theorem continuousPolynomialOnLines.sum {ι : Type} [Fintype ι] {f : ι → E → K} (h : ∀ i, continuousPolynomialOnLines (f i)) : continuousPolynomialOnLines fun x => ∑ i, f i x :=
  ⟨continuous_finsetSum _ fun i _ => (h i).1, fun x v => by
    choose q a using fun i => (h i).2 x v
    exact ⟨∑ i, q i, by simp [eval_finsetSum, a]⟩⟩
theorem continuousPolynomialOnLines.det {ι : Type} [Fintype ι] [DecidableEq ι] {f : E → Matrix ι ι K} (h : ∀ i j, continuousPolynomialOnLines fun x => f x i j) : continuousPolynomialOnLines fun x => (f x).det :=
  ⟨Continuous.matrix_det (continuous_matrix fun i j => (h i j).1), fun x v => by
    choose q a using fun i j => (h i j).2 x v
    refine ⟨(of q).det, fun s => ?_⟩
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [a]⟩
theorem continuousPolynomialOnLines.id : continuousPolynomialOnLines fun s : K => s := ⟨continuous_id, fun x v => ⟨C x + X * C v, fun s => by simp [mul_comm s]⟩⟩
theorem continuousPolynomialOnLines.co {ι : Type} (i : ι) : continuousPolynomialOnLines fun x : ι → K => x i := ⟨continuous_apply i, fun x v => ⟨C (x i) + X * C (v i), fun s => by simp [mul_comm s]⟩⟩
theorem continuousPolynomialOnLines.en {ι : Type} (i j : ι) : continuousPolynomialOnLines fun x : Matrix ι ι K => x i j := ⟨continuous_id.matrix_elem i j, fun x v => ⟨C (x i j) + X * C (v i j), fun s => by simp [mul_comm s]⟩⟩
theorem c1_inj [ContinuousAdd E] [ContinuousSMul K E] {ι : Type} [Fintype ι] [DecidableEq ι] (L : E → (ι → K) →ₗ[K] (ι → K))
    (h : ∀ t i, continuousPolynomialOnLines fun x => L x t i) (y : E) (hy : Function.Injective (L y)) : ∀ᶠ x in residual E, Function.Injective (L x) := by
  have e x : Function.Injective (L x) ↔ (LinearMap.toMatrix' (L x)).det ≠ 0 := by
    rw [LinearMap.det_toMatrix', ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
  simp only [e] at hy ⊢
  exact (continuousPolynomialOnLines.det fun i j => by simpa only [LinearMap.toMatrix'_apply] using h _ i).res y hy
end
section
variable {K n : Type} [NontriviallyNormedField K] [CharZero K] [Fintype n] [DecidableEq n]
omit [CharZero K] in
theorem exists_diagonalization_of_separable_charpoly [IsAlgClosed K] (M : Matrix n n K) (h : M.charpoly.Separable) : ∃ (P : GL n K) (a : n → K), M * P = P * diagonal a := by
  have c := card_rootSet_eq_natDegree (K := K) h (IsAlgClosed.splits _)
  rw [M.charpoly_natDegree_eq_dim] at c
  let e := (Fintype.equivOfCardEq c).symm
  have : ∀ i, ∃ v, Module.End.HasEigenvector (toLin' M) (e i).1 v := fun i => by
    apply Module.End.HasEigenvalue.exists_hasEigenvector
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin']
    simpa using (mem_rootSet.1 (e i).2).2
  choose v hv using this
  have l := Module.End.eigenvectors_linearIndependent' _ (fun i => (e i).1) (Subtype.val_injective.comp e.injective) v hv
  obtain ⟨P, hP⟩ := (linearIndependent_cols_iff_isUnit (A := (of v)ᵀ)).1 l
  refine ⟨P, fun i => (e i).1, ?_⟩
  rw [hP]
  ext i j
  have := congrFun (hv j).apply_eq_smul i
  rw [mul_diagonal]
  simpa [mul_apply, mulVec, dotProduct, mul_comm] using this
theorem c1_sep [Nonempty n] (M : Matrix n n K) : M.charpoly.Separable ↔ resultant M.charpoly M.charpoly.derivative (Fintype.card n) (Fintype.card n - 1) ≠ 0 := by
  have := resultant_eq_zero_iff (f := M.charpoly) (g := M.charpoly.derivative)
  rw [natDegree_derivative, M.charpoly_natDegree_eq_dim] at this
  simp [this, M.charpoly_monic.ne_zero, separable_def]
theorem dense_diagonalizable_matrices [Nonempty n] [IsAlgClosed K] : Dense {M : Matrix n n K | ∃ (P : GL n K) (a : n → K), M * P = P * diagonal a} :=
  c1_line (K := K) _ fun x => by
    let y : Matrix n n K := diagonal fun i => ((Fintype.equivFin n i : ℕ) : K)
    let N : Matrix n n K[X] := x.map C + (X : K[X]) • (y - x).map C
    have e s : (resultant N.charpoly N.charpoly.derivative (Fintype.card n) (Fintype.card n - 1)).eval s ≠ 0 ↔ (x + s • (y - x)).charpoly.Separable := by
      have : N.map (evalRingHom s) = x + s • (y - x) := by
        ext i j
        simp [N]
      rw [c1_sep, ← coe_evalRingHom, ← resultant_map_map, ← derivative_map, ← charpoly_map, this]
    refine ⟨y - x, _, fun h => ?_, fun s hs => exists_diagonalization_of_separable_charpoly _ ((e s).1 hs)⟩
    refine (e 1).2 ?_ (by rw [h]; simp)
    rw [one_smul, add_sub_cancel, charpoly_diagonal, separable_prod_X_sub_C_iff]
    intro i j h
    exact (Fintype.equivFin n).injective (Fin.ext (Nat.cast_injective h))
theorem eventually_residual_pow_differences_distinct [Nonempty n] {m : ℕ} (hm : 1 ≤ m) : ∀ᶠ a in residual (n → K), ∑ i, a i ≠ 0 ∧ ∀ i j, i ≠ j → ∀ k l, (a i - a j) ^ m = (a k - a l) ^ m → s(i, j) = s(k, l) := by
  refine ((continuousPolynomialOnLines.sum continuousPolynomialOnLines.co).res 1 (by simp)).and ?_
  simp only [eventually_all]
  intro i j ij k l
  by_cases h : s(i, j) = s(k, l)
  · simp [h]
  have p := (((continuousPolynomialOnLines.co (K := K) i).sub (.co j)).pow m).sub (((continuousPolynomialOnLines.co k).sub (.co l)).pow m)
  have m0 : m ≠ 0 := by omega
  suffices ∃ a : n → K, (a i - a j) ^ m - (a k - a l) ^ m ≠ 0 from
    let ⟨a, ha⟩ := this; (p.res a ha).mono fun x hx e => (hx (sub_eq_zero.2 e)).elim
  have : (k ≠ i ∧ l ≠ i) ∨ (k ≠ j ∧ l ≠ j) := by
    rw [Sym2.eq_iff] at h
    grind
  rcases this with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨Pi.single i 1, by simp [a, b, ij.symm, m0]⟩
  · exact ⟨Pi.single j 1, by simp [a, b, ij, m0]⟩
end
end ProPGrothendieck.SurfaceGroupOuterActions.A
