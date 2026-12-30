import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.RootsOfUnityBoundedDegree
noncomputable section
open Classical Matrix MvPolynomial
namespace PadicSections.G.FunctionFieldLanglands.VariableIndexSet
variable {E : Type} [Field E] [CharZero E] {N : ℕ} {d : Fin N → ℕ}
abbrev MatrixVariableIndex (d : Fin N → ℕ) := (i : Fin N) × Fin (d i) × Fin (d i)

omit [CharZero E] in
theorem chain {σ : Type} [Fintype σ] (φ : σ → Polynomial E) (F : MvPolynomial σ E) :
    Polynomial.derivative (aeval φ F) = ∑ v, Polynomial.derivative (φ v) * aeval φ (pderiv v F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p v hp =>
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, hp, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    rw [add_comm]
    congr 1
    · rw [Finset.sum_eq_single v] <;> simp +contextual [mul_comm, eq_comm]
    · exact Finset.sum_congr rfl fun _ _ => by ring

theorem step (I : Ideal (MvPolynomial (MatrixVariableIndex d) E)) (i : Fin N) (a b : Fin (d i)) (hab : a ≠ b)
    (hD : ∀ F ∈ I, ∑ c, X ⟨i, c, a⟩ * pderiv ⟨i, c, b⟩ F ∈ I) (s : (i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E)
    (hs : ∀ F ∈ I, eval (fun x : MatrixVariableIndex d => s x.1 x.2.1 x.2.2) F = 0) (t : E) :
    ∀ F ∈ I, eval (fun x : MatrixVariableIndex d => (s * Pi.mulSingle i (transvection a b t) : (i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E) x.1 x.2.1 x.2.2) F = 0 := by
  let Y : (i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E := Pi.single i (s i * single a b 1)
  let φ : MatrixVariableIndex d → Polynomial E := fun x => Polynomial.C (s x.1 x.2.1 x.2.2) + Polynomial.C (Y x.1 x.2.1 x.2.2) * Polynomial.X
  have hev : ∀ (t : E) F, (aeval φ F).eval t = eval (fun x : MatrixVariableIndex d => s x.1 x.2.1 x.2.2 + Y x.1 x.2.1 x.2.2 * t) F := by
    intro t F
    induction F using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p v hp => simp only [map_mul, Polynomial.eval_mul, hp, aeval_X, eval_X]; simp [φ]
  have hder : ∀ F : MvPolynomial (MatrixVariableIndex d) E, Polynomial.derivative (aeval φ F) = aeval φ (∑ c, X ⟨i, c, a⟩ * pderiv ⟨i, c, b⟩ F) := by
    intro F
    rw [chain, Fintype.sum_sigma, Finset.sum_eq_single i, Fintype.sum_prod_type, map_sum]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single b]
      · simp [φ, Y, hab]
      · intro e _ he; simp [φ, Y, he]
      · simp
    · intro j _ hj; simp [φ, Y, hj]
    · simp
  have h0 : ∀ n, ∀ F ∈ I, (aeval φ F).coeff n = 0 := by
    intro n
    induction n with
    | zero => intro F hF; rw [Polynomial.coeff_zero_eq_eval_zero, hev]; simpa using hs F hF
    | succ n ih =>
      intro F hF
      have := ih _ (hD F hF)
      rw [← hder, Polynomial.coeff_derivative] at this
      exact (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero n)
  intro F hF
  have := hev t F
  rw [show aeval φ F = 0 from Polynomial.ext fun n => h0 n F hF, Polynomial.eval_zero] at this
  rw [this]
  congr 2
  ext ⟨j, c, e⟩
  by_cases hj : j = i
  · subst hj
    by_cases he : e = b <;> simp [Y, he, mul_comm]
  · simp [Y, hj]

omit [CharZero E] in
theorem gen {n : ℕ} (S : Submonoid (Matrix (Fin n) (Fin n) E)) (h : ∀ a b, a ≠ b → ∀ t, transvection a b t ∈ S)
    (M : Matrix (Fin n) (Fin n) E) (hM : M.det = 1) : M ∈ S := by
  rcases subsingleton_or_nontrivial (Fin n) with hn | hn
  · have : M = 1 := by
      ext a b
      rw [Subsingleton.elim b a, one_apply_eq, ← hM, det_eq_elem_of_subsingleton M a]
    exact this ▸ S.one_mem
  refine SpecialLinearGroup.diagonal_transvection_induction' (fun A => A.1 ∈ S) ⟨M, hM⟩ (fun i j hij c hc => ?_)
    (fun i j hij t => h i j hij t) fun A B hA hB => S.mul_mem hA hB
  have : (SpecialLinearGroup.diag2n hij c hc).1 = 1 * transvection i j (c - 1) * transvection j i 1 * transvection i j (c⁻¹ - 1) * transvection j i (-c) := by
    ext x y
    have := hij.symm
    by_cases h1 : y = i <;> by_cases h2 : y = j <;> by_cases h3 : x = i <;> by_cases h4 : x = j <;>
      simp_all [-one_mul, -Matrix.one_mul, SpecialLinearGroup.diag2n_coe, diagonal_apply, one_apply, eq_comm (b := y)] <;> field_simp <;> ring
  rw [this]
  exact S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem S.one_mem (h _ _ hij _)) (h _ _ hij.symm _)) (h _ _ hij _)) (h _ _ hij.symm _)
end PadicSections.G.FunctionFieldLanglands.VariableIndexSet
open PadicSections.G.FunctionFieldLanglands.VariableIndexSet in
theorem PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups.c4_holds : PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups.C4 := by
  intro E _ _ N d I h1 hD F hF s hs
  let Z : ((i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E) → Prop := fun s => ∀ F ∈ I, eval (fun x : MatrixVariableIndex d => s x.1 x.2.1 x.2.2) F = 0
  let S : Submonoid ((i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E) :=
    { carrier := {m | ∀ s, Z s → Z (s * m)}
      one_mem' := fun s hs => by rwa [mul_one]
      mul_mem' := fun ha hb s hs => by rw [← mul_assoc]; exact hb _ (ha _ hs) }
  have h2 : s ∈ S := by
    rw [← Finset.noncommProd_mulSingle s]
    refine S.noncommProd_mem _ _ _ fun i _ => ?_
    exact gen (S.comap (MonoidHom.mulSingle (fun i => Matrix (Fin (d i)) (Fin (d i)) E) i))
      (fun a b hab t s hs => step I i a b hab (fun F hF => hD F hF i a b hab) s hs t) _ (hs i)
  have := h2 1 (fun F hF => by simpa [one_apply] using h1 F hF) F hF
  rwa [one_mul] at this
