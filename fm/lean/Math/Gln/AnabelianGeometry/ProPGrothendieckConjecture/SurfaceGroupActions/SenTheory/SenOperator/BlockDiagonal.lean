import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CanonicalOperatorStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.MatrixNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.FixedRing

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
section
variable {n m A : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [NormedRing A] [IsUltrametricDist A]
omit [DecidableEq n] [DecidableEq m] [IsUltrametricDist A] in
private theorem bd1 (x y : Matrix n n A) (x' y' : Matrix m m A) : Matrix.fromBlocks (x * y) 0 0 (x' * y') = Matrix.fromBlocks x 0 0 x' * Matrix.fromBlocks y 0 0 y' := by simp [Matrix.fromBlocks_multiply]
omit [DecidableEq n] [DecidableEq m] [IsUltrametricDist A] in
private theorem bd2 (x y : Matrix n n A) (x' y' : Matrix m m A) (b c : Matrix n m A) :
    Matrix.fromBlocks x 0 0 x' * Matrix.fromBlocks 0 b 0 0 = Matrix.fromBlocks 0 c 0 0 * Matrix.fromBlocks y 0 0 y' ↔ x * b = c * y' := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
def blockDiagonalRingHom₂ : Mx n A × Mx m A →+* Mx (n ⊕ m) A where
  toFun z := Matrix.fromBlocks z.1 0 0 z.2
  map_one' := Matrix.fromBlocks_one
  map_mul' a b := bd1 a.1 b.1 a.2 b.2
  map_zero' := Matrix.fromBlocks_zero
  map_add' a b := Matrix.ext fun i j => by rcases i with i | i <;> rcases j with j | j <;> first | rfl | exact (add_zero (0 : A)).symm
theorem norm_blockDiagonal_le (z : Mx n A × Mx m A) : ‖blockDiagonalRingHom₂ z‖ ≤ ‖z‖ := (Mx.le_iff _ (norm_nonneg _)).2 fun i j => by
  rcases i with i | i <;> rcases j with j | j
  exacts [(Mx.ent z.1 i j).trans (norm_fst_le z), norm_zero.trans_le (norm_nonneg z), norm_zero.trans_le (norm_nonneg z), (Mx.ent z.2 i j).trans (norm_snd_le z)]
theorem blockDiagonal_mul_eq_mul_blockDiagonal_iff (x y : Matrix n n A) (x' y' : Matrix m m A) (b c : Matrix n m A) (B C : Mx (n ⊕ m) A) (hB : B = Matrix.fromBlocks 0 b 0 0) (hC : C = Matrix.fromBlocks 0 c 0 0) :
    blockDiagonalRingHom₂ (x, x') * B = C * blockDiagonalRingHom₂ (y, y') ↔ x * b = c * y' := by
  subst hB hC
  exact bd2 x y x' y' b c
end
theorem uq_of_ex_dc : PadicExponential → Decompletion₂ → OperatorsCanonical := by
  intro ex dc p _ G A _ _ _ _ _ _ κ χ k e H 𝒩 n m θ Θ θ' Θ' b hp h hx q
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let P := Mx (Fin n) A × Mx (Fin m) A
  have : IsUltrametricDist P := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b => max_le
    ((IsUltrametricDist.norm_add_le_max a.1 b.1).trans (max_le_max (norm_fst_le a) (norm_fst_le b))) ((IsUltrametricDist.norm_add_le_max a.2 b.2).trans (max_le_max (norm_snd_le a) (norm_snd_le b)))
  have o : ‖(1 : P)‖ ≤ 1 := max_le (Mx.one_le h.one) (Mx.one_le h.one)
  have nz : ∀ z : P, (∀ i j, ‖z.1 i j‖ * p ^ 5 ≤ p ^ k) → (∀ i j, ‖z.2 i j‖ * p ^ 5 ≤ p ^ k) → ‖z‖ * p ^ 5 ≤ p ^ k := fun z a b => by
    simp only [← le_div_iff₀ (show (0 : ℝ) < p ^ 5 by positivity)] at a b ⊢
    exact max_le ((Mx.le_iff _ (by positivity)).2 a) ((Mx.le_iff _ (by positivity)).2 b)
  have fz : ∀ z : P, (∀ i j (s : G), s • z.1 i j = z.1 i j) → (∀ i j (s : G), s • z.2 i j = z.2 i j) → ∀ s : G, s • blockDiagonalRingHom₂ z = blockDiagonalRingHom₂ z := fun z a b s => Matrix.ext fun i j => by
    rcases i with i | i <;> rcases j with j | j
    exacts [a i j s, smul_zero s, smul_zero s, b i j s]
  have ez : ∀ (a : ℚ_[p]) (z : P), ‖a‖ * p ^ k ≤ 1 → ‖z‖ * p ^ 5 ≤ p ^ k → exp (a • blockDiagonalRingHom₂ z) = blockDiagonalRingHom₂ (exp (a • z.1), exp (a • z.2)) := fun a z ha hz => by
    have w : ‖a • z‖ ≤ (p : ℝ)⁻¹ := by
      refine le_trans ?_ (inv_anti₀ (by positivity) (le_self_pow₀ p1.le (n := 5) (by omega)))
      rw [← one_div, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (norm_smul_le a z) (by positivity)).trans (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hz (norm_nonneg a)).trans ha)
    have e1 : a • blockDiagonalRingHom₂ z = blockDiagonalRingHom₂ (a • z) := Matrix.ext fun i j => by rcases i with i | i <;> rcases j with j | j <;> first | rfl | exact smul_zero a
    rw [e1, ← exp_nat ex hp o (Mx.one_le h.one) blockDiagonalRingHom₂ (AddMonoidHomClass.continuous_of_bound _ 1 fun x => by simpa using norm_blockDiagonal_le x) w ((norm_blockDiagonal_le _).trans w)]
    exact congrArg blockDiagonalRingHom₂ (Prod.ext (exp_nat ex hp o (Mx.one_le h.one) (RingHom.fst _ _) continuous_fst w ((norm_fst_le _).trans w))
      (exp_nat ex hp o (Mx.one_le h.one) (RingHom.snd _ _) continuous_snd w ((norm_snd_le _).trans w)))
  have n1 := nz (θ, θ') (fun i j => (hx _ (.inl ⟨i, j, .inl rfl⟩)).1) fun i j => (hx _ (.inr ⟨i, j, .inl rfl⟩)).1
  have n2 := nz (Θ, Θ') (fun i j => (hx _ (.inl ⟨i, j, .inr rfl⟩)).1) fun i j => (hx _ (.inr ⟨i, j, .inr rfl⟩)).1
  let B : Mx (Fin n ⊕ Fin m) A := Matrix.fromBlocks 0 b 0 0
  have sB : ∀ s : G, s • B = Matrix.fromBlocks 0 (b.map (s • ·)) 0 0 := fun s => Matrix.ext fun i j => by rcases i with i | i <;> rcases j with j | j <;> first | rfl | exact smul_zero s
  obtain ⟨r1, r2, r3⟩ := uq0 ex dc hp (Mx.ts h) (b := B) ((mul_le_mul_of_nonneg_right (norm_blockDiagonal_le _) (by positivity)).trans n1) ((mul_le_mul_of_nonneg_right (norm_blockDiagonal_le _) (by positivity)).trans n2)
    (fz (θ, θ') (fun i j => (hx _ (.inl ⟨i, j, .inl rfl⟩)).2) fun i j => (hx _ (.inr ⟨i, j, .inl rfl⟩)).2)
    (fz (Θ, Θ') (fun i j => (hx _ (.inl ⟨i, j, .inr rfl⟩)).2) fun i j => (hx _ (.inr ⟨i, j, .inr rfl⟩)).2) fun s l l1 l2 => by
      obtain ⟨l', a1, a2, -, a4⟩ := h.log ex hp s
      have lp : ∀ x : ℤ_[p], ‖x‖ < 1 → ‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := fun x hx => by
        obtain ⟨c, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd x).1 hx
        show ‖(p : ℤ_[p]) * c‖ ≤ _
        rw [norm_mul, PadicInt.norm_p]; exact mul_le_of_le_one_right (by positivity) c.2
      have := ((ex p ℚ_[p] hp (by simp)).1 _ _ (lp l' a1) (lp l l1)).2.1
      rw [a2, l2, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at this
      rw [ez _ _ (h.kn s) n1, ez _ _ (this ▸ a4) n2, ← map_mul]
      exact (blockDiagonal_mul_eq_mul_blockDiagonal_iff _ _ _ _ _ _ _ _ (sB s) rfl).2 (q s l l1 l2)
  exact ⟨fun s => Matrix.ext fun i j => congrFun (congrFun (r1 s) (.inl i)) (.inr j), (blockDiagonal_mul_eq_mul_blockDiagonal_iff _ _ _ _ _ _ _ _ rfl rfl).1 r2.eq.symm, fun z => (blockDiagonal_mul_eq_mul_blockDiagonal_iff _ _ _ _ _ _ _ _ rfl rfl).1 (r3 z).eq.symm⟩
end ProPGrothendieck.SenTheoryCharts
