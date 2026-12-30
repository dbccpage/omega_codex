import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.SubnormalChain

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Kronecker Topology
section
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I] (v : I → K) (o : I)
def twoSidedEigenvectorMatrices : Submodule K (Matrix I I K) where
  carrier := {F | F *ᵥ v = (F *ᵥ v) o • v ∧ v ᵥ* F = (F *ᵥ v) o • v}
  add_mem' := by
    rintro F G ⟨a, b⟩ ⟨c, d⟩
    simp only [Set.mem_ofPred_eq, Matrix.add_mulVec, Matrix.vecMul_add, Pi.add_apply, add_smul]
    exact ⟨by rw [← a, ← c], by rw [b, d]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro t F ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Matrix.smul_mulVec, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
    exact ⟨by rw [← a], by rw [b]⟩

theorem finrank_twoSidedEigenvector_le (h : v o = 1) : Module.finrank K (twoSidedEigenvectorMatrices v o) ≤ (Fintype.card I - 1) ^ 2 + 1 := by
  let f : twoSidedEigenvectorMatrices v o →ₗ[K] Matrix {x // x ≠ o} {x // x ≠ o} K × K :=
    { toFun := fun F => (F.1.submatrix Subtype.val Subtype.val, (F.1 *ᵥ v) o)
      map_add' := fun F G => by ext <;> simp [Matrix.add_mulVec]
      map_smul' := fun t F => by ext <;> simp [Matrix.smul_mulVec] }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨F, a, b⟩ e
    have e1 : ∀ x y, x ≠ o → y ≠ o → F x y = 0 := fun x y hx hy => congrFun (congrFun (congrArg Prod.fst e) ⟨x, hx⟩) ⟨y, hy⟩
    have e2 : (F *ᵥ v) o = 0 := congrArg Prod.snd e
    rw [e2, zero_smul] at a b
    have r : ∀ y, y ≠ o → F o y = 0 := fun y hy => by
      have := congrFun b y
      rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single o (fun x _ hx => by rw [e1 x y hx hy, mul_zero]) (by simp)] at this
      simpa [h] using this
    have r' : ∀ x y, y ≠ o → F x y = 0 := fun x y hy => by
      by_cases hx : x = o
      · rw [hx, r y hy]
      · exact e1 x y hx hy
    ext x y
    by_cases hy : y = o
    · have := congrFun a x
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single o (fun z _ hz => by rw [r' x z hz, zero_mul]) (by simp)] at this
      simpa [h, hy] using this
    · exact r' x y hy
  have := LinearMap.finrank_le_finrank_of_injective hf
  simpa [Module.finrank_matrix, sq] using this
end

section
variable {K : Type} [Field K] {r : ℕ}
theorem single_mem_span_kronecker_adjugate_of_bg {S : Set (Matrix (Fin r) (Fin r) K)} (h : HasMaximalConjugationSpan S) {i j k l : Fin r} (h1 : i ≠ j) (h2 : k ≠ l) :
    Matrix.single (i, j) (k, l) (1 : K) ∈ Submodule.span K ((fun a => a ⊗ₖ a.adjugateᵀ) '' S) := by
  let v : Fin r × Fin r → K := fun x => if x.1 = x.2 then 1 else 0
  have le : Submodule.span K ((fun a => a ⊗ₖ a.adjugateᵀ) '' S) ≤ twoSidedEigenvectorMatrices v (i, i) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, -, rfl⟩
    have e1 : (a ⊗ₖ a.adjugateᵀ) *ᵥ v = a.det • v := by
      funext x
      have := congrFun (congrFun (Matrix.mul_adjugate a) x.1) x.2
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, v, Matrix.mul_apply, Matrix.one_apply] using this
    have e2 : v ᵥ* (a ⊗ₖ a.adjugateᵀ) = a.det • v := by
      funext x
      have := congrFun (congrFun (Matrix.adjugate_mul a) x.2) x.1
      simpa [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, v, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using this
    constructor <;> simp [e1, e2, v]
  rw [Submodule.eq_of_le_of_finrank_le le (le_trans (finrank_twoSidedEigenvector_le v (i, i) (by simp [v])) (by simpa [sq, HasMaximalConjugationSpan] using h))]
  have e1 : Matrix.single (i, j) (k, l) (1 : K) *ᵥ v = 0 := by simp [Matrix.single_mulVec, v, h2]
  have e2 : v ᵥ* Matrix.single (i, j) (k, l) (1 : K) = 0 := by
    rw [← Matrix.mulVec_transpose, Matrix.transpose_single]; simp [Matrix.single_mulVec, v, h1]
  constructor <;> simp [e1, e2]

theorem hasMaximalConjugationSpan_mono {S S' : Set (Matrix (Fin r) (Fin r) K)} (h : HasMaximalConjugationSpan S) (s : S ⊆ S') : HasMaximalConjugationSpan S' :=
  le_trans h (Submodule.finrank_mono (Submodule.span_mono (Set.image_mono s)))

theorem mul_kronecker_adjugate_transpose (a b : Matrix (Fin r) (Fin r) K) : (a * b) ⊗ₖ (a * b).adjugateᵀ = a ⊗ₖ a.adjugateᵀ * b ⊗ₖ b.adjugateᵀ := by
  rw [Matrix.adjugate_mul_distrib, Matrix.transpose_mul, Matrix.mul_kronecker_mul]

theorem not_commute_kronecker_adjugate_of_bg (hr : 2 ≤ r) {S S' : Set (Matrix (Fin r) (Fin r) K)} (h : HasMaximalConjugationSpan S) (h' : HasMaximalConjugationSpan S')
    (c : ∀ a ∈ S, ∀ b ∈ S', Commute (a ⊗ₖ a.adjugateᵀ) (b ⊗ₖ b.adjugateᵀ)) : False := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
  obtain ⟨i, j, n⟩ := exists_pair_ne (Fin r)
  have key : ∀ F ∈ Submodule.span K ((fun a => a ⊗ₖ a.adjugateᵀ) '' S), ∀ G ∈ Submodule.span K ((fun a => a ⊗ₖ a.adjugateᵀ) '' S'), Commute F G := by
    intro F hF G hG
    induction hF using Submodule.span_induction with
    | mem x hx =>
      induction hG using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact c a ha b hb
      | zero => exact Commute.zero_right _
      | add _ _ _ _ p q => exact p.add_right q
      | smul t _ _ p => exact p.smul_right t
    | zero => exact Commute.zero_left _
    | add _ _ _ _ p q => exact p.add_left q
    | smul t _ _ p => exact p.smul_left t
  have := congrFun (congrFun (key _ (single_mem_span_kronecker_adjugate_of_bg h n n.symm) _ (single_mem_span_kronecker_adjugate_of_bg h' n.symm n)).eq (i, j)) (i, j)
  simp [n, n.symm] at this

theorem eq_zero_or_injective_of_intertwines (hr : 2 ≤ r) {S : Set (Matrix (Fin r) (Fin r) K)} (h : HasMaximalConjugationSpan S) {a : ℕ} (B : Matrix (Fin a) (Fin r) K)
    (c : ∀ s ∈ S, ∃ t : Matrix (Fin a) (Fin a) K, t * B = B * s) : B = 0 ∨ B.mulVec.Injective := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
  refine or_iff_not_imp_right.2 fun n => ?_
  obtain ⟨u, hu, u0⟩ : ∃ u, B *ᵥ u = 0 ∧ u ≠ 0 := by
    by_contra! e
    exact n ((injective_iff_map_eq_zero B.mulVecLin).2 e)
  obtain ⟨k, hk⟩ := Function.ne_iff.1 u0
  ext m i
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨l, hl⟩ := exists_ne k
  have key : ∀ F ∈ Submodule.span K ((fun a => a ⊗ₖ a.adjugateᵀ) '' S), ∑ x, ∑ y, B m x * F (x, j) (y, l) * u y = 0 := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨t, ht⟩ := c s hs
      have e : (B *ᵥ (s *ᵥ u)) m = 0 := by rw [Matrix.mulVec_mulVec, ← ht, ← Matrix.mulVec_mulVec, hu]; simp
      have := congrArg (· * s.adjugate l j) e
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, zero_mul] at this
      rw [← this]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp; ring
    | zero => simp
    | add _ _ _ _ p q => simp [mul_add, add_mul, Finset.sum_add_distrib, p, q]
    | smul t _ _ p =>
      have := congrArg (t * ·) p
      simp only [Finset.mul_sum, mul_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp; ring
  have := key _ (single_mem_span_kronecker_adjugate_of_bg h hj.symm hl.symm)
  simp only [Matrix.single_apply, Prod.mk.injEq, and_true, ite_and, mul_ite, ite_mul, mul_one, mul_zero, zero_mul] at this
  simpa [show u k ≠ 0 from hk] using this

theorem hasMaximalConjugationSpan_of_mul_mul {S S' : Set (Matrix (Fin r) (Fin r) K)} (h : HasMaximalConjugationSpan S) (x y : Matrix (Fin r) (Fin r) K) (c : ∀ a ∈ S, ∃ b ∈ S', a = x * b * y) : HasMaximalConjugationSpan S' := by
  refine le_trans h (le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le (LinearMap.mulLeftRight K (x ⊗ₖ x.adjugateᵀ, y ⊗ₖ y.adjugateᵀ)) _))
  rw [Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, hb, rfl⟩ := c a ha
  exact ⟨_, ⟨b, hb, rfl⟩, by simp only [mul_kronecker_adjugate_transpose, LinearMap.mulLeftRight_apply]⟩
end
end ProPGrothendieck.HyperbolicCurves
