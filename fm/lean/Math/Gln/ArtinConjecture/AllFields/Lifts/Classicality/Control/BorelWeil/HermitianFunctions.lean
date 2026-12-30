import Mathlib
noncomputable section
open scoped ComplexConjugate Kronecker
namespace ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.BorelWeil₃
open Matrix Submodule
variable {G : Type} [Group G] {f h : G → ℂ}

def sp (f : G → ℂ) : Submodule ℂ (G → ℂ) := span ℂ (.range fun g x => f (g * x))

theorem translateSpan_le {U : Submodule ℂ (G → ℂ)} (m : ∀ g, (fun x => f (g * x)) ∈ U) : sp f ≤ U := span_le.2 (Set.range_subset_iff.2 m)

theorem translateSpan_le_of_mem₄ (m : f ∈ sp h) : sp f ≤ sp h := translateSpan_le fun g =>
  translateSpan_le (U := (sp h).comap (.funLeft ℂ ℂ (g * ·))) (fun a => subset_span ⟨a * g, funext fun _ => congrArg h (mul_assoc ..)⟩) m

theorem right_stability (m : f ∈ sp h) {b : G} {c : ℂ} (e : ∀ x, h (x * b) = c * h x) (x) : f (x * b) = c * f x :=
  translateSpan_le (U := LinearMap.eqLocus (.proj (x * b)) (c • LinearMap.proj (R := ℂ) (φ := fun _ : G => ℂ) x)) (fun g => by simp [← mul_assoc, e]) m

variable [StarMul G]

variable (f) in
def IsCoef : Prop := ∃ (ι : Type) (_ : Fintype ι) (T : G → Matrix ι ι ℂ) (u v : ι → ℂ),
  (∀ x y, T (x * y) = T x * T y) ∧ (∀ x, T (star x) = (T x)ᴴ) ∧ ∀ x, f x = u ⬝ᵥ T x *ᵥ v

theorem isCoef_char (c : ℂ) (m : ∀ x y, f (x * y) = f x * f y) (s : ∀ x, f (star x) = star (f x)) : IsCoef fun x => c * f x :=
  ⟨Unit, inferInstance, fun x => f x • 1, fun _ => c, 1, by simp [m, smul_smul, mul_comm], by simp [s], by simp [mulVec, dotProduct]⟩

theorem IsCoef.add : IsCoef f → IsCoef h → IsCoef (f + h) := fun ⟨_, _, T, u, v, a, b, c⟩ ⟨_, _, T', u', v', a', b', c'⟩ =>
  ⟨_, inferInstance, fun x => fromBlocks (T x) 0 0 (T' x), Sum.elim u u', Sum.elim v v', by simp [a, a', fromBlocks_multiply],
    by simp [b, b', fromBlocks_conjTranspose], by simp [c, c', fromBlocks_mulVec]⟩

theorem IsCoef.mul : IsCoef f → IsCoef h → IsCoef (f * h) := fun ⟨ι, _, T, u, v, a, b, c⟩ ⟨κ, _, T', u', v', a', b', c'⟩ => by
  have k (u v : ι → ℂ) (u' v' : κ → ℂ) : u ⬝ᵥ v * u' ⬝ᵥ v' = (fun i : ι × κ => u i.1 * u' i.2) ⬝ᵥ fun i => v i.1 * v' i.2 := by
    simp only [dotProduct, Fintype.sum_mul_sum, Fintype.sum_prod_type, mul_mul_mul_comm (u _) (v _)]
  exact ⟨ι × κ, inferInstance, fun x => T x ⊗ₖ T' x, fun i => u i.1 * u' i.2, fun i => v i.1 * v' i.2, by simp [a, a', mul_kronecker_mul],
    by simp [b, b', conjTranspose_kronecker], fun x => by rw [Pi.mul_apply, c, c', k]; exact congrArg _ (funext fun _ => k ..)⟩

theorem herm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (T : G → H → H) (mul : ∀ x y v, T (x * y) v = T x (T y v))
    (adj : ∀ x u v, inner ℂ (T x u) v = inner ℂ u (T (star x) v)) (u v) (e : ∀ x, f x = inner ℂ u (T x v)) :
    ∃ h ∈ sp f, f ∈ sp h ∧ ∀ x, h (star x) = conj (h x) := by
  have key {u c} v (m : c ∈ span ℂ (.range (T · u))) : (fun x => inner ℂ c (T x v)) ∈ sp fun x => inner ℂ u (T x v) := by
    induction m using span_induction with
    | mem _ m => obtain ⟨g, rfl⟩ := m; exact subset_span ⟨star g, by simp only [adj, mul]⟩
    | zero => simp only [inner_zero_left]; exact zero_mem _
    | add _ _ _ _ a b => simp only [inner_add_left]; exact add_mem a b
    | smul c _ _ a => simp only [inner_smul_left]; exact smul_mem _ (conj c) a
  have proj u v : ∃ w ∈ span ℂ (.range (T · u)), ∀ x, inner ℂ (T x u) v = inner ℂ (T x u) w := by
    obtain ⟨w, m, z, o, rfl⟩ := (span ℂ (.range (T · u))).exists_add_mem_mem_orthogonal v
    exact ⟨w, m, fun x => by rw [inner_add_right, o _ (subset_span ⟨x, rfl⟩), add_zero]⟩
  obtain ⟨w, m, a⟩ := proj u v
  obtain ⟨z, n, b⟩ := proj w u
  obtain rfl : f = fun x => inner ℂ u (T x w) := funext fun x => by simpa only [adj, star_star, e] using a (star x)
  refine ⟨_, key w m, ?_, fun x => by simp only [inner_conj_symm, adj]⟩
  convert key w n using 2 with x
  rw [← inner_conj_symm, b, inner_conj_symm]

theorem IsCoef.herm : IsCoef f → ∃ h ∈ sp f, f ∈ sp h ∧ ∀ x, h (star x) = conj (h x) := fun ⟨ι, _, T, u, v, a, b, c⟩ =>
  have i (u v : EuclideanSpace ℂ ι) : inner ℂ u v = star u.ofLp ⬝ᵥ v.ofLp := dotProduct_comm v.ofLp _
  BorelWeil₃.herm (H := EuclideanSpace ℂ ι) (fun x v => .toLp 2 (T x *ᵥ v.ofLp)) (by simp [a]) (fun _ _ _ => by simp only [i, b, star_mulVec, dotProduct_mulVec])
    (.toLp 2 (star u)) (.toLp 2 v) fun x => by simp only [i, c, star_star]

theorem eq_zero_of_emb {K k T σ : Type} [Field K] [Field k] [CharZero k] [Fintype T] [Fintype σ] {τ : T → K →+* k} (inj : Function.Injective τ)
    {P : MvPolynomial (T × σ) k} (h : ∀ y : σ → K, P.eval (fun z => τ z.1 (y z.2)) = 0) : P = 0 := by
  classical
  let e : (σ → K) →+ T × σ → k := .mk' (fun y z => τ z.1 (y z.2)) fun _ _ => funext fun _ => map_add ..
  have top : span k (.range e) = ⊤ := (span_flip_eq_top_iff_linearIndependent (f := fun z y => e y z)).2 <| Fintype.linearIndependent_iff.2 fun c o z =>
    Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom K k).comp _ (RingHom.coe_monoidHom_injective.comp inj)) (fun i => c (i, z.2))
      (funext fun a => by simpa [e, Fintype.sum_prod_type, Pi.single_apply, apply_ite] using congrFun o (Pi.single z.2 a)) z.1
  have key z (m : z ∈ span k (.range e)) : ∀ a, (∀ y, P.eval (a + e y) = 0) → ∀ y, P.eval (a + z + e y) = 0 := by
    induction m using Submodule.closure_induction with
    | zero => simp
    | add _ _ _ _ u v => exact fun a o => add_assoc a _ _ ▸ v _ (u a o)
    | smul_mem c _ m =>
      obtain ⟨x, rfl⟩ := m
      intro a o y
      obtain ⟨Q, q⟩ : ∃ Q : Polynomial k, ∀ c, Q.eval c = P.eval (a + c • e x + e y) := ⟨P.aeval fun z => .C (a z) + .X * .C (e x z) + .C (e y z), fun c =>
        by clear * -; induction P using MvPolynomial.induction_on <;> simp_all [-Polynomial.X_mul_C]⟩
      rw [← q, Q.eq_zero_of_infinite_isRoot (Set.infinite_of_injective_forall_mem Nat.cast_injective fun n : ℕ => (q n).trans ?_), Polynomial.eval_zero]
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, add_assoc, ← map_add, o]
  exact MvPolynomial.funext fun z => by simpa using key z (top ▸ trivial) 0 (fun y => by rw [zero_add]; exact h y) 0

end ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.BorelWeil₃
