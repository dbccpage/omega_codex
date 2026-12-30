import Mathlib

open scoped Matrix Classical

namespace DefiniteUnitaryGroup
namespace HighestWeightExistence₂
variable {n : ℕ}

noncomputable def RegularFunctionsGL₂ (n : ℕ) : Subalgebra ℂ (GL (Fin n) ℂ → ℂ) :=
  Algebra.adjoin ℂ (insert (fun g => (g.val.det)⁻¹) (Set.range fun (p : Fin n × Fin n) g => g.val p.1 p.2))

theorem co_mem (i j : Fin n) : (fun g : GL (Fin n) ℂ => g.val i j) ∈ RegularFunctionsGL₂ n :=
  Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)

theorem det_inv_mem_regularFunctions : (fun g : GL (Fin n) ℂ => (g.val.det)⁻¹) ∈ RegularFunctionsGL₂ n :=
  Algebra.subset_adjoin (Or.inl rfl)

theorem det_ne (g : GL (Fin n) ℂ) : g.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

def IsRegularWithDetPower (N : ℕ) (f : GL (Fin n) ℂ → ℂ) : Prop := ∃ P : MvPolynomial (Fin n × Fin n) ℂ,
  ∀ g, f g * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) P

theorem det_poly : ∃ D : MvPolynomial (Fin n × Fin n) ℂ, ∀ g : GL (Fin n) ℂ,
    MvPolynomial.eval (fun p => g.val p.1 p.2) D = g.val.det := by
  refine ⟨(Matrix.of fun i j => MvPolynomial.X (i, j)).det, fun g => ?_⟩
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

theorem IsRegularWithDetPower.mono {N M : ℕ} {f : GL (Fin n) ℂ → ℂ} (h : IsRegularWithDetPower N f) (hM : N ≤ M) : IsRegularWithDetPower M f := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨D, hD⟩ := det_poly (n := n)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  refine ⟨P * D ^ k, fun g => ?_⟩
  rw [map_mul, map_pow, hD, ← hP, pow_add, mul_assoc]

theorem exists_isRegularWithDetPower_of_mem {f : GL (Fin n) ℂ → ℂ} (hf : f ∈ RegularFunctionsGL₂ n) : ∃ N, IsRegularWithDetPower N f := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨p, rfl⟩
    · exact ⟨1, 1, fun g => by simp [det_ne g]⟩
    · exact ⟨0, MvPolynomial.X p, fun g => by simp⟩
  | algebraMap r => exact ⟨0, MvPolynomial.C r, fun g => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    obtain ⟨P, hP⟩ := hN.mono (Nat.le_add_right N M)
    obtain ⟨Q, hQ⟩ := hM.mono (Nat.le_add_left M N)
    exact ⟨N + M, P + Q, fun g => by rw [map_add, ← hP, ← hQ, Pi.add_apply, add_mul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨N, P, hP⟩ := hx
    obtain ⟨M, Q, hQ⟩ := hy
    exact ⟨N + M, P * Q, fun g => by rw [map_mul, ← hP, ← hQ, Pi.mul_apply, pow_add]; ring⟩

def TS (n : ℕ) : Set (GL (Fin n) ℂ → GL (Fin n) ℂ → ℂ) :=
  {F | ∃ p ∈ RegularFunctionsGL₂ n, ∃ u ∈ RegularFunctionsGL₂ n, F = fun g x => p g * u x}

theorem mul_mem_span_pureTensors {F F' : GL (Fin n) ℂ → GL (Fin n) ℂ → ℂ} (h : F ∈ Submodule.span ℂ (TS n))
    (h' : F' ∈ Submodule.span ℂ (TS n)) : F * F' ∈ Submodule.span ℂ (TS n) := by
  have := Submodule.mul_mem_mul h h'
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨p, hp, u, hu, rfl⟩, _, ⟨q, hq, v, hv, rfl⟩, rfl⟩
  refine ⟨p * q, mul_mem hp hq, u * v, mul_mem hu hv, ?_⟩
  ext g x
  simp only [Pi.mul_apply]
  ring

theorem rightTranslate_mem_span_pureTensors {f : GL (Fin n) ℂ → ℂ} (hf : f ∈ RegularFunctionsGL₂ n) :
    (fun g x => f (x * g)) ∈ Submodule.span ℂ (TS n) := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨p, rfl⟩
    · exact Submodule.subset_span ⟨_, det_inv_mem_regularFunctions, _, det_inv_mem_regularFunctions, by ext g x; simp⟩
    · have : (fun (g x : GL (Fin n) ℂ) => (x * g).val p.1 p.2) =
          ∑ k, fun (g x : GL (Fin n) ℂ) => g.val k p.2 * x.val p.1 k := by
        ext g x
        simp [Matrix.mul_apply, mul_comm]
      rw [this]
      exact Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨_, co_mem _ _, _, co_mem _ _, rfl⟩
  | algebraMap r =>
    exact Submodule.subset_span ⟨_, (RegularFunctionsGL₂ n).algebraMap_mem r, 1, one_mem _, by ext g x; simp⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem_span_pureTensors hx hy

theorem finiteDimensional_and_regular_of_mem_span {F : GL (Fin n) ℂ → GL (Fin n) ℂ → ℂ} (h : F ∈ Submodule.span ℂ (TS n)) :
    (∃ U : Submodule ℂ (GL (Fin n) ℂ → ℂ), FiniteDimensional ℂ U ∧ ∀ g, F g ∈ U) ∧
    (∀ g, F g ∈ RegularFunctionsGL₂ n) ∧ ∀ l : (GL (Fin n) ℂ → ℂ) →ₗ[ℂ] ℂ, (fun g => l (F g)) ∈ RegularFunctionsGL₂ n := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, u, hu, rfl⟩ := hx
    have e : ∀ g, (fun x => p g * u x) = p g • u := fun g => rfl
    refine ⟨⟨ℂ ∙ u, inferInstance, fun g => ?_⟩, fun g => ?_, fun l => ?_⟩
    · exact Submodule.smul_mem _ (p g) (Submodule.mem_span_singleton_self u)
    · exact Subalgebra.smul_mem _ hu (p g)
    · have : (fun g => l (fun x => p g * u x)) = l u • p := by
        ext g; rw [e, map_smul]; simp [mul_comm]
      rw [this]; exact Subalgebra.smul_mem _ hp _
  | zero =>
    refine ⟨⟨⊥, inferInstance, fun g => zero_mem _⟩, fun g => zero_mem _, fun l => ?_⟩
    have : (fun g : GL (Fin n) ℂ => l ((0 : GL (Fin n) ℂ → GL (Fin n) ℂ → ℂ) g)) = 0 := by
      ext g; simp
    rw [this]; exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨⟨U, hU, hU'⟩, h2, h3⟩ := hx
    obtain ⟨⟨V, hV, hV'⟩, h2', h3'⟩ := hy
    refine ⟨⟨U ⊔ V, inferInstance, fun g => Submodule.add_mem_sup (hU' g) (hV' g)⟩,
      fun g => add_mem (h2 g) (h2' g), fun l => ?_⟩
    have : (fun g => l ((x + y) g)) = (fun g => l (x g)) + fun g => l (y g) := by
      ext g; simp
    rw [this]; exact add_mem (h3 l) (h3' l)
  | smul c x _ hx =>
    obtain ⟨⟨U, hU, hU'⟩, h2, h3⟩ := hx
    refine ⟨⟨U, hU, fun g => U.smul_mem c (hU' g)⟩,
      fun g => Subalgebra.smul_mem _ (h2 g) c, fun l => ?_⟩
    have : (fun g => l ((c • x) g)) = c • (fun g => l (x g)) := by
      ext g; simp
    rw [this]; exact Subalgebra.smul_mem _ (h3 l) c

def HasHighestWeightFunction (a : Fin n → ℤ) : Prop := ∃ f ∈ RegularFunctionsGL₂ n, f 1 = 1 ∧ ∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id →
  ∀ x, f (x * b) = (∏ i, b.val i i ^ a i) * f x

theorem diag_ne {b : GL (Fin n) ℂ} (hb : b.val.BlockTriangular id) (i : Fin n) : b.val i i ≠ 0 := by
  have := det_ne b
  rw [Matrix.det_of_isUpperTriangular hb] at this
  exact Finset.prod_ne_zero_iff.1 this i (Finset.mem_univ i)

theorem HasHighestWeightFunction.add {a a' : Fin n → ℤ} (h : HasHighestWeightFunction a) (h' : HasHighestWeightFunction a') : HasHighestWeightFunction (a + a') := by
  obtain ⟨f, hf, h1, h2⟩ := h
  obtain ⟨f', hf', h1', h2'⟩ := h'
  refine ⟨f * f', mul_mem hf hf', by simp [h1, h1'], fun b hb x => ?_⟩
  simp only [Pi.mul_apply, Pi.add_apply, h2 b hb, h2' b hb, zpow_add₀ (diag_ne hb _),
    Finset.prod_mul_distrib]
  ring

theorem hf_zero : HasHighestWeightFunction (0 : Fin n → ℤ) := ⟨1, one_mem _, rfl, fun b _ x => by simp⟩

theorem hf_neg : HasHighestWeightFunction (fun _ : Fin n => (-1 : ℤ)) := by
  refine ⟨_, det_inv_mem_regularFunctions, by simp, fun b hb x => ?_⟩
  simp [Matrix.det_of_isUpperTriangular hb]

theorem hf_low (p : Fin n → Prop) (hp : ∀ i j, i ≤ j → p j → p i) :
    HasHighestWeightFunction (fun i => if p i then (1 : ℤ) else 0) := by
  refine ⟨fun g => (g.val.toBlock p p).det, ?_, by simp, fun b hb x => ?_⟩
  · have : (fun g : GL (Fin n) ℂ => (g.val.toBlock p p).det) = ∑ σ : Equiv.Perm {i // p i},
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • ∏ i, fun g : GL (Fin n) ℂ => g.val (σ i).1 i.1 := by
      ext g
      simp [Matrix.det_apply', Finset.prod_apply]
    rw [this]
    exact sum_mem fun σ _ => Subalgebra.smul_mem _ (prod_mem fun i _ => co_mem _ _) _
  · have h0 : b.val.toBlock (fun i => ¬ p i) p = 0 := by
      ext i j
      refine hb ?_
      by_contra h
      exact i.2 (hp _ _ (not_lt.1 h) j.2)
    have ht : (b.val.toBlock p p).BlockTriangular id := fun i j h => hb h
    simp only [Units.val_mul]
    rw [Matrix.toBlock_mul_eq_add p p p, h0, Matrix.mul_zero, add_zero, Matrix.det_mul,
      Matrix.det_of_isUpperTriangular ht, mul_comm]
    congr 1
    have : ∀ i, b.val i i ^ (if p i then (1 : ℤ) else 0) = if p i then b.val i i else 1 := by
      intro i; split_ifs <;> simp
    simp only [this, Matrix.toBlock_apply]
    rw [← Finset.prod_filter]
    exact (Finset.prod_subtype _ (by simp) fun i => b.val i i).symm

theorem hf_nat (M : ℕ) : ∀ a : Fin n → ℤ, Antitone a → (∀ i, 0 ≤ a i ∧ a i ≤ M) → HasHighestWeightFunction a := by
  induction M with
  | zero =>
    intro a _ h
    have : a = 0 := funext fun i => le_antisymm (by simpa using (h i).2) (h i).1
    rw [this]; exact hf_zero
  | succ M ih =>
    intro a ha h
    have := (ih (fun i => min (a i) M) (fun i j hij => min_le_min_right _ (ha hij))
      (fun i => ⟨le_min (h i).1 (by positivity), min_le_right _ _⟩)).add
      (hf_low (fun i => (M : ℤ) < a i) fun i j hij hj => hj.trans_le (ha hij))
    convert this using 1
    ext i
    have := h i
    simp only [Pi.add_apply]
    split_ifs <;> push_cast at this <;> omega

theorem hf_all (a : Fin n → ℤ) (ha : Antitone a) : HasHighestWeightFunction a := by
  have h1 : ∀ (c : ℕ) (a : Fin n → ℤ), HasHighestWeightFunction (fun i => a i + c) → HasHighestWeightFunction a := by
    intro c
    induction c with
    | zero => intro a h; simpa using h
    | succ c ih =>
      intro a h
      refine ih a ?_
      convert h.add hf_neg using 1
      ext i
      simp only [Pi.add_apply]
      push_cast
      ring
  have h2 : ∀ i, (a i).natAbs ≤ ∑ j, (a j).natAbs := fun i =>
    Finset.single_le_sum (f := fun j => (a j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  generalize ∑ j, (a j).natAbs = c at h2
  refine h1 c a (hf_nat (2 * c) _ (fun i j hij => ?_) fun i => ?_)
  · have := ha hij
    show a j + c ≤ a i + c
    omega
  · have := h2 i
    push_cast; omega

end HighestWeightExistence₂
end DefiniteUnitaryGroup
