import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BumpOperatorLinearity

open Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityFiniteDimension

variable {E : Type} [AddCommGroup E] [Module ℂ E]

lemma fin_of (S S₁ S₂ : Submodule ℂ E) [FiniteDimensional ℂ S₁] [FiniteDimensional ℂ S₂] (g : Module.End ℂ E)
    (h1 : ∀ v ∈ S, g v ∈ S₁) (h2 : ∀ v ∈ S, g v = 0 → v ∈ S₂) : FiniteDimensional ℂ S := by
  let f : S →ₗ[ℂ] S₁ := (g.domRestrict S).codRestrict S₁ (fun v => h1 v.1 v.2)
  have hk : FiniteDimensional ℂ (LinearMap.ker f) := by
    let j : LinearMap.ker f →ₗ[ℂ] S₂ := (S.subtype.domRestrict (LinearMap.ker f)).codRestrict S₂ (fun v => h2 v.1.1 v.1.2 (by
      have := congrArg Subtype.val (LinearMap.mem_ker.1 v.2)
      exact this))
    refine FiniteDimensional.of_injective j ?_
    intro x y h
    have := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext this)
  have hq : FiniteDimensional ℂ (S ⧸ LinearMap.ker f) := f.quotKerEquivRange.symm.finiteDimensional
  exact Module.Finite.of_submodule_quotient (LinearMap.ker f)

lemma comm1 {x y : Module.End ℂ E} (h : Commute x y) (P : ℂ[X]) : Commute (aeval x P) y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n r =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_left r y).mul_left (h.pow_left n)

lemma comm2 {x y : Module.End ℂ E} (h : Commute x y) (P Q : ℂ[X]) : Commute (aeval x P) (aeval y Q) :=
  (comm1 (comm1 h P).symm Q).symm

def CommonKernel₃ {ι : Type} (a : ι → Module.End ℂ E) (p : ι → ℂ[X]) : Submodule ℂ E := ⨅ i, LinearMap.ker (aeval (a i) (p i))

lemma mem_commonKernel_iff₂ {ι : Type} {a : ι → Module.End ℂ E} {p : ι → ℂ[X]} {v : E} : v ∈ CommonKernel₃ a p ↔ ∀ i, aeval (a i) (p i) v = 0 := by
  simp [CommonKernel₃, Submodule.mem_iInf]

theorem base {ι : Type} [Fintype ι] (a : ι → Module.End ℂ E) (T : Module.End ℂ E)
    (hT : ∀ (c : ι → ℂ) v, (∀ i, a i v = c i • v) → T v = (∏ i, c i) • v)
    (hf : ∀ c : ℂ, c ≠ 0 → FiniteDimensional ℂ (Module.End.eigenspace T c))
    (p : ι → ℂ[X]) (h1 : ∀ i, (p i).natDegree ≤ 1) (h0 : ∀ i, (p i).eval 0 ≠ 0) : FiniteDimensional ℂ (CommonKernel₃ a p) := by
  have hp : ∀ i, p i = C ((p i).coeff 1) * X + C ((p i).coeff 0) := fun i => eq_X_add_C_of_natDegree_le_one (h1 i)
  have hv : ∀ v ∈ CommonKernel₃ a p, ∀ i, (p i).coeff 1 • a i v + (p i).coeff 0 • v = 0 := by
    intro v hv i
    have := mem_commonKernel_iff₂.1 hv i
    rw [hp i] at this
    simpa [Algebra.algebraMap_eq_smul_one] using this
  have hd : ∀ i, (p i).coeff 0 ≠ 0 := fun i => by rw [coeff_zero_eq_eval_zero]; exact h0 i
  by_cases hB : ∃ i, (p i).coeff 1 = 0
  · obtain ⟨i, hi⟩ := hB
    have : CommonKernel₃ a p ≤ ⊥ := by
      intro v hv'
      have := hv v hv' i
      rw [hi, zero_smul, zero_add] at this
      exact (Submodule.mem_bot ℂ).2 ((smul_eq_zero.1 this).resolve_left (hd i))
    exact Submodule.finiteDimensional_of_le this
  · push Not at hB
    have hc : (∏ i, (-(p i).coeff 0 / (p i).coeff 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => div_ne_zero (neg_ne_zero.2 (hd i)) (hB i)
    have := hf _ hc
    refine Submodule.finiteDimensional_of_le (S₂ := Module.End.eigenspace T (∏ i, (-(p i).coeff 0 / (p i).coeff 1))) ?_
    intro v hv'
    rw [Module.End.mem_eigenspace_iff]
    refine hT _ v fun i => ?_
    have := hv v hv' i
    have e : (p i).coeff 1 • a i v = (p i).coeff 1 • ((-(p i).coeff 0 / (p i).coeff 1) • v) := by
      rw [smul_smul, mul_div_cancel₀ _ (hB i), neg_smul]; exact eq_neg_of_add_eq_zero_left this
    exact smul_right_injective _ (hB i) e

theorem alg {ι : Type} [Fintype ι] (a : ι → Module.End ℂ E) (hc : ∀ i j, Commute (a i) (a j)) (T : Module.End ℂ E)
    (hT : ∀ (c : ι → ℂ) v, (∀ i, a i v = c i • v) → T v = (∏ i, c i) • v)
    (hf : ∀ c : ℂ, c ≠ 0 → FiniteDimensional ℂ (Module.End.eigenspace T c)) :
    ∀ (N : ℕ) (p : ι → ℂ[X]), (∑ i, (p i).natDegree) ≤ N → (∀ i, (p i).eval 0 ≠ 0) → FiniteDimensional ℂ (CommonKernel₃ a p) := by
  intro N
  induction N with
  | zero =>
    intro p hN h0
    exact base a T hT hf p (fun i => by
      have := Finset.single_le_sum (f := fun i => (p i).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega) h0
  | succ N ih =>
    intro p hN h0
    by_cases hA : ∃ i, 2 ≤ (p i).natDegree
    swap
    · push Not at hA
      exact base a T hT hf p (fun i => by have := hA i; omega) h0
    obtain ⟨i, hi⟩ := hA
    obtain ⟨c, hcr⟩ := IsAlgClosed.exists_root (p i) (by
      exact degree_ne_of_natDegree_ne (n := 0) (by omega))
    obtain ⟨r, hr⟩ := dvd_iff_isRoot.2 hcr
    have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; rw [hr] at hi; simp at hi
    have hd : (p i).natDegree = 1 + r.natDegree := by
      rw [hr, natDegree_mul (X_sub_C_ne_zero c) hr0, natDegree_X_sub_C]
    have he := h0 i
    rw [hr, eval_mul, eval_sub, eval_X, eval_C] at he
    have hc0 : c ≠ 0 := by rintro rfl; simp at he
    have hre : r.eval 0 ≠ 0 := right_ne_zero_of_mul he
    have hs : ∀ b : ℂ[X], ∑ j, (Function.update p i b j).natDegree + (p i).natDegree = ∑ j, (p j).natDegree + b.natDegree := by
      intro b
      have e1 : ∑ j, (Function.update p i b j).natDegree = b.natDegree + ∑ j ∈ Finset.univ.erase i, (p j).natDegree := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [e1, ← Finset.add_sum_erase _ (fun j => (p j).natDegree) (Finset.mem_univ i)]; ring
    have f1 : FiniteDimensional ℂ (CommonKernel₃ a (Function.update p i r)) := ih _ (by have := hs r; omega) (fun j => by
      by_cases hj : j = i
      · subst hj; rwa [Function.update_self]
      · rw [Function.update_of_ne hj]; exact h0 j)
    have f2 : FiniteDimensional ℂ (CommonKernel₃ a (Function.update p i (X - C c))) := ih _ (by
      have := hs (X - C c); rw [natDegree_X_sub_C] at this; omega) (fun j => by
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; simpa using hc0
      · rw [Function.update_of_ne hj]; exact h0 j)
    refine fin_of _ (CommonKernel₃ a (Function.update p i r)) (CommonKernel₃ a (Function.update p i (X - C c))) (aeval (a i) (X - C c)) (fun v hv => ?_) (fun v hv hg => ?_)
    · rw [mem_commonKernel_iff₂] at hv ⊢
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, ← Module.End.mul_apply, ← map_mul, mul_comm, ← hr]; exact hv j
      · rw [Function.update_of_ne hj, ← Module.End.mul_apply, (comm2 (hc j i) _ _).eq, Module.End.mul_apply, hv j, map_zero]
    · rw [mem_commonKernel_iff₂] at hv ⊢
      intro j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact hg
      · rw [Function.update_of_ne hj]; exact hv j

end GeneralLinearForms.Proofs₂.AdmissibilityFiniteDimension
