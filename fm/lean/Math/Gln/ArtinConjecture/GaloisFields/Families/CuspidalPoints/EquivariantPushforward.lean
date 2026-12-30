import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.DegreeTransferCentralNorm
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.CuspidalSystemForm
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def IntertwinesOnSubmodule (G : Submodule K V) (F : G →ₗ[K] W) (T : Module.End K V) (T' : Module.End K W) : Prop :=
  ∀ x : G, ∃ h : T x.1 ∈ G, F ⟨T x.1, h⟩ = T' (F x)

variable {G : Submodule K V} {F : G →ₗ[K] W} {T U : Module.End K V} {T' U' : Module.End K W}

theorem IntertwinesOnSubmodule.mem (h : IntertwinesOnSubmodule G F T T') : ∀ x ∈ G, T x ∈ G := fun x hx => (h ⟨x, hx⟩).1

theorem IntertwinesOnSubmodule.one : IntertwinesOnSubmodule G F 1 1 := fun x => ⟨x.2, rfl⟩

theorem IntertwinesOnSubmodule.smul (h : IntertwinesOnSubmodule G F T T') (a : K) : IntertwinesOnSubmodule G F (a • T) (a • T') := fun x => by
  obtain ⟨h1, e⟩ := h x
  refine ⟨G.smul_mem a h1, ?_⟩
  show _ = a • T' (F x)
  rw [← e, ← map_smul]
  rfl

theorem IntertwinesOnSubmodule.sub (h : IntertwinesOnSubmodule G F T T') (h' : IntertwinesOnSubmodule G F U U') : IntertwinesOnSubmodule G F (T - U) (T' - U') := fun x => by
  obtain ⟨h1, e⟩ := h x
  obtain ⟨h2, e'⟩ := h' x
  refine ⟨G.sub_mem h1 h2, ?_⟩
  show _ = T' (F x) - U' (F x)
  rw [← e, ← e', ← map_sub]
  rfl

theorem IntertwinesOnSubmodule.aeval (h : IntertwinesOnSubmodule G F T T') (P : K[X]) : IntertwinesOnSubmodule G F (aeval T P) (aeval T' P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x
    obtain ⟨h1, e⟩ := hp x
    obtain ⟨h2, e'⟩ := hq x
    refine ⟨by rw [map_add]; exact G.add_mem h1 h2, ?_⟩
    refine Eq.trans (congrArg F (show _ = (⟨_, h1⟩ : G) + ⟨_, h2⟩ from Subtype.ext (by simp))) ?_
    rw [map_add, e, e', map_add, LinearMap.add_apply]
  | monomial m a =>
    intro x
    induction m with
    | zero =>
      refine ⟨by simpa using G.smul_mem a x.2, ?_⟩
      simp only [monomial_zero_left, aeval_C, Module.algebraMap_end_apply]
      rw [← map_smul]
      rfl
    | succ m ih =>
      obtain ⟨h1, e⟩ := ih
      obtain ⟨h2, e'⟩ := h ⟨_, h1⟩
      have hs : Polynomial.monomial (m + 1) a = Polynomial.X * Polynomial.monomial m a := (X_mul_monomial m a).symm
      refine ⟨by rw [hs, map_mul, aeval_X]; exact h2, ?_⟩
      simp only [hs, map_mul, aeval_X, Module.End.mul_apply]
      rw [← e]; exact e'

theorem exists_poly (p : K → Prop) {y : V} (hy : y ∈ ⨆ a : {a : K // p a}, T.maxGenEigenspace a.1) :
    ∃ s : Multiset K, (∀ a ∈ s, p a) ∧ Polynomial.aeval T (s.map fun a => X - C a).prod y = 0 := by
  induction hy using Submodule.iSup_induction' with
  | mem a x hx =>
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hx
    refine ⟨Multiset.replicate k a.1, fun b hb => by rw [Multiset.eq_of_mem_replicate hb]; exact a.2, ?_⟩
    rw [Multiset.map_replicate, Multiset.prod_replicate, map_pow, map_sub, aeval_X, aeval_C]
    rw [Algebra.algebraMap_eq_smul_one]
    exact hk
  | zero => exact ⟨0, fun a ha => absurd ha (Multiset.notMem_zero a), map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, e⟩ := hx
    obtain ⟨t, ht, e'⟩ := hy
    refine ⟨s + t, fun a ha => (Multiset.mem_add.1 ha).elim (hs a) (ht a), ?_⟩
    have e1 : Polynomial.aeval T ((s + t).map fun a => X - C a).prod x = 0 := by
      rw [Multiset.map_add, Multiset.prod_add, mul_comm, map_mul, Module.End.mul_apply, e, map_zero]
    have e2 : Polynomial.aeval T ((s + t).map fun a => X - C a).prod y = 0 := by
      rw [Multiset.map_add, Multiset.prod_add, map_mul, Module.End.mul_apply, e', map_zero]
    rw [map_add, e1, e2, add_zero]

theorem mem_of_poly (p : K → Prop) (T : Module.End K V) (s : Finset K) (hs : ∀ a ∈ s, p a) (m : K → ℕ) :
    LinearMap.ker (Polynomial.aeval T (∏ a ∈ s, (X - C a) ^ m a)) ≤ ⨆ a : {a : K // p a}, T.maxGenEigenspace a.1 := by
  induction s using Finset.induction_on with
  | empty => simp [Module.End.one_eq_id]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime T
      (IsCoprime.prod_right fun b hb => (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.2 fun h : a = b => ha (h ▸ hb)).isUnit).pow)]
    refine sup_le (le_trans (fun x hx => ?_) (le_iSup _ (⟨a, hs a (Finset.mem_insert_self a s)⟩ : {a : K // p a})))
      (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))
    rw [LinearMap.mem_ker, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at hx
    exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨_, hx⟩

theorem push (h : IntertwinesOnSubmodule G F T T') (p : K → Prop) {x : G} (hx : x.1 ∈ ⨆ a : {a : K // p a}, T.maxGenEigenspace a.1) :
    F x ∈ ⨆ a : {a : K // p a}, T'.maxGenEigenspace a.1 := by
  obtain ⟨s, hs, e⟩ := exists_poly p hx
  refine mem_of_poly p T' s.toFinset (fun a ha => hs a (Multiset.mem_toFinset.1 ha)) (fun a => s.count a) ?_
  rw [← Finset.prod_multiset_map_count, LinearMap.mem_ker]
  obtain ⟨h1, e1⟩ := h.aeval (s.map fun a => X - C a).prod x
  rw [← e1, show (⟨_, h1⟩ : G) = 0 from Subtype.ext e, map_zero]

theorem push_one (h : IntertwinesOnSubmodule G F T T') (a : K) {x : G} (hx : x.1 ∈ T.maxGenEigenspace a) :
    F x ∈ T'.maxGenEigenspace a := by
  have h' := push h (fun b => b = a) (x := x)
    (le_iSup (fun b : {b : K // b = a} => T.maxGenEigenspace b.1) ⟨a, rfl⟩ hx)
  exact (iSup_le (fun b => by rw [b.2]) : (⨆ b : {b : K // b = a}, T'.maxGenEigenspace b.1) ≤ _) h'

end ArtinGaloisProofs.CuspidalSystemForm
