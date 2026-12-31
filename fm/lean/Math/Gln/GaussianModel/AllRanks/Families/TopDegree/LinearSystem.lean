import Gln.GaussianModel.AllRanks.Families.TopDegree.GenericFibreDimensions
import Gln.GaussianModel.AllRanks.Families.TopDegree.RationalPoints
import Gln.GaussianModel.AllRanks.Families.TopDegree.GenericScalars

noncomputable section

namespace Grand.ParametrisedFamilies

open Finset Toric

variable {k E R M σ : Type} [Field k] [AddCommGroup E] {𝒜 : ToricAlg E} [Algebra k 𝒜.A] [Ring R] [AddCommGroup M] [Module R M] [Module 𝒜.A M]
  [SMulCommClass 𝒜.A R M] [Fintype σ] {N : (Val E → ℝ) → Submodule R M} {u : σ → E} {l : σ → kˣ} {f : (σ → ℤ) →₀ M} {a : (σ → ℤ) →₀ 𝒜.A}
  {Λ Λ' : Val (E × (σ → ℤ)) → ℝ} {D Δ : Val E → ℝ}

variable (𝒜) in
def char (u : σ → E) (l : σ → kˣ) (m : σ → ℤ) : 𝒜.A := mono l m • 𝒜.unit (∑ j, m j • u j)

theorem char_add (m n) : char 𝒜 u l (m + n) = char 𝒜 u l m * char 𝒜 u l n := by
  simp [char, mono, zpow_add₀, prod_mul_distrib, add_smul, sum_add_distrib, AddChar.map_add_eq_mul, smul_smul, mul_comm]

theorem commute_char (m) (b : 𝒜.A) : Commute (char 𝒜 u l m) b := (𝒜.central ..).smul_left _

variable (𝒜 R M) in
def special (u : σ → E) (l : σ → kˣ) : ((σ → ℤ) →₀ M) →ₗ[R] M := Finsupp.lsum ℕ fun m => DistribSMul.toLinearMap R M (char 𝒜 u l m)

@[simp] theorem special_single (m) (x : M) : special R M 𝒜 u l (.single m x) = char 𝒜 u l m • x := Finsupp.lsum_single ..

theorem special_apply : special R M 𝒜 u l f = ∑ m ∈ f.support, char 𝒜 u l m • f m := rfl

theorem special_shift (n) : special R M 𝒜 u l (shift R M n f) = char 𝒜 u l n • special R M 𝒜 u l f := by
  induction f using Finsupp.induction_linear <;> simp_all [add_comm _ n, char_add, mul_smul]

theorem special_times : special R M 𝒜 u l (times R M a f) = special ℚ 𝒜.A 𝒜 u l a • special R M 𝒜 u l f := by
  have (x : 𝒜.A) (f) : special R M 𝒜 u l (x • f) = x • special R M 𝒜 u l f := by
    induction f using Finsupp.induction_linear <;> simp_all [smul_smul, (commute_char _ x).eq]
  rw [times_apply, map_sum, special_apply (f := a), sum_smul]
  exact sum_congr rfl fun m _ => by rw [this, special_shift, smul_smul, smul_eq_mul, (commute_char ..).eq]

variable (k 𝒜) in
structure Acts (N : (Val E → ℝ) → Submodule R M) : Prop where
  scalar (c : k) : algebraMap k 𝒜.A c ∈ 𝒜.sec 0
  mem {P Q D : Val E → ℝ} {a : 𝒜.A} {x : M} : a ∈ 𝒜.sec P → x ∈ N Q → (∀ G, P G + Q G ≤ D G) → a • x ∈ N D
  exact : ExactFrom N 0

namespace Acts

variable (h : Acts k 𝒜 N)
include h

omit [SMulCommClass 𝒜.A R M] in
theorem smul_mem (c : k) {x} (m : x ∈ N D) : algebraMap k 𝒜.A c • x ∈ N D := h.mem (h.scalar c) m (by simp)

variable [Module ℚ E]

theorem special_mem (p : IsPolytope Λ) (m : f ∈ torus N Λ) : special R M 𝒜 u l f ∈ N (bar u Λ) := by
  refine torus_induction p m (by simp) (by simp +contextual [add_mem]) fun m D _ le x hx => ?_
  rw [special_single, char, Algebra.smul_def, mul_smul]
  exact h.smul_mem _ (h.mem (𝒜.unit_mem _) hx fun G => by rw [bar_apply, add_comm]; exact le G (G.comp (Fintype.linearCombination ℤ u).toAddMonoidHom))

omit [Fintype σ] in
theorem times_mem (p : IsPolytope Λ) (q : IsPolytope Λ') (ha : a ∈ torus 𝒜.sec Λ) (hf : f ∈ torus N Λ') : times R M a f ∈ torus N (Λ + Λ') := by
  refine torus_induction q hf (by simp) (by simp +contextual [add_mem]) fun n D d le x hx => ?_
  refine times_apply (R := R) a (.single n x) ▸ sum_mem fun m s => ?_
  have s := mem_shadow_of_ne ha (Finsupp.mem_support_iff.1 s)
  rw [shift_single, Finsupp.smul_single]
  exact h.exact.single_mem (p.add q) ((isPolytope_slice p s).add d) (fun G w => by simp only [Pi.add_apply, map_add]; linarith [le G w, slice_add_le p s G w])
    (h.mem (onSlice_of_mem (f := 𝒜.sec) s ▸ mem_torus.1 ha m) hx fun _ => le_rfl)

theorem grid_le [DecidableEq σ] [Infinite kˣ] (𝔤 : QuaternionForms.Gauge R) (d : IsPolytope D) (p : IsPolytope Λ) (le : left _ D ≤ Λ) {Z : Submodule R ((σ → ℤ) →₀ M)}
    {c} (low : ∀ l : σ → kˣ, c ≤ 𝔤 (N D) (Z.map (special R M 𝒜 u l))) (n : ℕ) : n ^ Fintype.card σ * c ≤ 𝔤 (torus N (Λ + cube u 0 n)) Z := by
  classical
  obtain ⟨T, rfl⟩ := Infinite.exists_subset_card_eq kˣ n
  let Φ := LinearMap.pi fun g : σ → T => special R M 𝒜 u fun j => (g j).1
  refine le_trans ?_ ((𝔤.mono (X := .pi .univ fun _ => N D) (Y := .pi .univ fun g : σ → T => Z.map (special R M 𝒜 u fun j => (g j).1)) ?_ ?_).trans
    (𝔤.map_le Φ ..))
  · simpa using card_nsmul_le_sum univ _ c fun (g : σ → T) _ => low fun j => (g j).1
  swap; · rintro _ ⟨f, m, rfl⟩ g -; exact ⟨f, m, rfl⟩
  rw [← Submodule.iSup_map_single]
  refine iSup_le fun g => ?_
  rintro _ ⟨x, hx, rfl⟩
  let q (j : σ) := Lagrange.basis T Units.val (g j)
  refine ⟨∑ m ∈ Fintype.piFinset fun _ => range (#T + 1), .single (fun j => m j)
    (algebraMap k 𝒜.A (∏ j, (q j).coeff (m j)) • 𝒜.unit (-∑ j, (m j : ℤ) • u j) • x), sum_mem fun m s => ?_, funext fun g' => ?_⟩
  · have ⟨a, b⟩ := slice_cube d u (a := 0) (b := #T) (m := fun j => m j) (mem_Icc.2 ⟨fun j => by simp, fun j => by simpa using Fintype.mem_piFinset.1 s j⟩)
    exact h.exact.single_mem (by fun_prop) (isPolytope_slice (by fun_prop) a) (fun G w => (slice_add_le (by fun_prop) a G w).trans (add_le_add (le _) le_rfl))
      (h.smul_mem _ (h.mem (𝒜.unit_mem _) hx fun G => by rw [b, map_neg, neg_add_eq_sub]))
  have : ∏ j, (q j).eval (g' j).1.1 = if g' = g then 1 else 0 := by
    split_ifs with e
    · exact prod_eq_one fun j _ => e ▸ Lagrange.eval_basis_self Units.val_injective.injOn (g j).2
    · obtain ⟨j, n⟩ := Function.ne_iff.1 e
      exact prod_eq_zero (mem_univ j) (Lagrange.eval_basis_of_ne (Subtype.coe_ne_coe.2 n.symm) (g' j).2)
  rw [prod_congr rfl fun j _ => Polynomial.eval_eq_sum_range' (n := #T + 1)
    (by rw [Lagrange.natDegree_basis Units.val_injective.injOn (g j).2]; omega) _, prod_univ_sum] at this
  refine Eq.trans ?_ ((congrArg (algebraMap k 𝒜.A · • x) this).trans (by by_cases e : g' = g <;> simp [e]))
  rw [LinearMap.pi_apply, map_sum, map_sum, sum_smul]
  refine sum_congr rfl fun m _ => ?_
  rw [special_single, smul_smul, smul_smul, mul_assoc, ← Algebra.smul_def, char, smul_mul_smul_comm, ← AddChar.map_add_eq_mul, Algebra.algebraMap_eq_smul_one]
  simp [mono, prod_mul_distrib, mul_comm]

end Acts

end Grand.ParametrisedFamilies
