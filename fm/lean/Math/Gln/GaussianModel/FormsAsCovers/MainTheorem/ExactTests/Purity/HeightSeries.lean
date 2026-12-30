import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.Patch

noncomputable section
namespace FormsAsCovers.Summit.Exact.Pure
open Filter Topology Finset FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Tests.Flat (Label)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename aeval supported)
variable {P Y ι : Type} {n m : ℕ} {z W D u : P → ℝ} {T : Sheaves P} {θ ξ : Tests.Poly P} {a b r : ℝ}

variable (T θ a) in
def Norms : Prop := T.NormLE (aeval T.log θ) a

theorem Norms.mul (h : Norms T θ a) (k : Norms T ξ b) : Norms T (θ * ξ) (a * b) := by rw [Norms, map_mul]; exact NormLE.mul h k

theorem Norms.add (h : Norms T θ a) (k : Norms T ξ b) : Norms T (θ + ξ) (a + b) := by rw [Norms, map_add]; exact NormLE.add h k

theorem Norms.mono (h : Norms T θ a) (le : a ≤ b) : Norms T θ b := NormLE.mono h le

theorem norms_C (c : ℝ) : Norms T (.C c) |c| := by rw [Norms, MvPolynomial.aeval_C]; exact normLE_const c

theorem Norms.smul (h : Norms T θ a) (c : ℝ) : Norms T (c • θ) (|c| * a) := MvPolynomial.smul_eq_C_mul θ c ▸ (norms_C c).mul h

theorem Norms.pow (h : Norms T θ a) : ∀ k, Norms T (θ ^ k) (a ^ k)
  | 0 => by simpa using norms_C (T := T) 1
  | k + 1 => by simpa only [pow_succ] using (h.pow k).mul h

theorem norms_sum {s : Finset ι} {θ : ι → _} {a : ι → ℝ} (h : ∀ i ∈ s, Norms T (θ i) (a i)) : Norms T (∑ i ∈ s, θ i) (∑ i ∈ s, a i) := by
  rw [← sum_attach, ← sum_attach s a]; exact sum_hom_rel (by simpa using norms_C (T := T) 0) fun i _ _ => (h i i.2).add

theorem norms_X (p : 0 < r) (d : T.Dom r u) : Norms T (X u) (r * T.price 1) := fun _ _ _ q t => (isTest_of_dom q t p d).of_le (mul_assoc ..).ge

theorem exists_norms {Q : MvPolynomial Bool ℝ} (h : Q.IsHomogeneous m) : ∃ B ≥ 0, ∀ {T : Sheaves P} {ξ a}, (∀ b, Norms T (X (ξ b)) a) → Norms T (rename ξ Q) (B * a ^ m) := by
  refine ⟨∑ d ∈ Q.support, |Q.coeff d|, by positivity, fun {T ξ a} k => ?_⟩
  rw [sum_mul, MvPolynomial.rename_eq_aeval, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine norms_sum fun d i => (norms_C _).mul ?_
  rw [Fintype.prod_bool, ← show d true + d false = m by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h (MvPolynomial.mem_support_iff.1 i), pow_add]
  exact ((k _).pow _).mul ((k _).pow _)

variable [Divisors P]

variable (n m z W D) in
structure Series (π : Patches P) (ρ : P → P) where
  ι : Type
  [finite : Fintype ι]
  φ : ι → Label n → ℝ
  Q : ι → MvPolynomial Bool ℝ
  ω : ℕ → Label n → ℝ
  g : ℕ → P → Label n
  ξ : ℕ → Bool → P → ℝ
  H : P → ℝ
  q : ℕ
  wide (i) : Wide z W (π.e i) (g i)
  convex : IsConvex H
  degree (d) : (Q d).IsHomogeneous m
  weight (i) : π.w i = ω i ∘ g i
  mild (i) : IsMild (ω i) ∧ ∀ d, IsMild (ω i * φ d) ∧ ∀ y, |φ d y| ≤ 1
  sub (i) : π.G i ≤ π.e i
  height (i) : IsHeight z W (π.G i) (g i) (π.Θ i) fun y => ∑ d, φ d y • rename (ξ i) (Q d)
  free (i b) : ξ i b ∘ ρ = ξ i b
  fibre : (whole P).Dominates ((1 : ℝ) • H) z
  first (i : ℕ) (d) : (whole P).Dominates ((i + 2 : ℝ) ^ q • H) ((ω i * φ d) ∘ g i * (D ⊓ π.e i))
  slot (i : ℕ) (b) : (whole P).Dominates ((i + 2 : ℝ) ^ q • H) (ξ i b)

attribute [instance] Series.finite

theorem div_of_dominates {H} (h : (whole P).Dominates H u) : u ∈ (whole P).Div := by
  convert Submodule.smul_mem _ (2⁻¹ : ℝ) (sub_mem (Space.mem_div h.1) (Space.mem_div h.2)) using 1; module

namespace Series
variable {π : Patches P} {ρ : P → P} (s : Series n m z W D π ρ)

def term (i : ℕ) : Tests.Poly P := ∑ d, X ((s.ω i * s.φ d) ∘ s.g i * (D ⊓ π.e i)) * rename (s.ξ i) (s.Q d)

def upto (I : ℕ) : Tests.Poly P := ∑ i ∈ range I, π.c i • s.term i

theorem homogeneous (I) : (s.upto I).IsHomogeneous (m + 1) := .sum _ _ _ fun _ _ => (MvPolynomial.homogeneousSubmodule ..).smul_mem _ <|
  MvPolynomial.IsHomogeneous.sum _ _ _ fun d _ => add_comm 1 m ▸ (MvPolynomial.isHomogeneous_X ..).mul (s.degree d).rename_isHomogeneous

theorem mem (I) : s.upto I ∈ supported ℝ (whole P).Div.carrier := sum_mem fun i _ => Subalgebra.smul_mem _ (sum_mem fun d _ =>
  mul_mem (MvPolynomial.X_mem_supported.2 (div_of_dominates (s.first i d))) <| MvPolynomial.mem_supported.2 fun _ x => by
    classical
    obtain ⟨b, -, rfl⟩ := MvPolynomial.mem_vars_rename _ _ x; exact div_of_dominates (s.slot i b)) _

theorem exists_norms : ∃ B ≥ 0, ∀ {T : Sheaves P} {i a}, 0 ≤ a → (∀ b, Norms T (X (s.ξ i b)) a) → (∀ y, Norms T (∑ d, s.φ d y • rename (s.ξ i) (s.Q d)) (B * a ^ m)) ∧
    ((∀ d, Norms T (X ((s.ω i * s.φ d) ∘ s.g i * (D ⊓ π.e i))) a) → Norms T (s.term i) (B * a ^ (m + 1))) := by
  choose B pB h using fun d => Pure.exists_norms (P := P) (s.degree d)
  refine ⟨∑ d, B d, sum_nonneg fun d _ => pB d, fun {T i a} pa k => ?_⟩
  simp only [sum_mul]
  exact ⟨fun y => norms_sum fun d _ => ((h d k).smul _).mono (mul_le_of_le_one_left (mul_nonneg (pB d) (by positivity)) (((s.mild i).2 d).2 y)),
    fun x => norms_sum fun d _ => ((x d).mul (h d k)).mono (le_of_eq (by ring))⟩

end Series
end FormsAsCovers.Summit.Exact.Pure
