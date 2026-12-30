import Gln.ForMathlib.WittJet.Ball
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittVector Matrix Valuation

attribute [local instance] gradedMonoid_weightLE

noncomputable section

namespace WittJet

variable {p : ℕ} [Fact p.Prime] {K S T ι κ μ : Type} [Field K] [CommRing S] [CommRing T] [Fintype κ]
  {n : ℕ} (x : ι → WittVector p S) (ν : Matrix ι κ (WittVector p S))

section Algebra

variable {R : Type} [CommRing R] [Algebra R S] {Q : JetRing R fun _ : ι ↦ n}

def frameExpansion : JetRing R (fun _ : ι ↦ n) →ₐ[R] JetRing S fun _ : κ ↦ n :=
  pullback _ _ fun l ↦ C (x l) + ∑ k, C (ν l k) * X k

theorem frameExpansion_eq_eval (Q : JetRing R fun _ : ι ↦ n) : frameExpansion x ν Q =
    eval R _ (fun l ↦ (x l).map C + ∑ k, (ν l k).map C * genericWittPoint p S _ k) Q := by
  simp [frameExpansion, pullback]

theorem frameExpansion_one [Fintype ι] [DecidableEq ι] :
    frameExpansion x 1 Q = translate _ x Q := by
  simp [frameExpansion, translate, Matrix.one_apply, apply_ite C]

variable [Algebra R T] [Algebra S T] [IsScalarTower R S T]

local notation "φ" => WittVector.map (algebraMap S T)

theorem eval_frameExpansion (z : κ → WittVector p T) :
    eval S _ z (frameExpansion x ν Q) = eval R _ (φ ∘ x + ν.map φ *ᵥ z) Q := by
  simp [frameExpansion, eval_pullback, Pi.add_def, mulVec, dotProduct]

theorem frameExpansion_frameExpansion [Fintype μ] (y : κ → WittVector p T)
    (ξ : Matrix κ μ (WittVector p T)) :
    frameExpansion y ξ (frameExpansion x ν Q) = frameExpansion (φ ∘ x + ν.map φ *ᵥ y)
    (ν.map φ * ξ) Q := by
  rw [frameExpansion_eq_eval, eval_frameExpansion, frameExpansion_eq_eval]
  congr! with l
  simp [mulVec, dotProduct, Matrix.mul_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul, add_assoc, mul_assoc, Finset.sum_comm (γ := κ)]
  rfl

variable {x ν}

theorem frameExpansion_mem {M : Type*} [AddCommMonoid M] [PartialOrder M]
    {ℬ : M → Submodule R (JetRing S fun _ : κ ↦ n)} [SetLike.GradedMonoid ℬ] (mono : Monotone ℬ)
    {ω : ι → M} {c : M} (hx : ∀ l, ((x l).map C).IsIsobaricBelow ℬ n (ω l))
    (hν : ∀ l k, ((ν l k).map C * genericWittPoint p S _ k).IsIsobaricBelow ℬ n (ω l))
    (hQ : Q ∈ weightLE R (coordWeight p _ ω) c) : frameExpansion x ν Q ∈ ℬ c :=
  frameExpansion_eq_eval x ν Q ▸ eval_mem_of_isIsobaricBelow mono
    (fun l ↦ (hx l).add (.sum fun k _ ↦ hν l k)) hQ

theorem frameExpansion_mem_weightLE {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedCancelAddMonoid M] {ω : ι → M} {ω' : κ → M} {c : M} (hx : ∀ l, x l ≠ 0 → 0 ≤ ω l)
    (hν : ∀ l k, ν l k ≠ 0 → ω' k ≤ ω l) (hQ : Q ∈ weightLE R (coordWeight p _ ω) c) :
    frameExpansion x ν Q ∈ weightLE S (coordWeight p _ ω') c := by
  have term {l a α} (le : a ≠ 0 → α.weight ω' ≤ ω l) :
      monomial α a ∈ weightLE (WittVector p S) ω' (ω l) :=
    (monomial_mem_restrictSupport _).2 (or_iff_not_imp_right.2 le)
  refine pullback_mem_weightLE (fun l ↦ add_mem (term (hx l)) (sum_mem fun k _ ↦ ?_)) hQ
  rw [C_mul_X_eq_monomial]
  exact term (by simpa [Finsupp.weight_single] using hν l k)

theorem frameExpansion_mem_totalWeightLE {e : ℕ} (hQ : Q ∈ totalWeightLE p R _ e) :
    frameExpansion x ν Q ∈ totalWeightLE p S _ e :=
  frameExpansion_mem_weightLE (by simp) (by simp) hQ

end Algebra

omit [Fact p.Prime] in
theorem coordWeight_prodMk {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (ω : ι → M) (ω' : ι → N)
    (I : WittIndex (fun _ : ι ↦ n) →₀ ℕ) : I.weight (coordWeight p _ fun l ↦ (ω l, ω' l)) =
      (I.weight (coordWeight p _ ω), I.weight (coordWeight p _ ω')) :=
  Prod.ext (coordWeight_map (.fst M N) _ I).symm (coordWeight_map (.snd M N) _ I).symm

variable {x ν} [Algebra K S] {v : Valuation S NNReal} [v.IsTrivialOn K] {e : ι → ℝ} {w' : κ → ℝ}
  {c : ℝ} {F : JetRing S fun _ : ι ↦ n}

theorem coeff_frameExpansion_mem_ball {Q : JetRing K fun _ : ι ↦ n}
    (hQ : Q ∈ weightLE K (coordWeight p _ e) c)
    (hx : ∀ l, v.WittSizeLE K n (e l) (x l)) (hν : ∀ l k, v.WittSizeLE K n (e l + w' k) (ν l k))
    (I) : (frameExpansion x ν Q).coeff I ∈ v.ball K (c + I.weight (coordWeight p _ w')) := by
  refine mem_ball_polydiscNorm.1 (frameExpansion_mem ball_mono (fun l ↦ (hx l).map_C) ?_ hQ) I
  exact fun l k ↦ by simpa using (hν l k).map_C.mul (wittSizeLE_genericWittPoint (w := w') k)

theorem coeff_frameExpansion_mem {M : Type} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {𝒜 : M → Submodule K S} [SetLike.GradedMonoid 𝒜] (mono : Monotone 𝒜)
    {c : M} (hc : 0 ≤ c) {Q : JetRing K fun _ : ι ↦ n} {k : ℕ} (hQ : Q ∈ totalWeightLE p K _ k)
    (hx : ∀ l, (x l).IsIsobaricBelow 𝒜 n c) (hν : ∀ l k, (ν l k).IsIsobaricBelow 𝒜 n c) (I) :
    (frameExpansion x ν Q).coeff I ∈ 𝒜 (k • c) := by
  classical
  let ℬ (c) := coeffsIn (WittIndex fun _ : κ ↦ n) (𝒜 c)
  have : SetLike.GradedMonoid ℬ :=
    { one_mem := one_coeffsIn.2 (SetLike.one_mem_graded 𝒜)
      mul_mem _ _ f g hf hg I :=
        coeff_mul f g I ▸ sum_mem fun _ _ ↦ SetLike.mul_mem_graded (hf _) (hg _) }
  have const {a : WittVector p S} (ha : a.IsIsobaricBelow 𝒜 n c) :
      (a.map C).IsIsobaricBelow ℬ n c := fun j hj ↦ C_mem_coeffsIn.2 (ha j hj)
  have generic (k) : (genericWittPoint p S _ k).IsIsobaricBelow ℬ n 0 :=
    isIsobaricBelow_genericWittPoint (by simp [ℬ, X, SetLike.one_mem_graded])
  exact frameExpansion_mem (ℬ := ℬ) (fun _ _ le _ hf I ↦ mono le (hf I)) (fun l ↦ const (hx l))
    (fun l k ↦ by simpa using (const (hν l k)).mul (generic k))
    (mem_weightLE_const_of_mem_totalWeightLE hc hQ) I

theorem coeff_frameExpansion_mem_ball_of_weight_le {M : Type} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedCancelAddMonoid M] {ω : ι → M} {ω' : κ → M} (x_le : ∀ l, x l ≠ 0 → ω l ≤ 0)
    (ν_le : ∀ l a, ν l a ≠ 0 → ω l ≤ ω' a) {k : ℕ} (hF : F ∈ totalWeightLE p S _ k) (hc : 0 ≤ c)
    (hx : ∀ l, v.WittSizeLE K n c (x l)) (hν : ∀ l a, v.WittSizeLE K n c (ν l a)) {r I}
    (small : ∀ J ∈ F.support,
      J.weight (coordWeight p _ ω) ≤ I.weight (coordWeight p _ ω') → F.coeff J ∈ v.ball K r) :
    (frameExpansion x ν F).coeff I ∈ v.ball K (r + k * c) := by
  rw [F.as_sum, map_sum, CompatibilityTheory.MvPolynomial.coeff_sum]
  refine sum_mem fun J hJ ↦ ?_
  let E := frameExpansion x ν (monomial J (1 : K))
  have term : frameExpansion x ν (monomial J (F.coeff J)) = C (F.coeff J) * E := by
    simp [E, frameExpansion_eq_eval, eval, aeval_monomial, -aeval_eq_bind₁]
  rw [term, CompatibilityTheory.MvPolynomial.coeff_C_mul]
  by_cases! occurs : I ∉ E.support
  · simp [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 occurs]
  have lighter : J.weight (coordWeight p _ ω) ≤ I.weight (coordWeight p _ ω') :=
    frameExpansion_mem_weightLE (M := Mᵒᵈ) x_le ν_le (monomial_mem_weightLE J _) occurs
  have cofactor_mem : E.coeff I ∈ v.ball K (k • c) := coeff_frameExpansion_mem ball_mono hc
    (weightLE_mono (hF hJ) (monomial_mem_weightLE J _)) hx hν I
  exact nsmul_eq_mul k c ▸ mul_mem_ball (small J hJ lighter) cofactor_mem

end WittJet
