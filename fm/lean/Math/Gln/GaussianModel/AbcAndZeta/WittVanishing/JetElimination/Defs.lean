import Gln.ForMathlib.WittJet.Disc
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial Valuation
open scoped NNReal

noncomputable section

namespace WittJet

variable {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] {dep : ι → ℕ} {Q F : JetRing K dep}
  {γ θ y y' η η' : ℝ} {c : ℝ × ℝ}

variable (p Q γ θ c) in
def smallWherever : Submodule K (JetRing K dep) where
  carrier := {F | F ∈ (weightValuation p K dep).ball K c.1 ∧
    ∀ ⦃S : Type⦄ [CommRing S] [Algebra K S] ⦃v : Valuation S ℝ≥0⦄ [v.IsTrivialOn K]
    ⦃x : ι → WittVector p S⦄ ⦃σ ρ : ℝ≥0⦄, (∀ l, v.WittSizeLE K (dep l) σ (x l)) →
      Q ∈ (v.wittDiscNorm x fun _ ↦ ρ).ball K (γ * σ - θ * ρ) →
        F ∈ (v.wittDiscNorm x fun _ ↦ ρ).ball K (c.1 * σ - c.2 * ρ)}
  zero_mem' := by simp
  add_mem' := by simp +contextual [add_mem]
  smul_mem' := by simp +contextual [Submodule.smul_mem]

theorem self_mem_smallWherever {γ : ℕ} (hQ : Q ∈ totalWeightLE p K dep γ) :
    Q ∈ smallWherever p Q γ θ (γ, θ) :=
  ⟨mem_ball_weightValuation_natCast.2 hQ, fun _ _ _ _ _ _ _ _ _ ↦ id⟩

theorem mem_smallWherever_of_weight_le {d : ℕ} (hF : F ∈ totalWeightLE p K dep d) :
    F ∈ smallWherever p Q γ θ (d, 0) := by
  refine ⟨mem_ball_weightValuation_natCast.2 hF, fun _ _ _ _ _ _ σ ρ hx _ ↦ ?_⟩
  simpa using mem_ball_wittDiscNorm_of_mem_totalWeightLE σ.2 hx (fun _ ↦
    (neg_nonpos.2 ρ.2).trans σ.2) hF

instance : SetLike.GradedMonoid (smallWherever p Q γ θ) where
  one_mem := ⟨by simp [mem_ball], by simp [mem_ball]⟩
  mul_mem _ _ _ _ hF hG := by
    refine ⟨mul_mem_ball hF.1 hG.1, fun _ _ _ _ _ _ _ _ hx hQ ↦ ?_⟩
    simpa [add_mul, sub_add_sub_comm] using mul_mem_ball (hF.2 hx hQ) (hG.2 hx hQ)

theorem mem_smallWherever_of_pow_mem {n : ℕ} (hn : n ≠ 0)
    (hF : F ^ n ∈ smallWherever p Q γ θ (n • c)) :
    F ∈ smallWherever p Q γ θ c :=
  ⟨mem_ball_of_pow_mem hn (by simpa using hF.1), fun _ _ _ _ _ _ _ _ hx hQ ↦
    mem_ball_of_pow_mem hn (by simpa [mul_sub, mul_assoc] using hF.2 hx hQ)⟩

theorem hasseDeriv_mem_smallWherever (hF : F ∈ smallWherever p Q γ θ (y, η)) {I} (hy : y ≤ y')
    (hI : η' ≤ η - monomialWeight p I) : hasseDeriv p K I F ∈ smallWherever p Q γ θ (y', η') := by
  have weight_le : y - monomialWeight p I ≤ y' := (sub_le_self _ (by positivity)).trans hy
  refine ⟨ball_mono weight_le (hasseDeriv_mem_ball_weightValuation hF.1 I),
    fun _ _ _ _ _ _ _ _ hx hQ ↦ ball_mono ?_ (hasseDeriv_mem_ball_wittDiscNorm (hF.2 hx hQ) I)⟩
  dsimp only
  grw [coordWeight_const, hI, hy]
  exact le_of_eq (by ring)

theorem smallWherever_anti (le : η' ≤ η) :
    smallWherever p Q γ θ (y, η) ≤ smallWherever p Q γ θ (y, η') :=
  fun _ hF ↦ by simpa using hasseDeriv_mem_smallWherever (I := 0) hF le_rfl (by simpa)

def eliminationDegree (r m N : ℕ) : ℕ := (r + 2) * ((r * m + 1) * N + 2) ^ (r * m + 2)

theorem le_eliminationDegree (r m N : ℕ) : N ≤ eliminationDegree r m N :=
  calc N ≤ (r * m + 1) * N + 2 := by nlinarith [(r * m * N).zero_le]
    _ ≤ ((r * m + 1) * N + 2) ^ (r * m + 2) := Nat.le_self_pow (by omega) _
    _ ≤ eliminationDegree r m N := Nat.le_mul_of_pos_left _ (by omega)

theorem eliminationDegree_le {r m N C : ℕ} (hr : r + 2 ≤ C) (hN : (r * m + 1) * N + 2 ≤ C) :
    eliminationDegree r m N ≤ C ^ (r * m + 3) := by
  rw [eliminationDegree, pow_succ' C]
  gcongr

end WittJet
