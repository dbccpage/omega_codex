import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Algebraic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Periods
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Tate

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Continuation
open Matrix Family Family.Varieties
open scoped Matrix.Norms.Elementwise

variable {g N l : ℕ} [Fact l.Prime] {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {β₀ : Quarter g} {σ : ℂ ≃+* ℂ}
  {U : GL (Fin (g + g)) ℤ} {m : Fin (g + g) → ℤ}

def torsionRatio (Ω : Matrix (Fin g) (Fin g) ℂ) (β₀ : Quarter g) (N : ℕ) (m : Fin (g + g) → ℤ) (β : Quarter g) : ℂ :=
  torsionPoint Ω N m β / null Ω β₀

theorem torsionRatio_mem {K M : Type} [Field K] [CharZero K] [Algebra K ℂ] [TopologicalSpace M] {p : M → ℂ}
    {τ : M → Matrix (Fin g) (Fin g) ℂ} {v : M → Quarter g → ℂ} (hτ : IsHolomorphic p τ) (h1 : ∀ x, v x β₀ = 1)
    (h : ∀ x, τ x ∈ periodSet (v x)) (hv : ∀ x β, v x β ∈ closureAt K (p x)) (N m β) :
    (fun x => torsionRatio (τ x) β₀ N m β) ∈ algebraicFunctions K p := by
  refine ⟨?_, fun x => ?_⟩
  · choose F e an using exists_analytic_coord (g := g)
    simp only [torsionRatio, torsionPoint, null, e _ _ _ (h _).1]
    exact hτ.comp fun x => (an _ β _ (h x).1).fun_div (an 0 β₀ _ (h x).1)
      (e 0 β₀ _ (h x).1 ▸ null_ne_zero_of_mem (h1 x) (h x))
  have le : moduliField (τ x) ≤ (closureAt K (p x)).restrictScalars ℚ := IntermediateField.adjoin_le_iff.2 <| by
    intro c hc
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
    obtain hc | ⟨β, β', rfl⟩ := hc
    · exact mem_closureAt.2 (.of_pow (n := 32) (by norm_num) (by rw [hc.out]; exact isAlgebraic_one))
    · rw [null_div_null (h1 x) (h x)]
      exact div_mem (hv x β) (hv x β')
  obtain ⟨P, hP⟩ : IsAlgebraic (moduliField (τ x)) (torsionRatio (τ x) β₀ N m β) := by
    simpa using! isAlgebraic_coord (h x).1 (fun i => 8 * m i / N) 0 β β₀
  refine mem_closureAt_of_root (fun i => ?_) (Polynomial.mem_aroots.2 hP)
  rw [Polynomial.coeff_map]
  exact le (P.coeff i).2

variable (hU : Transforms U Ω' Ω) (hΩ : IsPeriodMatrix Ω) (h0 : null Ω β₀ ≠ 0)
include hU h0

theorem Transforms.exists_smul (h : ∀ β, σ (torsionRatio Ω β₀ N m β) = torsionRatio Ω' β₀ N m β) :
    ∃ c : ℂ, σ ∘ torsionPoint Ω N m = c • torsionPoint Ω N (U.val *ᵥ m) := by
  obtain ⟨c, hc⟩ := hU
  have e : torsionPoint Ω' N m = c • torsionPoint Ω N (U.val *ᵥ m) := by
    rw [torsionPoint, hc, torsionPoint]
    congr 2 with i
    simp [mulVec, dotProduct, Finset.mul_sum, Finset.sum_div, ← mul_div_assoc, mul_left_comm]
  refine ⟨c / null Ω' β₀ * σ (null Ω β₀), funext fun β => ?_⟩
  simp only [torsionRatio, map_div₀, div_eq_iff ((_root_.map_ne_zero σ).2 h0)] at h
  simp only [Function.comp, h, e, Pi.smul_apply, smul_eq_mul]
  ring

include hΩ

theorem Transforms.isTateMatrix (hl : l ≠ 2) (h : ∀ N m β, σ (torsionRatio Ω β₀ N m β) = torsionRatio Ω' β₀ N m β) :
    IsTateMatrix σ Ω Ω (U.val.map (Int.cast : ℤ → ℤ_[l])) := fun a m m' e => by
  obtain ⟨c, hc⟩ := hU.exists_smul h0 (h (l ^ a) m)
  obtain ⟨d, hd⟩ := (torsionPoint_eq_smul_iff (N := l ^ a) hΩ ((Fact.out : l.Prime).odd_of_ne_two hl).pow
    (U.val *ᵥ m) m').2 fun i => by simpa [mulVec, dotProduct] using (congrFun e i).symm
  exact ⟨c * d, by rw [hc, hd, mul_smul]⟩

theorem Transforms.map_toZModPow (hl : l ≠ 2) {γ} (hγ : IsTateMatrix (l := l) σ Ω Ω γ) {a : ℕ}
    (h : ∀ j β, σ (torsionRatio Ω β₀ (l ^ a) (Pi.single j 1) β) = torsionRatio Ω' β₀ (l ^ a) (Pi.single j 1) β) :
    γ.map (PadicInt.toZModPow a) = U.val.map Int.cast := by
  ext i j
  choose m hm using fun i => ZMod.intCast_surjective (PadicInt.toZModPow a (γ i j))
  obtain ⟨c, hc⟩ := hU.exists_smul h0 (h j)
  obtain ⟨d, hd⟩ := hγ a (Pi.single j 1) m (by ext; simp [hm, mulVec, dotProduct, Pi.single_apply])
  have d0 : d ≠ 0 := fun k => (coord_ne_zero hΩ _ : torsionPoint Ω (l ^ a) (Pi.single j 1) ≠ 0)
    (funext fun β => by simpa [k, torsionPoint] using congrFun hd β)
  rw [hd, ← eq_inv_smul_iff₀ d0, smul_smul] at hc
  simpa [hm] using (torsionPoint_eq_smul_iff hΩ ((Fact.out : l.Prime).odd_of_ne_two hl).pow _ _).1 ⟨_, hc⟩ i

end MainClauses.AnabelianReciprocity.ProP.Index.Continuation
