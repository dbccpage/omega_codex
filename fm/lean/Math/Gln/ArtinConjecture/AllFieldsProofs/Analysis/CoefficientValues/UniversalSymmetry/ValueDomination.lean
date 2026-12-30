import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.DiracDefs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.HolderDomination
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [HasQuad K]
  {F : Model 𝔈 K} {P : Par N}

theorem val_under {h a : ℕ} (H : P.Holds F h a) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N),
      Under (HolderFunctions F h a) c (valueSideFunction P F h (P.coef f ω) ω.w) ∧ Under (HolderFunctions F h a) c (valueSideFunction P F h (P.hi ω.w) ω.w) := by
  refine ⟨1, zero_le_one, ?_⟩
  have key : ∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N), Under (HolderFunctions F h a) 1 (valueSideFunction P F h (P.coef f ω) ω.w) := by
    intro f ω
    have mem : ∀ k, valueSideFunction P F h (P.coef f ω) ω.w k ∈ C.Rec.padicComplexIntegers₄ p := fun k => by
      have := H (.single k 1) 0 (fun g hg => by
        obtain ⟨u, hu⟩ := Overconvergence.base_int hg
        rw [Finsupp.sum_single_index (by simp), Int.cast_one, one_mul, mul_zero, pow_zero, ← hu]
        exact (u k).2.2) f ω
      show ‖valueSideFunction P F h (P.coef f ω) ω.w k‖ ≤ 1
      simpa [valueSideFunction] using this
    refine holder_under (Ω := fun k => ⟨_, mem k⟩) fun d e he => ?_
    obtain ⟨c, hc⟩ : ∃ c : C.Rec.padicComplexIntegers₄ p, (d.sum fun k n => (n : C.Rec.padicComplexIntegers₄ p) * ⟨_, mem k⟩ : C.Rec.padicComplexIntegers₄ p).1 = (p : ℂ_[p]) ^ e * c.1 := by
      have le : ‖(d.sum fun k n => (n : C.Rec.padicComplexIntegers₄ p) * ⟨_, mem k⟩ : C.Rec.padicComplexIntegers₄ p).1‖ ≤ (p : ℝ)⁻¹ ^ e := by
        simpa [Finsupp.sum, valueSideFunction] using H d e he f ω
      have hp : (p : ℂ_[p]) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      refine ⟨⟨_ / (p : ℂ_[p]) ^ e, ?_⟩, (mul_div_cancel₀ _ hp).symm⟩
      show ‖_ / (p : ℂ_[p]) ^ e‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.2 hp), norm_prime_pow_padicComplex]
      exact le
    exact ⟨c, Subtype.ext (by simpa using hc)⟩
  refine fun f ω => ⟨key f ω, ?_⟩
  have e : P.coef (.of _ _ (top P.s P.𝒱)) (Circ.InIdentityComponent.one.om ω.le) = P.hi (K := K) (N := N) ω.w := by
    funext x
    rw [Par.coef, Par.hi, Par.cut]
    split_ifs with m
    · rw [Crit.of_top Overconvergence.two_lt, AffinoidPoint.mul_w, AffinoidPoint.mul_y _ (iwahori_le_monoid m)]; simp only [Circ.InIdentityComponent.om, mul_one]
    · simp only [zero_mul]
  have := key (.of _ _ (top P.s P.𝒱)) (Circ.InIdentityComponent.one.om ω.le)
  rwa [e] at this

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
