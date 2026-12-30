import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.FunctionModule

namespace PadicSections
namespace G

variable {G : Type} [Group G] (N : Subgroup G) [N.Normal] (r : ℕ)

theorem conjCharFunction_conj (be : G → ZMod r) (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y)
    (x : G) (hx : x ∈ N) (c : G) :
    conjCharFunction N r be (c * x * c⁻¹) = (c : G ⧸ N) • conjCharFunction N r be x := by
  apply ZModValuedFunctions.ext'
  intro ga
  induction ga using QuotientGroup.induction_on with
  | H g =>
    rw [ZModValuedFunctions.smul_ev, ← QuotientGroup.mk_mul,
      conjCharFunction_ev_rep N r be hbe _ (‹N.Normal›.conj_mem x hx c), conjCharFunction_ev_rep N r be hbe _ hx]
    congr 1
    group

theorem conjCharFunction_mul (be : G → ZMod r) (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y)
    (x y : G) (hx : x ∈ N) (hy : y ∈ N) :
    conjCharFunction N r be (x * y) = conjCharFunction N r be x + conjCharFunction N r be y := by
  apply ZModValuedFunctions.ext'
  intro ga
  rw [ZModValuedFunctions.add_ev, conjCharFunction_ev, conjCharFunction_ev, conjCharFunction_ev]
  have e : ga.out * (x * y) * ga.out⁻¹ = (ga.out * x * ga.out⁻¹) * (ga.out * y * ga.out⁻¹) := by
    group
  rw [e, hbe _ (‹N.Normal›.conj_mem x hx _) _ (‹N.Normal›.conj_mem y hy _)]

theorem conjCharFunction_pow (be : G → ZMod r) (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y)
    (x : G) (hx : x ∈ N) (k : ℕ) :
    conjCharFunction N r be (x ^ k) = (k : ZMod r) • conjCharFunction N r be x := by
  induction k with
  | zero =>
    have h0 : be 1 = 0 := by
      have := hbe 1 N.one_mem 1 N.one_mem
      simpa using this
    rw [pow_zero, Nat.cast_zero, zero_smul]
    apply ZModValuedFunctions.ext'; intro ga
    rw [conjCharFunction_ev, ZModValuedFunctions.zero_ev]
    simp [h0]
  | succ k ih =>
    rw [pow_succ, conjCharFunction_mul N r be hbe _ _ (N.pow_mem hx k) hx, ih]
    push_cast
    rw [add_smul, one_smul]

theorem conjCharFunction_free (be : G → ZMod r) (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y)
    (x₀ : G) (hx : x₀ ∈ N) (h0 : be x₀ ≠ 0) (hoff : ∀ g : G, g ∉ N → be (g * x₀ * g⁻¹) = 0)
    (c : G ⧸ N) (hc : c • conjCharFunction N r be x₀ = conjCharFunction N r be x₀) : c = 1 := by
  induction c using QuotientGroup.induction_on with
  | H g =>
    by_contra hne
    have hg : g ∉ N := fun h => hne ((QuotientGroup.eq_one_iff g).2 h)
    have := congrArg (fun f => ZModValuedFunctions.ev f (1 : G ⧸ N)) hc
    simp only [ZModValuedFunctions.smul_ev, one_mul] at this
    rw [conjCharFunction_ev_rep N r be hbe _ hx, ← QuotientGroup.mk_one, conjCharFunction_ev_rep N r be hbe _ hx] at this
    simp only [one_mul, inv_one, mul_one] at this
    exact h0 (this ▸ hoff g hg)

theorem conjCharFunction_free_smul {Q A : Type} [Group Q] [MulAction Q A] (v : A)
    (hv : ∀ c : Q, c • v = v → c = 1) (d : Q) : ∀ c : Q, c • (d • v) = d • v → c = 1 := by
  intro c hc
  have : (d⁻¹ * c * d) • v = v := by
    rw [mul_smul, mul_smul, hc, ← mul_smul, inv_mul_cancel, one_smul]
  have h := hv _ this
  have : c = d * (d⁻¹ * c * d) * d⁻¹ := by group
  rw [this, h]; group

end G
end PadicSections
