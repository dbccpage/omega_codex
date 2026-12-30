import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart02.StatementPart02
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part05
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part08
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part05
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.InvariantTensor
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part07

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Big
open Matrix Multiplicative AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck ProPGrothendieck.MonodromyTensorLemmas ProPGrothendieck.MonodromyTensorLemmas.D
open scoped MvPowerSeries.WithPiTopology Kronecker

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {W : GermWeightData p G}
  (X : FdAtEveryPrime p W)

def KeepsForm : Prop :=
  ∃ δ, IsPrimitiveVector δ ∧ K.IsSlotTensor X.ρ X.d ![true, true] δ ∧ ∀ e, ∃ a ≠ (0 : padicIntMvPowerSeries p X.h), ∃ b : padicIntMvPowerSeries p X.h,
    a • K.ac ![true, true] (X.J e) *ᵥ (X.σ e ∘ δ) = b • δ

section inner
variable {X} {e : G} {y : X.U.Q} (inner : X.α e = MulAut.conj y)
include inner

omit [IsTopologicalGroup G] in
theorem ringAut_inner : X.σ e = 1 := M.ringAction_eq_one_of_mem_ker_atEveryPrime X <| LinearEquiv.ext fun v => by
  obtain ⟨z, hz⟩ := X.ok.2.2.1 (ofAdd v)
  simpa [inner, hz] using ((X.ok.2.2.2.1 z).2 e).symm

theorem mulVec_wedge_inner (w) (hw : X.d ⬝ᵥ w = 0) :
    ((X.J e).1 ⊗ₖ (X.J e).1) *ᵥ K.wg X.ρ w = X.χ y⁻¹ • K.wg X.ρ w := by
  obtain ⟨f, hf, rfl⟩ := (X.z w).1 hw
  have cocycle := (X.j e hf).1
  have boundary := (X.ke e).1
  rw [ringAut_inner inner] at cocycle boundary
  replace boundary : (X.J e).1 *ᵥ X.ρ = X.ρ := boundary.trans (one_smul ..)
  replace cocycle : (X.J e).1 *ᵥ (f ∘ X.x) = X.χ y⁻¹ • (f ∘ X.x + f y • X.ρ) := cocycle.trans <| funext fun i => by
    simp [← map_inv, inner, X.hr, map_inv X.α, (IR.continuous_and_cocycle_of_mem_Zc₂ hf).2, IR.twistedCocycle_inv (IR.continuous_and_cocycle_of_mem_Zc₂ hf).2]
    ring
  rw [← K.wm_mulVec_eq_wg, mulVec_mulVec, K.kronecker_mul_wm, ← mulVec_mulVec, cocycle, boundary, mulVec_smul, mulVec_add, mulVec_smul,
    K.wm_mulVec_self, smul_zero, add_zero]

theorem mulVec_form_inner {δ} (form : K.IsSlotTensor X.ρ X.d ![true, true] δ) :
    K.ac ![true, true] (X.J e) *ᵥ (X.σ e ∘ δ) = X.χ (y⁻¹ ^ 2) • δ := by
  obtain ⟨q, ne, mem⟩ := form
  have slots := K.tn_mulVec_eq_prod_smul_tn_mulVec (a := fun j => bif ![true, true] j then X.ρ else X.d)
    (b := fun j => bif ![true, true] j then X.d else X.ρ) mem (M := fun _ => (X.J e).1 ⊗ₖ (X.J e).1) (N := fun _ => 1)
    (fun _ => X.χ y⁻¹) <| Fin.forall_fin_two.2 <| and_self_iff.2 fun w hw =>
      (mulVec_wedge_inner inner w hw).trans (congrArg _ (one_mulVec _).symm)
  rw [K.kroneckerFamily_one₂, one_mulVec, mulVec_smul, smul_comm _ q, Fin.prod_const, ← map_pow] at slots
  rw [ringAut_inner inner, ← smul_right_injective _ ne slots]
  exact congrArg (· *ᵥ δ) (Matrix.ext fun _ _ => by simp [K.ac, K.tn])

end inner

theorem derivative_pow_succ (f : padicIntMvPowerSeries p 1) (n : ℕ) :
    P.d0 1 (f ^ (n + 1)) = (n + 1 : ℕ) * (P.e0 p 1 f ^ n * P.d0 1 f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, P.d0_mul₂, ih, map_pow]
    push_cast
    ring

theorem KeepsForm.dvd {X : FdAtEveryPrime p W} (keeps : KeepsForm X) {a : G} {n : ℕ} (hn : n ≠ 0) {y : X.U.Q}
    (root : X.α (a ^ n) = MulAut.conj y) {ξ : Fin X.h → ℤ_[p]} (fixed : ∀ v, ξ ⬝ᵥ X.g a v = ξ ⬝ᵥ v) :
    (n : ℤ_[p]) ∣ 2 * ξ ⬝ᵥ (X.τ y).toAdd := by
  obtain ⟨δ, primitive, form, keeps⟩ := keeps
  have ne : δ ≠ 0 := fun h => not_isUnit_zero (primitive 0 (by simp [h]))
  have action (e) : X.A ![true, true] e = K.ac ![true, true] (X.J e) := by
    rw [FdAtEveryPrime.A, show (Finset.univ.filter fun x : Fin 2 => ![true, true] x = false).card = 0 by decide,
      pow_zero, one_smul]
  obtain ⟨c, one, crossed⟩ := exists_isLineMultiplier primitive (sl_l_atEveryPrime (fun _ _ => rfl) form) (by simpa only [action] using keeps)
  have value : c (a ^ n) = X.χ (y⁻¹ ^ 2) := smul_left_injective _ ne <|
    (crossed _).1.symm.trans (by rw [action, mulVec_form_inner root form])
  obtain ⟨π, -, line, invariant, -⟩ := P.exists_restriction_to_line_atEveryPrime X fixed
  have power (k : ℕ) : π (c (a ^ k)) = π (c a) ^ k := by
    induction k with
    | zero => simp [one]
    | succ k ih => rw [pow_succ', (crossed a).2, map_mul, invariant, ih, pow_succ']
  have derivative := derivative_pow_succ (π (c a)) (n - 1)
  rw [Nat.sub_one_add_one hn, ← power, value, X.k, line, P.d0_th_eq_dotProduct] at derivative
  refine dvd_neg.1 ⟨MvPowerSeries.constantCoeff (π (c a)) ^ (n - 1) * MvPowerSeries.coeff (.single 0 1) (π (c a)),
    M.injective_padicInt_to_padicComplex₂ ?_⟩
  have single (v : Fin 1 → ℂ_[p]) : 1 ⬝ᵥ v = v 0 := by simp [dotProduct]
  simpa [P.d0, P.e0, single, two_mul] using derivative

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Big
