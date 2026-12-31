import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Quadrics

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open MvPowerSeries Model

variable {κ Q : Type} {g : ℕ} [CommRing Q]

namespace Model
variable (a b : ℤ) (f : MvPowerSeries (Fin g) Q)

theorem substAlgHom_subst {σ τ υ : Type} {x : σ → MvPowerSeries τ Q} {w : τ → MvPowerSeries υ Q}
    (hx : HasSubst x) (hw : HasSubst w) (f : MvPowerSeries σ Q) :
    substAlgHom hw (subst x f) = subst (fun i => substAlgHom hw (x i)) f := by
  simp only [substAlgHom_apply, subst_comp_subst_apply hx hw]

variable (Q) in
def line (i : Fin g) : MvPowerSeries (Fin g ⊕ Fin g) Q :=
  C (a : Q) * X (.inl i) + C (b : Q) * X (.inr i)

theorem constantCoeff_line (i : Fin g) : constantCoeff (line Q a b i) = 0 := by simp [line]

theorem hasSubst_line : HasSubst (line Q (g := g) a b) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_line a b)

def along : MvPowerSeries (Fin g) Q →ₐ[Q] MvPowerSeries (Fin g ⊕ Fin g) Q :=
  substAlgHom (hasSubst_line a b)

theorem along_apply : along a b f = subst (line Q a b) f := substAlgHom_apply ..

theorem along_X (i : Fin g) : along a b (X i) = line Q a b i := substAlgHom_X ..

theorem left_eq_along : left f = along 1 0 f := by
  rw [along_apply, left]
  congr 1
  funext i
  simp [line]

theorem right_eq_along : right f = along 0 1 f := by
  rw [along_apply, right]
  congr 1
  funext i
  simp [line]

@[simp] theorem constantCoeff_along : constantCoeff (along a b f) = constantCoeff f := by
  rw [along_apply, constantCoeff_subst_of_zero (constantCoeff_line a b)]

theorem pderiv_inl_along (k : Fin g) : pderiv (.inl k) (along a b f) = along a b (pderiv k f) * a := by
  simp [along_apply, pderiv_subst (constantCoeff_line a b), line, pderiv_X, Pi.single_apply]

theorem pderiv_inr_along (k : Fin g) : pderiv (.inr k) (along a b f) = along a b (pderiv k f) * b := by
  simp [along_apply, pderiv_subst (constantCoeff_line a b), line, pderiv_X, Pi.single_apply]

theorem map_along {Q' : Type} [CommRing Q'] (φ : Q →+* Q') :
    map φ (along a b f) = along a b (map φ f) := by
  rw [along_apply, along_apply, map_subst (hasSubst_line a b)]
  congr 1
  funext i
  simp [line]

theorem hasCoeffsIn_along {R : Subring Q} {f : MvPowerSeries (Fin g) Q} (hf : HasCoeffsIn R f) :
    HasCoeffsIn R (along a b f) := by
  have key (c : ℤ) (i) : C (c : Q) * X i ∈ coeffsIn (Fin g ⊕ Fin g) R :=
    Subring.mul_mem _ (hasCoeffsIn_C (intCast_mem R c)) (hasCoeffsIn_X i)
  rw [along_apply]
  exact hasCoeffsIn_subst (hasSubst_line a b) (fun i => Subring.add_mem _ (key _ _) (key _ _)) hf

def pair (u : κ → MvPowerSeries (Fin g) Q) : κ ⊕ κ → MvPowerSeries (Fin g ⊕ Fin g) Q :=
  Sum.elim (fun i => along 1 0 (u i)) fun i => along 0 1 (u i)

end Model

namespace IsTangent
variable {x : Fin g → MvPowerSeries (Fin g) Q} (h : IsTangent x) (f : MvPowerSeries (Fin g) Q)

theorem constantCoeff_pair_inverse (i) : constantCoeff (pair h.inverse i) = 0 := by
  cases i <;> simp [pair, h.isTangent_inverse.constantCoeff_eq]

theorem hasSubst_pair_inverse : HasSubst (pair h.inverse) :=
  hasSubst_of_constantCoeff_zero h.constantCoeff_pair_inverse

def expandPair : MvPowerSeries (Fin g ⊕ Fin g) Q →ₐ[Q] MvPowerSeries (Fin g ⊕ Fin g) Q :=
  substAlgHom h.hasSubst_pair_inverse

theorem expandPair_apply (F) : h.expandPair F = subst (pair h.inverse) F := substAlgHom_apply ..

theorem expandPair_X (i) : h.expandPair (X i) = pair h.inverse i := substAlgHom_X ..

theorem constantCoeff_expandPair (F) : constantCoeff (h.expandPair F) = constantCoeff F := by
  rw [expandPair_apply, constantCoeff_subst_of_zero h.constantCoeff_pair_inverse]

theorem expandPair_along {a b : ℤ} (e : ∀ i, h.expandPair (line Q a b i) = along a b (h.inverse i)) :
    h.expandPair (along a b f) = along a b (h.expand f) := by
  rw [along_apply, expand_apply, expandPair, along, substAlgHom_subst (hasSubst_line a b),
    substAlgHom_subst h.isTangent_inverse.hasSubst]
  exact congrArg (subst · f) (funext e)

theorem expandPair_left : h.expandPair (along 1 0 f) = left (h.expand f) := by
  rw [left_eq_along, h.expandPair_along f fun i => by simp [line, expandPair_X, pair]]

theorem expandPair_right : h.expandPair (along 0 1 f) = right (h.expand f) := by
  rw [right_eq_along, h.expandPair_along f fun i => by simp [line, expandPair_X, pair]]

def operation (a b : ℤ) (i : Fin g) : MvPowerSeries (Fin g ⊕ Fin g) Q := h.expandPair (along a b (x i))

theorem constantCoeff_operation (a b : ℤ) (i) : constantCoeff (h.operation a b i) = 0 := by
  simp [operation, constantCoeff_expandPair, h.constantCoeff_eq]

theorem subst_operation (a b : ℤ) :
    subst (h.operation a b) (h.expand f) = h.expandPair (along a b f) := by
  conv_rhs => rw [← h.subst_expand f, along, substAlgHom_subst h.hasSubst, expandPair,
    substAlgHom_subst (h.hasSubst.comp _)]
  rfl

theorem subst_operation_inverse (a b : ℤ) (i) :
    subst (h.operation a b) (h.inverse i) = a * left (h.inverse i) + b * right (h.inverse i) := by
  conv_lhs => rw [← h.expand_X, subst_operation]
  simp [along_X, line, expandPair_X, pair, left_eq_along, right_eq_along]

end IsTangent

structure ThetaSystem (Q κ : Type) (g : ℕ) where
  theta : κ → MvPowerSeries (Fin g) Q
  weight : Option (Fin g) → κ → Q

namespace ThetaSystem
variable [Fintype κ] (S : ThetaSystem Q κ g)

def form (j : Option (Fin g)) : MvPowerSeries (Fin g) Q := ∑ i, C (S.weight j i) * S.theta i

def inv : MvPowerSeries (Fin g) Q := invOfUnit (S.form none) 1

def ratio (i : κ) : MvPowerSeries (Fin g) Q := S.theta i * S.inv

def parameter (a : Fin g) : MvPowerSeries (Fin g) Q := S.form (some a) * S.inv

def zeta (k : Fin g) : MvPowerSeries (Fin g) Q := pderiv k (S.form none) * S.inv

def parallelogram : MvPowerSeries (Fin g ⊕ Fin g) Q :=
  along 1 1 (S.form none) * along 1 (-1) (S.form none) * (along 1 0 S.inv * along 0 1 S.inv) ^ 2

def AdditionFormula (i j : κ) (c : κ × κ × κ × κ → Q) : Prop :=
  along 1 1 (S.theta i) * along 1 (-1) (S.theta j) = ∑ s, C (c s) *
    (along 1 0 (S.theta s.1) * along 1 0 (S.theta s.2.1) *
      (along 0 1 (S.theta s.2.2.1) * along 0 1 (S.theta s.2.2.2)))

structure IsNormalised : Prop where
  value : ∀ j, constantCoeff (S.form j) = if j = none then 1 else 0
  deriv : ∀ j k, constantCoeff (pderiv k (S.form j)) = if j = some k then 1 else 0

@[simp] theorem constantCoeff_inv : constantCoeff S.inv = 1 := by simp [inv]

theorem sum_ratio (j) : ∑ i, C (S.weight j i) * S.ratio i = S.form j * S.inv := by
  simp only [form, ratio, Finset.sum_mul, mul_assoc]

namespace IsNormalised
variable {S} (N : S.IsNormalised)
include N

theorem constantCoeff_form : constantCoeff (S.form none) = 1 := by simp [N.value]

theorem form_mul_inv : S.form none * S.inv = 1 := mul_invOfUnit _ _ N.constantCoeff_form

theorem mul_inv_mul (f) : f * S.inv * S.form none = f := by linear_combination f * N.form_mul_inv

theorem sum_none : ∑ i, C (S.weight none i) * S.ratio i = 1 := by rw [sum_ratio, N.form_mul_inv]

theorem isTangent : IsTangent S.parameter :=
  ⟨by simp [parameter, N.value], by simp [← constantCoeff_pderiv, parameter, N.value, N.deriv]⟩

theorem constantCoeff_parallelogram : constantCoeff S.parallelogram = 1 := by
  simp [parallelogram, N.value]

theorem addition_ratio {i j c} (e : S.AdditionFormula i j c) :
    along 1 1 (S.ratio i) * along 1 (-1) (S.ratio j) * S.parallelogram = ∑ s, C (c s) *
      (along 1 0 (S.ratio s.1) * along 1 0 (S.ratio s.2.1) *
        (along 0 1 (S.ratio s.2.2.1) * along 0 1 (S.ratio s.2.2.2))) := by
  trans along 1 1 (S.theta i) * along 1 (-1) (S.theta j) * (along 1 0 S.inv * along 0 1 S.inv) ^ 2
  · rw [← N.mul_inv_mul (S.theta i), ← N.mul_inv_mul (S.theta j)]
    simp only [ratio, parallelogram, map_mul]
    ring
  · rw [e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by simp only [ratio, map_mul]; ring

def coordinate (i : κ) : MvPowerSeries (Fin g) Q := N.isTangent.expand (S.ratio i)

variable [Algebra ℚ Q]

theorem pderiv_log_form (k) : pderiv k (logSeries (S.form none)) = S.zeta k := by
  rw [zeta, ← pderiv_logSeries N.constantCoeff_form, mul_assoc, N.form_mul_inv, mul_one]

theorem log_parallelogram :
    along 1 1 (logSeries (S.form none)) + along 1 (-1) (logSeries (S.form none)) =
      2 * along 1 0 (logSeries (S.form none)) + 2 * along 0 1 (logSeries (S.form none)) +
        logSeries S.parallelogram := by
  have e (a b) : along a b (logSeries (S.form none)) = logSeries (along a b (S.form none)) := by
    simp only [along_apply, subst_logSeries (hasSubst_line a b) N.constantCoeff_form]
  simp only [e, two_mul]
  repeat rw [← logSeries_mul (by simp [N.value]) (by simp [N.value, N.constantCoeff_parallelogram])]
  congr 1
  trans along 1 1 (S.form none) * along 1 (-1) (S.form none) *
    (along 1 0 (S.form none * S.inv) * along 0 1 (S.form none * S.inv)) ^ 2
  · simp [N.form_mul_inv]
  · simp only [parallelogram, map_mul]
    ring

def law : ThetaLaw Q g where
  add := N.isTangent.operation 1 1
  sub := N.isTangent.operation 1 (-1)
  log := N.isTangent.inverse
  zeta k := N.isTangent.expand (S.zeta k)
  logTheta := N.isTangent.expand (logSeries (S.form none))
  parallelogram := N.isTangent.expandPair S.parallelogram

theorem addition_coordinate {i j c} (e : S.AdditionFormula i j c) :
    subst N.law.add (N.coordinate i) * subst N.law.sub (N.coordinate j) * N.law.parallelogram =
      ∑ s, C (c s) * (left (N.coordinate s.1) * left (N.coordinate s.2.1) *
        (right (N.coordinate s.2.2.1) * right (N.coordinate s.2.2.2))) := by
  simpa only [law, coordinate, IsTangent.subst_operation, map_mul, map_sum, algHom_C,
    IsTangent.expandPair_left, IsTangent.expandPair_right] using
    congrArg N.isTangent.expandPair (N.addition_ratio e)

theorem coboundary_expand (f) : N.law.coboundary (N.isTangent.expand f) =
    N.isTangent.expandPair (along 1 1 f - along 1 0 f - along 0 1 f) := by
  simp only [ThetaLaw.coboundary, law, IsTangent.subst_operation, map_sub,
    IsTangent.expandPair_left, IsTangent.expandPair_right]

theorem forall_quasiLog {P : MvPowerSeries (Fin g) Q → Prop} (h₁ : ∀ k, P (N.isTangent.expand (X k)))
    (h₂ : ∀ k, P (N.isTangent.expand (S.zeta k))) (i) : P (N.law.quasiLog i) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · rw [ThetaLaw.quasiLog, Fin.append_left]
    exact (N.isTangent.expand_X k ▸ h₁ k :)
  · rw [ThetaLaw.quasiLog, Fin.append_right]
    exact h₂ k

end IsNormalised
end ThetaSystem

end MainClauses.AnabelianReciprocity.ProP.Comparison
