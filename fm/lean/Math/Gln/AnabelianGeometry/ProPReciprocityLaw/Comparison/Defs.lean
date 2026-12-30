import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open MvPowerSeries

section series
variable {σ K B : Type}

def HasCoeffsIn [CommRing K] (R : Subring K) (f : MvPowerSeries σ K) : Prop := ∀ d, coeff d f ∈ R

variable [NormedField K]

def BoundedBy (M : ℝ) (f : MvPowerSeries σ K) : Prop := ∀ d, ‖coeff d f‖ ≤ M

def IsBounded (f : MvPowerSeries σ K) : Prop := ∃ M, BoundedBy M f

def IsConvergent (f : MvPowerSeries σ K) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ M, ∀ d : σ →₀ ℕ, ‖coeff d f‖ * r ^ d.degree ≤ M

variable [NormedCommRing B] [NormedAlgebra K B]

def evalAt [Fintype σ] (a : σ → B) (f : MvPowerSeries σ K) : B :=
  ∑' d : σ →₀ ℕ, coeff d f • ∏ i, a i ^ d i

variable (K) in
def logAt [CharZero K] (a : B) : B := evalAt (fun _ : Unit => a - 1) (PowerSeries.log K)

end series

variable {Q : Type} [CommRing Q] {g : ℕ}

def left (f : MvPowerSeries (Fin g) Q) : MvPowerSeries (Fin g ⊕ Fin g) Q :=
  subst (fun i => X (Sum.inl i)) f

def right (f : MvPowerSeries (Fin g) Q) : MvPowerSeries (Fin g ⊕ Fin g) Q :=
  subst (fun i => X (Sum.inr i)) f

variable (Q g) in
structure ThetaLaw where
  add : Fin g → MvPowerSeries (Fin g ⊕ Fin g) Q
  sub : Fin g → MvPowerSeries (Fin g ⊕ Fin g) Q
  log : Fin g → MvPowerSeries (Fin g) Q
  zeta : Fin g → MvPowerSeries (Fin g) Q
  logTheta : MvPowerSeries (Fin g) Q
  parallelogram : MvPowerSeries (Fin g ⊕ Fin g) Q

namespace ThetaLaw
variable (F : ThetaLaw Q g)

def quasiLog : Fin (g + g) → MvPowerSeries (Fin g) Q := Fin.append F.log F.zeta

def coboundary (f : MvPowerSeries (Fin g) Q) : MvPowerSeries (Fin g ⊕ Fin g) Q :=
  subst F.add f - left f - right f

structure IsOver [Algebra ℚ Q] (R : Subring Q) : Prop where
  constantCoeff_add : ∀ i, constantCoeff (F.add i) = 0
  constantCoeff_sub : ∀ i, constantCoeff (F.sub i) = 0
  constantCoeff_quasiLog : ∀ i, constantCoeff (F.quasiLog i) = 0
  constantCoeff_logTheta : constantCoeff F.logTheta = 0
  constantCoeff_parallelogram : constantCoeff F.parallelogram = 1
  coeff_log : ∀ i j, coeff (Finsupp.single j 1) (F.log i) = if i = j then 1 else 0
  log_add : ∀ i, subst F.add (F.log i) = left (F.log i) + right (F.log i)
  log_sub : ∀ i, subst F.sub (F.log i) = left (F.log i) - right (F.log i)
  pderiv_logTheta : ∀ j, pderiv j F.logTheta = ∑ i, F.zeta i * pderiv j (F.log i)
  logTheta_add : subst F.add F.logTheta + subst F.sub F.logTheta =
    2 * left F.logTheta + 2 * right F.logTheta + (PowerSeries.log Q).subst (F.parallelogram - 1)
  add_mem : ∀ i, HasCoeffsIn R (F.add i)
  sub_mem : ∀ i, HasCoeffsIn R (F.sub i)
  parallelogram_mem : HasCoeffsIn R F.parallelogram
  pderiv_mem : ∀ i j, HasCoeffsIn R (pderiv j (F.quasiLog i))
  coboundary_mem : ∀ i, HasCoeffsIn R (F.coboundary (F.quasiLog i))

end ThetaLaw

variable {p : ℕ} [Fact p.Prime]

def integers (K : IntermediateField ℚ_[p] ℂ_[p]) : Subring ℂ_[p] where
  carrier := {x | x ∈ K ∧ ‖x‖ ≤ 1}
  zero_mem' := ⟨K.zero_mem, by simp⟩
  one_mem' := ⟨K.one_mem, by simp⟩
  neg_mem' h := ⟨K.neg_mem h.1, by simpa using h.2⟩
  add_mem' h k := ⟨K.add_mem h.1 k.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.2 k.2)⟩
  mul_mem' h k := ⟨K.mul_mem h.1 k.1, by simpa using mul_le_mul h.2 k.2 (norm_nonneg _) zero_le_one⟩

end MainClauses.AnabelianReciprocity.ProP.Comparison
