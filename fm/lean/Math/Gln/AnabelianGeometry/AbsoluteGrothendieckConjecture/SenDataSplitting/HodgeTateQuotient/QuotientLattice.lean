import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HodgeTateQuotient.FormsOnStandardBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.HodgeTateMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.ActionMatrixContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrixDefs

namespace AbsoluteGrothendieck.W71.HodgeTateQuotient₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def padicIntVecCast {R : ℕ} (a : Fin R → ℤ_[p]) : padicRationalSpace p R := fun i => (a i : ℚ_[p])

theorem padicIntVecCast_eq_zero {R : ℕ} {a : Fin R → ℤ_[p]} : padicIntVecCast a = 0 ↔ a = 0 := by
  constructor
  · intro h; funext i; exact PadicInt.coe_eq_zero.1 (congrFun h i)
  · rintro rfl; funext i; simp [padicIntVecCast]

theorem padicIntVecCast_inj {R : ℕ} {a b : Fin R → ℤ_[p]} (h : padicIntVecCast a = padicIntVecCast b) : a = b := by
  funext i; exact Subtype.ext (congrFun h i)

theorem padicIntVecCast_smul {R : ℕ} (t : ℤ_[p]) (a : Fin R → ℤ_[p]) :
    padicIntVecCast (t • a) = (t : ℚ_[p]) • padicIntVecCast a := by
  funext i; simp [padicIntVecCast]

theorem padicIntVecCast_mk_eq {R : ℕ} (v : padicRationalSpace p R) (hv : ∀ i, ‖v i‖ ≤ 1) :
    padicIntVecCast (fun i => (⟨v i, hv i⟩ : ℤ_[p])) = v := rfl

theorem exists_smul_eq_padicIntVecCast {R : ℕ} (v : padicRationalSpace p R) :
    ∃ (t : ℚ_[p]) (w : Fin R → ℤ_[p]), t ≠ 0 ∧ t • v = padicIntVecCast w := by
  obtain ⟨N, hN⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.exists_norm_prime_pow_mul_le_one₂ v
  refine ⟨(p : ℚ_[p]) ^ N, fun i => ⟨(p : ℚ_[p]) ^ N * v i, hN i⟩,
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), ?_⟩
  funext i; rfl

theorem padicIntVecCast_vecMul {h : ℕ} (act : OpenInertiaAction p h)
    (hint : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (σ : padicInertiaSubgroup p) (a : Fin h → ℤ_[p]) :
    padicIntVecCast (a ᵥ* Matrix.of (openActionMatrixEntry p act σ)) = act σ (padicIntVecCast a) := by
  funext j
  rw [linearEquiv_apply_eq_sum_single₃ (act σ) _ j]
  simp only [padicIntVecCast, Matrix.vecMul, dotProduct, Matrix.of_apply, PadicInt.coe_sum, PadicInt.coe_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← AbsoluteGrothendieck.SenSplittingMarkedGroup.O.coe_openActionMatrixEntry act hint σ i j]
  rfl

def saturatedIntegralSubmodule {R : ℕ} (A : Submodule ℚ_[p] (padicRationalSpace p R)) : Submodule ℤ_[p] (Fin R → ℤ_[p]) where
  carrier := {a | padicIntVecCast a ∈ A}
  add_mem' := fun {a b} ha hb => by
    show padicIntVecCast (a + b) ∈ A
    have : padicIntVecCast (a + b) = padicIntVecCast a + padicIntVecCast b := by funext i; simp [padicIntVecCast]
    rw [this]; exact A.add_mem ha hb
  zero_mem' := by
    show padicIntVecCast 0 ∈ A
    rw [padicIntVecCast_eq_zero.2 rfl]; exact A.zero_mem
  smul_mem' := fun t a ha => by
    show padicIntVecCast (t • a) ∈ A
    rw [padicIntVecCast_smul]; exact A.smul_mem _ ha

theorem saturatedIntegralSubmodule_sat {R : ℕ} (A : Submodule ℚ_[p] (padicRationalSpace p R)) (t : ℤ_[p]) (a : Fin R → ℤ_[p])
    (ht : t ≠ 0) (ha : t • a ∈ saturatedIntegralSubmodule A) : a ∈ saturatedIntegralSubmodule A := by
  have ha' : (t : ℚ_[p]) • padicIntVecCast a ∈ A := by rw [← padicIntVecCast_smul]; exact ha
  exact (Submodule.smul_mem_iff A (fun h => ht (PadicInt.coe_eq_zero.1 h))).1 ha'

end

end AbsoluteGrothendieck.W71.HodgeTateQuotient₂
