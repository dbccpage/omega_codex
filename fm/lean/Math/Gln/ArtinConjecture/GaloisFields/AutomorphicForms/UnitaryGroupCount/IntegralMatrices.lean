import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.ProductDecomposition
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.IntegralForms
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Matrix Classical
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArtinGalois.UnitaryFormCount
noncomputable section
namespace ArtinGaloisProofs.UnitaryCountDimensionReduction

section lift
variable {p : ℕ} [Fact p.Prime] (E : Cf p) {κ : Type} [Fintype κ]

def liftM (M : Matrix κ κ (Ql p)) : Matrix κ κ (OE E) :=
  if h : ∀ r s, M r s ∈ OE E then fun r s => ⟨M r s, h r s⟩ else 0

def integralScalarLift (c : Ql p) : OE E := if h : c ∈ OE E then ⟨c, h⟩ else 0

variable {E}
theorem liftM_of {M : Matrix κ κ (Ql p)} (h : ∀ r s, M r s ∈ OE E) : liftM E M = fun r s => ⟨M r s, h r s⟩ :=
  dif_pos h

theorem up_liftM {M : Matrix κ κ (Ql p)} (h : ∀ r s, M r s ∈ OE E) : up (liftM E M) = M := by
  rw [liftM_of h]; ext r s; rfl

theorem integralScalarLift_coe {c : Ql p} (h : c ∈ OE E) : (integralScalarLift E c : Ql p) = c := by simp [integralScalarLift, h]

theorem up_inj {M M' : Matrix κ κ (OE E)} (h : up M = up M') : M = M' := by
  ext r s; simpa [up] using congrFun (congrFun h r) s

theorem up_mul [DecidableEq κ] (M M' : Matrix κ κ (OE E)) : up (M * M') = up M * up M' := by
  ext r s; simp [up, Matrix.mul_apply]

theorem up_one [DecidableEq κ] : up (1 : Matrix κ κ (OE E)) = 1 := by
  ext r s; by_cases h : r = s <;> simp [up, Matrix.one_apply, h]

theorem up_zero : up (0 : Matrix κ κ (OE E)) = 0 := by ext r s; simp [up]

theorem int_mul [DecidableEq κ] {M M' : Matrix κ κ (Ql p)} (h : ∀ r s, M r s ∈ OE E) (h' : ∀ r s, M' r s ∈ OE E) :
    ∀ r s, (M * M') r s ∈ OE E := by
  have e : M * M' = up (liftM E M * liftM E M') := by rw [up_mul, up_liftM h, up_liftM h']
  intro r s; rw [e]; exact ((liftM E M * liftM E M') r s).2

theorem liftM_mul [DecidableEq κ] {M M' : Matrix κ κ (Ql p)} (h : ∀ r s, M r s ∈ OE E) (h' : ∀ r s, M' r s ∈ OE E) :
    liftM E (M * M') = liftM E M * liftM E M' :=
  up_inj (by rw [up_mul, up_liftM h, up_liftM h', up_liftM (int_mul h h')])

theorem liftM_comm [DecidableEq κ] {M M' : Matrix κ κ (Ql p)} (hc : M * M' = M' * M) :
    Commute (liftM E M) (liftM E M') := by
  by_cases h : ∀ r s, M r s ∈ OE E
  · by_cases h' : ∀ r s, M' r s ∈ OE E
    · exact up_inj (by rw [up_mul, up_mul, up_liftM h, up_liftM h', hc])
    · simp [liftM, h']
  · simp [liftM, h]
end lift

end ArtinGaloisProofs.UnitaryCountDimensionReduction
