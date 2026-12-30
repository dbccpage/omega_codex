import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs

theorem torsion_action_power_formula : HilbertianFields.TorsionActionPowerFormula := by
  intro G A _ _ _ m e g P hg hP
  have fx : ∀ Q : A, m • Q = 0 → g • Q = Q := fun Q hQ => (mem_fixingSubgroup_iff G).1 hg Q hQ
  have h1 : g • (g • P - P) = g • P - P := by
    refine fx _ ?_
    rw [smul_sub, ← smul_comm g m P, fx (m • P) (by rw [← mul_smul]; exact hP), sub_self]
  induction e with
  | zero => rw [pow_zero, one_smul, zero_smul, add_zero]
  | succ e ih =>
    rw [pow_succ', mul_smul, ih, smul_add, smul_comm g e, h1, succ_nsmul]
    abel

end HilbertianFields.HilbertianProofs
