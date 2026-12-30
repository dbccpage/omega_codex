import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionBaseChange.Transport
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.Conjugation
import Gln.AnabelianGeometry.Foundations.Assembly.Sections.Gluing

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace FrobeniusPowers

open B PuncturedLineFrobeniusOrbits

variable {k : Type} [Field k] {l n : ℕ} {b : Fin n → Option k}

theorem pow_apply (ph : MarkedLineTower l b ≃+* MarkedLineTower l b) (m : ℕ) (x : MarkedLineTower l b) :
    ((ph : RingAut (MarkedLineTower l b)) ^ (m + 1)) x = ((ph : RingAut (MarkedLineTower l b)) ^ m) (ph x) := by
  rw [pow_succ]; rfl

theorem fixT_pow (ph : MarkedLineTower l b ≃+* MarkedLineTower l b) (h : FixesLineCoordinate l b ph) (m : ℕ) :
    FixesLineCoordinate l b ((ph : RingAut (MarkedLineTower l b)) ^ m) := by
  induction m with
  | zero => rfl
  | succ m ih => unfold FixesLineCoordinate at *; rw [pow_apply, h, ih]

theorem powK_pow (ph : MarkedLineTower l b ≃+* MarkedLineTower l b) (Q : ℕ) (h : ActsAsPowOnConstants l b Q ph) (m : ℕ) :
    ActsAsPowOnConstants l b (Q ^ m) ((ph : RingAut (MarkedLineTower l b)) ^ m) := by
  induction m with
  | zero => intro c; simp
  | succ m ih => intro c; rw [pow_apply, h, ih, ← pow_mul, pow_succ, mul_comm]

theorem pow_keep (ph : MarkedLineTower l b ≃+* MarkedLineTower l b) (Wl : ValuationSubring (MarkedLineTower l b)) (h : ∀ x, ph x ∈ Wl ↔ x ∈ Wl)
    (m : ℕ) : ∀ x, ((ph : RingAut (MarkedLineTower l b)) ^ m) x ∈ Wl ↔ x ∈ Wl := by
  induction m with
  | zero => intro x; rfl
  | succ m ih => intro x; rw [pow_apply, ih, h]

end FrobeniusPowers
end HR
end G
end PadicSections
