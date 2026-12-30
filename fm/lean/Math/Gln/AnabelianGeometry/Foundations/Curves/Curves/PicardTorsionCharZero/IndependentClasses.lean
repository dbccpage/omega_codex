import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.ZeroDivisorConstant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.Statement

namespace PadicSections
namespace K

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem RC0LowB_kill [IsAlgClosed k] (h : B.IsFunField k F) (p : ℕ) (hp : p.Prime) [Fact p.Prime] {r : ℕ}
    (f : Fin r → F) (hInd : AbsoluteGrothendieck.ClassGroupPTorsion.Ind p f) (E D : Fin r → B.HDiv k F)
    (hE : ∀ i, B.IsDivOf k F (f i) (E i)) (hpD : ∀ i, p • D i = E i) (a : Fin r → ℕ)
    (hs : (∑ i, a i • D i) ∈ B.Prin k F) : ∀ i, p ∣ a i := by
  obtain ⟨g, hg0, hg⟩ := hs
  have hP : B.IsDivOf k F (∏ i, f i ^ a i) (∑ i, a i • E i) :=
    isDivOf_prod₄ (fun i => f i ^ a i) (fun i => a i • E i) (fun i => isDivOf_pow_of_isDivOf (hE i) (a i))
  have heq : (∑ i, a i • E i) = p • ∑ i, a i • D i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hpD i, smul_comm]
  rw [heq] at hP
  obtain ⟨c, hc⟩ := RC0LowA_const h (RC0LowA_div hP (isDivOf_pow_of_isDivOf hg p))
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
  have hgp : g ^ p ≠ 0 := pow_ne_zero _ hg0
  have hprod : ∏ i, f i ^ a i = (algebraMap k F d * g) ^ p := by
    rw [div_eq_iff hgp] at hc
    rw [hc, mul_pow, ← map_pow, hd]
  exact hInd.2 a ⟨_, hprod⟩

end

end K
end PadicSections
