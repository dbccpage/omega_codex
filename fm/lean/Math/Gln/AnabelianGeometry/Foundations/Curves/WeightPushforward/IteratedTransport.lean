import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeightPushforward.FrobeniusOnConstants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerArbitraryGenus

noncomputable section

namespace PadicSections
namespace G
namespace CcGEightM

open B HR

section Gen

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem mem_push_iter (s : ConstantPreservingAut₃ k L) (j : ℕ) (V : HPlace k L) (x : L) :
    x ∈ ((HPlace.push s)^[j] V).1 ↔ (⇑s.σ.symm)^[j] x ∈ V.1 := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    exact ih (s.σ.symm x)

theorem push_fix_iff (s : ConstantPreservingAut₃ k L) (j : ℕ) (th : L ≃+* L) (hth : ∀ y, th y = (⇑s.σ)^[j] y)
    (V : HPlace k L) : (HPlace.push s)^[j] V = V ↔ V.1.comap th.toRingHom = V.1 := by
  have hl : ∀ y, (⇑s.σ.symm)^[j] ((⇑s.σ)^[j] y) = y := fun y =>
    Function.LeftInverse.iterate (fun z => s.σ.symm_apply_apply z) j y
  have hr : ∀ y, (⇑s.σ)^[j] ((⇑s.σ.symm)^[j] y) = y := fun y =>
    Function.LeftInverse.iterate (fun z => s.σ.apply_symm_apply z) j y
  constructor
  · intro h
    ext y
    rw [ValuationSubring.mem_comap]
    change th y ∈ V.1 ↔ y ∈ V.1
    rw [hth]
    have := mem_push_iter s j V ((⇑s.σ)^[j] y)
    rw [h, hl] at this
    exact this
  · intro h
    apply Subtype.ext
    ext x
    rw [mem_push_iter]
    have h2 : ∀ y, (⇑s.σ)^[j] y ∈ V.1 ↔ y ∈ V.1 := by
      intro y
      rw [← hth]
      have h3 : y ∈ V.1.comap th.toRingHom ↔ y ∈ V.1 := by rw [h]
      exact h3
    rw [← h2, hr]

end Gen

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  {π : E0 →* HE.GK K} {C : CurveFamilyAnyGenus p l n K π}

theorem placesOver_pow {s : ValuationSubring (HE.Cl K)} {r : ℕ} {P : Fin r → HPlace (kF (K := K) p) (C.L s)}
    (th1 : C.L s ≃+* C.L s) (ph : puncturedTowerField (l := l) C s P ≃+* puncturedTowerField (l := l) C s P)
    (h1 : vcOverTh C s P th1 ph) (j : ℕ) (y : C.L s) :
    ((ph : RingAut (puncturedTowerField (l := l) C s P)) ^ j) (algebraMap (C.L s) _ y) =
      algebraMap (C.L s) _ ((⇑th1)^[j] y) := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', RingAut.mul_apply, ih, Function.iterate_succ_apply']
    exact h1 _

theorem th_eq_iter {s : ValuationSubring (HE.Cl K)} {r : ℕ} {P : Fin r → HPlace (kF (K := K) p) (C.L s)}
    (th1 th : C.L s ≃+* C.L s) (ph : puncturedTowerField (l := l) C s P ≃+* puncturedTowerField (l := l) C s P)
    (h1 : vcOverTh C s P th1 ph) (j : ℕ)
    (hj : vcOverTh C s P th ((ph : RingAut (puncturedTowerField (l := l) C s P)) ^ j)) (y : C.L s) :
    th y = (⇑th1)^[j] y := by
  apply (algebraMap (C.L s) (puncturedTowerField (l := l) C s P)).injective
  rw [← hj y, placesOver_pow th1 ph h1 j y]

end CcGEightM
end G
end PadicSections

end
