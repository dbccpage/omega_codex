import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.RingAction

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter MvPolynomial Classical

theorem m_lineChainsDenseConjugates : RationalPointProperties → PointConnectedness → LineChainsDenseConjugates := fun _ hS k _ _ _ _ d Ω _ _ _ t tb x y S => by
  refine hS k d Ω t tb (fun y => ∃ (z : RationalPoints₂ k t) (s : Ω ≃ₐ[k] Ω), (∀ a ∈ S, s a = a) ∧ (∀ i, s (t i) = t i) ∧ MovesPointTo₃ s id z y ∧
    Relation.ReflTransGen (fun u v => ∃ P i, LiesOverLine P i ∧ u ∈ IdealZeroLocus P ∧ v ∈ IdealZeroLocus P) x z) S ?_ ?_ x y
    ⟨x, .refl, fun _ _ => rfl, fun _ => rfl, act_refl x, .refl⟩
  · rintro s' a' b' u w m' ⟨z, s, a, b, m, c⟩
    exact ⟨z, s.trans s', fun q hq => by simp [a q hq, a' q hq], fun i => by simp [b i, b' i], act_trans b m m', c⟩
  · rintro P i l u o w o' ⟨z, s, a, b, m, c⟩
    obtain ⟨P', l', e⟩ := exists_liesOverLine_moved (s := s.symm) (fun i => act_symm s (b i)) l
    obtain ⟨z', m'⟩ := act_ex' s b w
    exact ⟨z', s, a, b, m', c.tail ⟨P', i, l', (e _ _ (act_inv m)).1 o, (e _ _ (act_inv m')).1 o'⟩⟩
end ProPGrothendieck.SurfaceActionLimitTower.M
