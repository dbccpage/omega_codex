import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

def TowerIsoOfFixedPlaces : Prop := ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), p.Prime → l ≠ p → CharP k p → CharP k' p →
    twMatch S S' Q ph ps al →
    ∀ (x : HPlace k L) (x' : HPlace k' L') (W0 : towerPlace k L A l S) (W0' : towerPlace k' L' A' l S'),
    ¬ twOverSet k L S _ W0.1 → ¬ twOverSet k' L' S' _ W0'.1 →
    W0.1.comap ph.toRingHom = W0.1 → W0'.1.comap ps.toRingHom = W0'.1 →
    W0.1.comap (algebraMap L _) = x.1 → W0'.1.comap (algebraMap L' _) = x'.1 →
    ∃ (Th : twT k L A l S ≃+* twT k' L' A' l S') (th : L ≃+* L'),
      (∀ y : L, Th (algebraMap L _ y) = algebraMap L' _ (th y)) ∧
      (∀ c : k, ∃ c' : k', th (algebraMap k L c) = algebraMap k' L' c') ∧
      (∀ c' : k', ∃ c : k, th (algebraMap k L c) = algebraMap k' L' c') ∧
      (∀ σ x, al σ x = Th (σ (Th.symm x))) ∧
      (∀ (W : towerPlace k L A l S) (W' : towerPlace k' L' A' l S'), twOverSet k L S _ W.1 →
        (twStab W).map al.toMulEquiv.toMonoidHom = twStab W' →
        W'.1.comap (algebraMap L' _) = (W.1.comap (algebraMap L _)).comap th.symm.toRingHom) ∧
      x'.1 = x.1.comap th.symm.toRingHom

end G
end PadicSections

end
