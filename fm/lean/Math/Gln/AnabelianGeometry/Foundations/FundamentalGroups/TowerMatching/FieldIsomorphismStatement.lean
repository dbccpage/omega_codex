import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

def InnerMatchFunctionFieldIso : Prop := ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), p.Prime → l ≠ p → CharP k p → CharP k' p →
    twMatch S S' Q ph ps al →
    ∃ th : L ≃+* L',
      (∀ c : k, ∃ c' : k', th (algebraMap k L c) = algebraMap k' L' c') ∧
      (∀ c' : k', ∃ c : k, th (algebraMap k L c) = algebraMap k' L' c') ∧
      ∀ (W : towerPlace k L A l S) (W' : towerPlace k' L' A' l S'), twOverSet k L S _ W.1 →
        (twStab W).map al.toMulEquiv.toMonoidHom = twStab W' →
        W'.1.comap (algebraMap L' _) = (W.1.comap (algebraMap L _)).comap th.symm.toRingHom

end HR
end G
end PadicSections
