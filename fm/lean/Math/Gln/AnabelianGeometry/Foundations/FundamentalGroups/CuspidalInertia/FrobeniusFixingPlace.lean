import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.FrobeniusPowerConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem twBase_of_twTowHyp₂ (hT : twTowHyp k L A l S) : twBase k L A l := by
  obtain ⟨h1, _, h3, h4, h5, h6, h7, _⟩ := hT
  exact ⟨h1, h3, h4, h5, h6, h7⟩

theorem exists_galois_trans_frobenius_pow_fixes_place (hPF : frobeniusPowFixesPlace) (hTr : TowerTransitiveOnPlaces) (hT : twTowHyp k L A l S)
    (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S) (hF : twFrob Q ph)
    (W : towerPlace k L A l S) (hW : twOverSet k L S _ W.1) :
    ∃ (n : ℕ) (g : towerGaloisGroup₂ k L A l S), 1 ≤ n ∧
      W.1.comap (g.toRingEquiv.trans (ph ^ n)).toRingHom = W.1 := by
  obtain ⟨V, _, hV⟩ := hW
  obtain ⟨n, hn, hfix⟩ := hPF k L A l S Q ph hT hF V
  have hk := frobenius_pow_apply_constant₂ ph Q hF.2.2.2.1 n
  let Wn := towerPlaceComap₂ (ph ^ n) (Q ^ n) hk W
  have hcomap : Wn.1.comap (algebraMap L (twT k L A l S)) =
      W.1.comap (algebraMap L (twT k L A l S)) := by
    ext y
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, mem_towerPlaceComap_iff]
    obtain ⟨y', hy'⟩ := pow_maps_base_into_base ph hF.2.1 n y
    rw [hy']
    have e1 : algebraMap L _ y' ∈ W.1 ↔ y' ∈ V.1 := by
      rw [← hV]; exact Iff.rfl
    have e2 : algebraMap L _ y ∈ W.1 ↔ y ∈ V.1 := by
      rw [← hV]; exact Iff.rfl
    rw [e1, e2]
    exact (hfix y y' hy').symm
  obtain ⟨g, hg⟩ := hTr k L A l S (twBase_of_twTowHyp₂ hT) Wn W hcomap
  refine ⟨n, g.symm, hn, ?_⟩
  ext a
  rw [ValuationSubring.mem_comap, hg a]
  exact Iff.rfl

end G
end PadicSections

end
