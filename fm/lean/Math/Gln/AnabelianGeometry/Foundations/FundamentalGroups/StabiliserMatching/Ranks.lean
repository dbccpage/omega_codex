import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.LayerStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.LayerHypotheses
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.Inertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.FrobeniusConjugation

noncomputable section

namespace PadicSections
namespace G
namespace PairHypotheses

open B FrattiniFrame CurveSequenceStatements

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

theorem side (hLay : LayerGenusAndTorsion.LayerIsFunctionField₂) (hPic : UltralimitFunctionField.PicAll) (c : Curve p l m b n s Q) (hlp : l ≠ p) :
    fullTowerHypotheses p l c.k c.L c.A := by
  obtain ⟨⟨hk, hL, hA, hAl, hl, -, -⟩, hc, hp⟩ := c.hyp
  exact ⟨hk, hc, hL, hA, hAl, LayerConstantField.layerHyp hLay hPic p hk hc hp hl hlp hL hA hAl⟩

theorem map_open (c c' : Curve p l m b n s Q) (al : fullTowerGaloisGroup c.k c.L c.A l ≃ₜ* fullTowerGaloisGroup c'.k c'.L c'.A l)
    (H : Subgroup (fullTowerGaloisGroup c.k c.L c.A l)) (hH : IsOpen (H : Set (fullTowerGaloisGroup c.k c.L c.A l))) :
    IsOpen ((H.map al.toMonoidHom : Subgroup _) : Set (fullTowerGaloisGroup c'.k c'.L c'.A l)) := by
  rw [Subgroup.coe_map]
  exact al.toHomeomorph.isOpenMap _ hH

theorem genus_keep {E F : Type} [Field E] [Field F] {K : Subfield E} {K' : Subfield F}
    {l : ℕ} (hl : l.Prime) {g0 g1 : ℤ} (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (hG0 : IsGenus K E g0)
    (hG1 : IsGenus K' F g1)
    (hpow : l ^ (2 * g0.toNat) = l ^ (2 * g1.toNat)) : ∀ g : ℤ, IsGenus K E g ↔ IsGenus K' F g := by
  have hex := Nat.pow_right_injective hl.two_le hpow
  have hg : g0 = g1 := by omega
  intro g
  constructor
  · intro h
    have := isGenus_unique₁₁ h hG0
    rw [this, hg]; exact hG1
  · intro h
    have := isGenus_unique₁₁ h hG1
    rw [this, ← hg]; exact hG0

theorem genusClause (hLay : LayerGenusAndTorsion.LayerIsFunctionField₂) (hPic : UltralimitFunctionField.PicAll)
    (c c' : Curve p l m b n s Q)
    (al : fullTowerGaloisGroup c.k c.L c.A l ≃ₜ* fullTowerGaloisGroup c'.k c'.L c'.A l) (hlp : l ≠ p)
    (H : Subgroup (fullTowerGaloisGroup c.k c.L c.A l)) (hH : IsOpen (H : Set (fullTowerGaloisGroup c.k c.L c.A l)))
    (hTl : Nat.card (Pic0Tors (fullTowerLayerConstants (IntermediateField.fixedField H))
        (IntermediateField.fixedField H) l) =
      Nat.card (Pic0Tors (fullTowerLayerConstants (IntermediateField.fixedField (H.map al.toMonoidHom)))
        (IntermediateField.fixedField (H.map al.toMonoidHom)) l)) :
    ∀ g : ℤ, IsGenus (fullTowerLayerConstants (IntermediateField.fixedField H)) (IntermediateField.fixedField H) g ↔
      IsGenus (fullTowerLayerConstants (IntermediateField.fixedField (H.map al.toMonoidHom)))
        (IntermediateField.fixedField (H.map al.toMonoidHom)) g := by
  have hS := side hLay hPic c hlp
  have hS' := side hLay hPic c' hlp
  have hl : l.Prime := c.hyp.1.2.2.2.2.1
  have hH' := map_open c c' al H hH
  obtain ⟨-, g0, hg0, hG0⟩ := hLay c.k c.L c.A l hS.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 H hH
  obtain ⟨-, g1, hg1, hG1⟩ := hLay c'.k c'.L c'.A l hS'.1 hS'.2.2.1 hS'.2.2.2.1 hS'.2.2.2.2.1 _ hH'
  have e0 := (hS.2.2.2.2.2 H hH).2 g0 hG0
  have e1 := (hS'.2.2.2.2.2 _ hH').2 g1 hG1
  have hpow : l ^ (2 * g0.toNat) = l ^ (2 * g1.toNat) := e0.symm.trans (hTl.trans e1)
  exact genus_keep hl hg0 hg1 hG0 hG1 hpow

theorem ranks (hLay : LayerGenusAndTorsion.LayerIsFunctionField₂) (hPic : UltralimitFunctionField.PicAll)
    (hT : LayerGenusAndTorsion.TorsKeep (p := p) (l := l) (m := m) (b := b) (n := n) (s := s) (Q := Q))
    (c c' : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (z' : ℕ → HPlace c'.k c'.L)
    (al : fullTowerGaloisGroup c.k c.L c.A l ≃ₜ* fullTowerGaloisGroup c'.k c'.L c'.A l)
    (hz : NewSeq c z) (hcz : Covers c z) (hz' : NewSeq c' z') (hcz' : Covers c' z')
    (hC : Cmp c c' z z' al) (hlp : l ≠ p) (hI : fullTowerPreservesInertia al) : fullTowerPreservesGenusTorsion p al := by
  intro H hH
  have hTT := hT c c' z z' al hz hcz hz' hcz' hC hlp hI H hH
  exact ⟨genusClause hLay hPic c c' al hlp H hH hTT.2, hTT.1, hTT.2⟩

theorem k2_of (hK1 : FirstAuxiliaryGroupStatement (p := p) (l := l) (m := m) (b := b) (n := n) (s := s) (Q := Q))
    (hPic : UltralimitFunctionField.PicAll) (hLay : LayerGenusAndTorsion.LayerIsFunctionField₂)
    (hT : LayerGenusAndTorsion.TorsKeep (p := p) (l := l) (m := m) (b := b) (n := n) (s := s) (Q := Q)) :
    SecondAuxiliaryProposition (p := p) (l := l) (m := m) (b := b) (n := n) (s := s) (Q := Q) := by
  intro c c' z z' al hz hcz hz' hcz' hC hlp
  have hI := InertiaPreservation.preserves_inertia hK1 c c' z z' al hz hcz hz' hcz' hC
  exact ⟨c.hyp.2.2, c.hyp.1.2.2.2.2.1, hlp, side hLay hPic c hlp, side hLay hPic c' hlp, hI,
    ranks hLay hPic hT c c' z z' al hz hcz hz' hcz' hC hlp hI⟩

end PairHypotheses
end G
end PadicSections

end
