import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.TowerHypotheses

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem conj_final {S : Set (HPlace k L)} {x : HPlace k L} {S' : Set (HPlace k' L')}
    {x' : HPlace k' L'} (php : twT k L A l (insert x S) ≃+* twT k L A l (insert x S))
    (php' : twT k' L' A' l (insert x' S') ≃+* twT k' L' A' l (insert x' S')) (F F' : SdFull l)
    (e : F.D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (e' : F'.D.E ≃ₜ* towerGaloisGroup₂ k' L' A' l (insert x' S'))
    (alp : F.D.E ≃ₜ* F'.D.E) (j : F'.D.E)
    (hrho : ∀ u u' : F.D.E, twIsConj php (e u) (e u') → F.rho 1 1 u = u')
    (hrho' : ∀ v v' : F'.D.E, twIsConj php' (e' v) (e' v') → F'.rho 1 1 v = v')
    (hj : ∀ u : F.D.E, alp (F.rho 1 1 u) = j * F'.rho 1 1 (alp u) * j⁻¹)
    (c' : towerGaloisGroup₂ k' L' A' l (insert x' S') → towerGaloisGroup₂ k' L' A' l (insert x' S'))
    (hc' : ∀ g, twIsConj php' g (c' g)) :
    ∀ g g', twIsConj php g g' → twIsConj (php'.trans (e' j).toRingEquiv)
      ((e.symm.trans (alp.trans e')) g) ((e.symm.trans (alp.trans e')) g') := by
  intro g g' hgg
  have h1 : F.rho 1 1 (e.symm g) = e.symm g' :=
    hrho _ _ (by rw [e.apply_symm_apply, e.apply_symm_apply]; exact hgg)
  have h2 : F'.rho 1 1 (alp (e.symm g)) = e'.symm (c' (e' (alp (e.symm g)))) :=
    hrho' _ _ (by rw [e'.apply_symm_apply]; exact hc' _)
  have h3 : (e.symm.trans (alp.trans e')) g' =
      e' j * c' ((e.symm.trans (alp.trans e')) g) * (e' j)⁻¹ := by
    show e' (alp (e.symm g')) = e' j * c' (e' (alp (e.symm g))) * (e' j)⁻¹
    rw [← h1, hj, map_mul, map_mul, map_inv, h2, e'.apply_symm_apply]
  intro a
  rw [h3]
  show (e' j) (c' ((e.symm.trans (alp.trans e')) g) ((e' j).symm a)) =
    (e' j) (php' ((e.symm.trans (alp.trans e')) g (php'.symm ((e' j).symm a))))
  rw [hc' _]

theorem agree_incl {E E' : IntermediateField L A} (hle : E ≤ E') (gp : E' ≃ₐ[L] E')
    (g : E ≃ₐ[L] E)
    (hag : ∀ (y : A) (hp : y ∈ E') (h : y ∈ E), ((gp ⟨y, hp⟩ : E') : A) = ((g ⟨y, h⟩ : E) : A))
    (t : E) : ((gp (IntermediateField.inclusion hle t) : E') : A) = ((g t : E) : A) :=
  hag t.1 (hle t.2) t.2

theorem over_final {S : Set (HPlace k L)} {x : HPlace k L} {S' : Set (HPlace k' L')}
    {x' : HPlace k' L'} (hle : twT k L A l S ≤ twT k L A l (insert x S))
    (D D' : SdDatum l) (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S)
    (e' : D'.E ≃ₜ* towerGaloisGroup₂ k' L' A' l (insert x' S')) (eb' : DatumQuotientGroup D' ≃ₜ* towerGaloisGroup₂ k' L' A' l S')
    (hcomp : ∀ (g : D.E) (y : twT k L A l S) (y' : twT k L A l (insert x S)), (y' : A) = (y : A) →
      ((eb (g : DatumQuotientGroup D) y : twT k L A l S) : A) = ((e g y' : twT k L A l (insert x S)) : A))
    (hcomp' : ∀ (g : D'.E) (y : twT k' L' A' l S') (y' : twT k' L' A' l (insert x' S')),
      (y' : A') = (y : A') →
      ((eb' (g : DatumQuotientGroup D') y : twT k' L' A' l S') : A') =
        ((e' g y' : twT k' L' A' l (insert x' S')) : A'))
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S') (alp : D.E ≃ₜ* D'.E)
    (hpi : ∀ u : D.E, ((alp u : D'.E) : DatumQuotientGroup D') = (eb.trans (al.trans eb'.symm)) (u : DatumQuotientGroup D)) :
    towerIsoLiesOver (e.symm.trans (alp.trans e')) al := by
  intro gp g hag y hp h
  have key : eb ((e.symm gp : D.E) : DatumQuotientGroup D) = g := by
    ext t
    rw [hcomp _ t (IntermediateField.inclusion hle t) (intermediateField_coe_inclusion hle t), e.apply_symm_apply]
    exact agree_incl hle gp g hag t
  have key2 : eb' ((alp (e.symm gp) : D'.E) : DatumQuotientGroup D') = al g := by
    rw [hpi]
    show eb' (eb'.symm (al (eb _))) = _
    rw [ContinuousMulEquiv.apply_symm_apply, key]
  show ((e' (alp (e.symm gp)) ⟨y, hp⟩ : twT k' L' A' l (insert x' S')) : A') = _
  rw [← hcomp' (alp (e.symm gp)) ⟨y, h⟩ ⟨y, hp⟩ rfl, key2]

end

end G
end PadicSections

end
