import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Main
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionCount.SuccessiveRoots
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceTranslate

noncomputable section

namespace PadicSections
namespace G

open B

theorem towerGaloisGroup_eq_one_of_central {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} (S : Set (HPlace k L)) (hT : twTowHyp k L A l S) (w : towerGaloisGroup₂ k L A l S)
    (hw : ∀ y, w * y = y * w) : w = 1 := by
  obtain ⟨hk, -, hF, -, -, hl, hlk, hS⟩ := id hT
  haveI := hk
  obtain ⟨x, hx⟩ := fontaineMazurCompatibleSystem₂_avoid hF hS.1.toFinset
  have hx' : x ∉ S := by simpa using hx
  obtain ⟨z, hz⟩ := exists_twRoots l hl hlk
  obtain ⟨W, hW⟩ := exists_towerPlace_comap_eq (A := A) (l := l) (insert x S) x
  haveI := hS.1.fintype
  let eq := (Fintype.equivFin S).symm
  choose Wc0 hWc0 using fun V : HPlace k L => exists_towerPlace_comap_eq (A := A) (l := l) (insert x S) V
  have h1 : ∀ i, ∃ V ∈ S, (Wc0 (eq i).1).1.comap (algebraMap L _) = V.1 :=
    fun i => ⟨(eq i).1, (eq i).2, hWc0 _⟩
  have h2 : ∀ V ∈ S, ∃! i, (Wc0 (eq i).1).1.comap (algebraMap L _) = V.1 := by
    intro V hV
    refine ⟨eq.symm ⟨V, hV⟩, by simp [hWc0], fun j hj => ?_⟩
    have hj' : ((eq j).1 : HPlace k L).1 = V.1 := (hWc0 _).symm.trans hj
    have : eq j = ⟨V, hV⟩ := Subtype.ext (Subtype.ext hj')
    rw [← this, Equiv.symm_apply_apply]
  obtain ⟨D, e, hr, eb, -, -, -, -, -, -, -, -, -, hrk⟩ :=
    twDatumC_final k L A l S x hT hx' z hz W hW _ _ h1 h2
  have hw' : ∀ y, eb.symm w * y = y * eb.symm w := by
    intro y
    apply eb.injective
    rw [map_mul, map_mul, ContinuousMulEquiv.apply_symm_apply, hw]
  by_contra hne
  have hne' : eb.symm w ≠ 1 := by
    intro h; apply hne
    have := congrArg eb h
    rwa [ContinuousMulEquiv.apply_symm_apply, map_one] at this
  apply cgBlockA_G2 D hl hrk _ hne' ⊤ isOpen_univ
  refine Set.Finite.subset (Set.finite_singleton (eb.symm w)) ?_
  rintro h ⟨u, -, rfl⟩
  show u * eb.symm w * u⁻¹ = eb.symm w
  rw [← hw' u, mul_assoc, mul_inv_cancel, mul_one]

end G
end PadicSections

end
