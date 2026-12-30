import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.CuspMap
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceRestriction

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem map_trans3 {G₁ G₂ G₃ G₄ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂]
    [TopologicalSpace G₂] [Group G₃] [TopologicalSpace G₃] [Group G₄] [TopologicalSpace G₄]
    (a : G₁ ≃ₜ* G₂) (b : G₂ ≃ₜ* G₃) (c : G₃ ≃ₜ* G₄) (H : Subgroup G₁) :
    H.map (a.trans (b.trans c)).toMulEquiv.toMonoidHom =
      ((H.map a.toMulEquiv.toMonoidHom).map b.toMulEquiv.toMonoidHom).map c.toMulEquiv.toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]; rfl

theorem subgroup_map_map_symm_continuousMulEquiv {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂]
    [TopologicalSpace G₂] (a : G₁ ≃ₜ* G₂) (H : Subgroup G₁) :
    (H.map a.toMulEquiv.toMonoidHom).map a.symm.toMulEquiv.toMonoidHom = H := by
  rw [Subgroup.map_map]; ext x
  exact ⟨fun ⟨z, hz, e⟩ => by rw [← e]; show a.symm (a z) ∈ H; rw [a.symm_apply_apply]; exact hz,
    fun hx => ⟨x, hx, a.symm_apply_apply x⟩⟩

theorem cusps_preserved_insert (hTr : TowerTransitiveOnPlaces) (hSep : InertiaGroupsSeparated) (hSO : InertiaRestrictionSurjective)
    {S : Set (HPlace k L)} {S' : Set (HPlace k' L')} {x : HPlace k L} {x' : HPlace k' L'}
    (hT : twTowHyp k L A l S) (hT' : twTowHyp k' L' A' l S')
    (hle : twT k L A l S ≤ twT k L A l (insert x S))
    (hle' : twT k' L' A' l S' ≤ twT k' L' A' l (insert x' S'))
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S')
    (hI : ∀ I : Subgroup (towerGaloisGroup₂ k L A l S),
      I ∈ towerInertiaGroupsOverSet l S ↔ I.map al.toMulEquiv.toMonoidHom ∈ towerInertiaGroupsOverSet l S')
    {r r' : ℕ} (Wc : Fin r → towerPlace k L A l (insert x S))
    (hWc1 : ∀ i, ∃ V ∈ S, (Wc i).1.comap (algebraMap L _) = V.1)
    (hWc2 : ∀ V ∈ S, ∃! i, (Wc i).1.comap (algebraMap L _) = V.1)
    (Wc' : Fin r' → towerPlace k' L' A' l (insert x' S'))
    (hWc1' : ∀ i, ∃ V ∈ S', (Wc' i).1.comap (algebraMap L' _) = V.1)
    (hWc2' : ∀ V ∈ S', ∃! i, (Wc' i).1.comap (algebraMap L' _) = V.1)
    (D D' : SdDatum l) (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (hr : D.r = r)
    (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S) (e' : D'.E ≃ₜ* towerGaloisGroup₂ k' L' A' l (insert x' S'))
    (hr' : D'.r = r') (eb' : DatumQuotientGroup D' ≃ₜ* towerGaloisGroup₂ k' L' A' l S')
    (hcomp : ∀ (g : D.E) (y : twT k L A l S) (y' : twT k L A l (insert x S)), (y' : A) = (y : A) →
      ((eb (g : DatumQuotientGroup D) y : twT k L A l S) : A) = ((e g y' : twT k L A l (insert x S)) : A))
    (hcomp' : ∀ (g : D'.E) (y : twT k' L' A' l S') (y' : twT k' L' A' l (insert x' S')),
      (y' : A') = (y : A') →
      ((eb' (g : DatumQuotientGroup D') y : twT k' L' A' l S') : A') =
        ((e' g y' : twT k' L' A' l (insert x' S')) : A'))
    (hstc : ∀ i, twStab (Wc i) =
      (Subgroup.zpowers (e (D.c (Fin.cast hr.symm i)))).topologicalClosure)
    (hstc' : ∀ i, twStab (Wc' i) =
      (Subgroup.zpowers (e' (D'.c (Fin.cast hr'.symm i)))).topologicalClosure) :
    ∃ eC : Fin D.r ≃ Fin D'.r, sdKeepsCusps D D' (eb.trans (al.trans eb'.symm)) eC := by
  haveI := hT.2.2.2.2.1
  haveI := hT'.2.2.2.2.1
  have hB := twTowHyp_twBase hT
  have hB' := twTowHyp_twBase hT'
  let U : Fin r → towerPlace k L A l S := fun i => restrictPlaceInsert hle (Wc i)
  let U' : Fin r' → towerPlace k' L' A' l S' := fun i => restrictPlaceInsert hle' (Wc' i)
  have hU1 : ∀ i, ∃ V ∈ S, (U i).1.comap (algebraMap L _) = V.1 := fun i => by
    simp only [U]; rw [restrictPlaceInsert_below]; exact hWc1 i
  have hU2 : ∀ V ∈ S, ∃! i, (U i).1.comap (algebraMap L _) = V.1 := fun V hV => by
    simp only [U, restrictPlaceInsert_below]; exact hWc2 V hV
  have hU1' : ∀ i, ∃ V ∈ S', (U' i).1.comap (algebraMap L' _) = V.1 := fun i => by
    simp only [U']; rw [restrictPlaceInsert_below]; exact hWc1' i
  have hU2' : ∀ V ∈ S', ∃! i, (U' i).1.comap (algebraMap L' _) = V.1 := fun V hV => by
    simp only [U', restrictPlaceInsert_below]; exact hWc2' V hV
  obtain ⟨f, hf, hfh⟩ := cusp_map_of_enumerations hTr hSep hT hT' al.toMulEquiv hI U hU1 hU2 U' hU1' hU2'
  obtain ⟨f', hf', -⟩ := cusp_map_of_enumerations hTr hSep hT' hT al.symm.toMulEquiv (fun I => by
      rw [hI (I.map al.symm.toMulEquiv.toMonoidHom)]
      have : (I.map al.symm.toMulEquiv.toMonoidHom).map al.toMulEquiv.toMonoidHom = I := by
        rw [Subgroup.map_map]; ext y
        exact ⟨fun ⟨z, hz, e⟩ => by
          rw [← e]; show al (al.symm z) ∈ I; rw [al.apply_symm_apply]; exact hz,
          fun hy => ⟨y, hy, al.apply_symm_apply y⟩⟩
      rw [this]) U' hU1' hU2' U hU1 hU2
  have hrr : r = r' := le_antisymm (by simpa using Fintype.card_le_of_injective f hf)
    (by simpa using Fintype.card_le_of_injective f' hf')
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp [hrr]⟩
  let eC : Fin D.r ≃ Fin D'.r :=
    (finCongr hr).trans ((Equiv.ofBijective f hbij).trans (finCongr hr'.symm))
  refine ⟨eC, ?_⟩
  choose h hh using hfh
  refine ⟨fun i => eb'.symm (h (Fin.cast hr i)), fun i => ?_⟩
  have hZ : ((generatorClosedSubgroup D (some i)).map (QuotientGroup.mk' (sdJ D))).map eb.toMulEquiv.toMonoidHom =
      twStab (U (Fin.cast hr i)) := by
    apply generatorClosedSubgroup_map_mk_eq_twStab hSO hB hle D e eb hcomp (some i) (Wc (Fin.cast hr i))
    rw [hstc]; rfl
  have hZ' : ((generatorClosedSubgroup D' (some (eC i))).map (QuotientGroup.mk' (sdJ D'))).map
      eb'.toMulEquiv.toMonoidHom = twStab (U' (f (Fin.cast hr i))) := by
    apply generatorClosedSubgroup_map_mk_eq_twStab hSO hB' hle' D' e' eb' hcomp' (some (eC i)) (Wc' (f (Fin.cast hr i)))
    rw [hstc']; rfl
  rw [map_trans3, hZ, hh, ← hZ', map_conj_equiv eb'.symm.toMulEquiv]
  congr 1
  exact subgroup_map_map_symm_continuousMulEquiv eb' _

end

end G
end PadicSections

end
