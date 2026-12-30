import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.Compositum
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.PlacesPreserved
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.InversePreservesPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerAutomorphisms.TowerStable
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem twisted_aut_preserves_tower (hIo : TowerEmbeddingExists) (k L A F AA : Type) [Field k] [Field L] [Algebra k L]
    [Field A] [Algebra L A] [Algebra k A] [IsScalarTower k L A] [Field F] [Algebra A F]
    [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ) (hB : IsBaseChangeFunctionField k L A F) (hAA : IsAlgClosed AA) (halg : Algebra.IsAlgebraic F AA)
    (hl : l.Prime) (hlk : (l : k) ≠ 0) (S : Set (HPlace k L)) (hS : S.Finite)
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (si : A ≃+* A) (h : twT k L A l S ≃+* twT k L A l S)
    (hLh : ∀ a : L, ∃ a' : L, si (algebraMap L A a) = algebraMap L A a' ∧
        h (algebraMap L _ a) = algebraMap L _ a')
    (hLhs : ∀ a : L, ∃ a' : L, si.symm (algebraMap L A a) = algebraMap L A a' ∧
        h.symm (algebraMap L _ a) = algebraMap L _ a')
    (hk : ∀ c : k, ∃ c' : k, si (algebraMap k A c) = algebraMap k A c')
    (hks : ∀ c : k, ∃ c' : k, si.symm (algebraMap k A c) = algebraMap k A c')
    (hSS : ∀ V ∈ S, ∀ V' : HPlace k L, (∀ a a' : L, si (algebraMap L A a) = algebraMap L A a' →
        (a ∈ V.1 ↔ a' ∈ V'.1)) → V' ∈ S) :
    ∃ τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ y, τ (io y) = io (h y)) ∧ ∀ b : A, τ (algebraMap F _ (algebraMap A F b)) =
        algebraMap F _ (algebraMap A F (si b)) := by
  obtain ⟨σF, hσFA, σL, hσLA, hσFL⟩ := exists_functionField_aut_of_closure_aut hB si (fun a => (hLh a).imp fun _ h => h.1)
    (fun a => (hLhs a).imp fun _ h => h.1) hk hks
  have hh : ∀ a : L, h (algebraMap L (twT k L A l S) a) = algebraMap L _ (σL a) := by
    intro a
    obtain ⟨a', h1, h2⟩ := hLh a
    have : a' = σL a := (algebraMap L A).injective (by rw [hσLA, h1])
    rw [h2, this]
  obtain ⟨τ, hτF, hτio⟩ := exists_twisted_aut_compositum hIo l hB hAA halg hl hlk S hS io hio σF σL hσFL h hh
  have hσLAs : ∀ a : L, algebraMap L A (σL.symm a) = si.symm (algebraMap L A a) := by
    intro a
    apply si.injective
    rw [← hσLA, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  have hσFAs : ∀ a : A, σF.symm (algebraMap A F a) = algebraMap A F (si.symm a) := by
    intro a; apply σF.injective; rw [hσFA]; simp
  have hσFLs : ∀ a : L, σF.symm (algebraMap L F a) = algebraMap L F (σL.symm a) := by
    intro a; apply σF.injective; rw [hσFL]; simp
  have hσk : ∀ c : k, ∃ c' : k, σL (algebraMap k L c) = algebraMap k L c' := by
    intro c
    obtain ⟨c', hc'⟩ := hk c
    refine ⟨c', (algebraMap L A).injective ?_⟩
    rw [hσLA, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hc']
  have hσks : ∀ c : k, ∃ c' : k, σL.symm (algebraMap k L c) = algebraMap k L c' := by
    intro c
    obtain ⟨c', hc'⟩ := hks c
    refine ⟨c', (algebraMap L A).injective ?_⟩
    rw [hσLAs, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hc']
  have hSf : ∀ V0 ∈ S, PlaceComapAut σL.symm hσks V0 ∈ S := by
    intro V0 hV0
    refine hSS V0 hV0 _ fun a a' ha => ?_
    have : a' = σL a := (algebraMap L A).injective (by rw [hσLA, ha])
    rw [placeComapAut_mem, this, RingEquiv.symm_apply_apply]
  have hSb := placeComapAut_mem_of_symm_mem S hS σL hσks hσk hSf
  have mem1 : ∀ x ∈ twT A F AA l (ConstantAndGenericPlaces k L A F S), τ x ∈ twT A F AA l (ConstantAndGenericPlaces k L A F S) := by
    refine ringEquiv_apply_mem_tower (k := A) (L := F) (A := AA) l _ τ (fun y => ⟨σF y, hτF y⟩)
      (fun y => ⟨σF.symm y, τ.injective (by rw [RingEquiv.apply_symm_apply, hτF,
        RingEquiv.apply_symm_apply])⟩)
      (fun c => ⟨si c, by rw [hτF, hσFA]⟩) ?_
    intro V hV
    refine ⟨PlaceComapAut σF.symm (fun c => ⟨si.symm c, hσFAs c⟩) V,
      placeComapAut_mem_constantAndGenericPlaces S σF.symm si.symm σL.symm hσFAs hσFLs (fun a => (hσLAs a).symm) hσks hSf V hV,
      fun y z hyz => ?_⟩
    have : z = σF y := (algebraMap F AA).injective (by rw [← hyz, hτF])
    rw [placeComapAut_mem, this, RingEquiv.symm_apply_apply]
  have mem2 : ∀ x ∈ twT A F AA l (ConstantAndGenericPlaces k L A F S), τ.symm x ∈ twT A F AA l (ConstantAndGenericPlaces k L A F S) := by
    refine ringEquiv_apply_mem_tower (k := A) (L := F) (A := AA) l _ τ.symm
      (fun y => ⟨σF.symm y, τ.injective (by rw [RingEquiv.apply_symm_apply, hτF,
        RingEquiv.apply_symm_apply])⟩)
      (fun y => ⟨σF y, by rw [RingEquiv.symm_symm, hτF]⟩)
      (fun c => ⟨si.symm c, τ.injective (by rw [RingEquiv.apply_symm_apply, hτF, hσFA,
        RingEquiv.apply_symm_apply])⟩) ?_
    intro V hV
    refine ⟨PlaceComapAut σF (fun c => ⟨si c, hσFA c⟩) V,
      placeComapAut_mem_constantAndGenericPlaces S σF si σL hσFA hσFL (fun a => (hσLA a).symm) hσk hSb V hV,
      fun y z hyz => ?_⟩
    have : σF z = y := (algebraMap F AA).injective (by rw [← hτF, ← hyz, RingEquiv.apply_symm_apply])
    rw [placeComapAut_mem, this]
  let τM : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S) :=
    { toFun := fun x => ⟨τ x, mem1 x x.2⟩
      invFun := fun x => ⟨τ.symm x, mem2 x x.2⟩
      left_inv := fun x => Subtype.ext (τ.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (τ.apply_symm_apply x)
      map_mul' := fun x y => Subtype.ext (map_mul τ (x : AA) y)
      map_add' := fun x y => Subtype.ext (map_add τ (x : AA) y) }
  refine ⟨τM, fun y => Subtype.ext (hτio y), fun b => Subtype.ext ?_⟩
  show τ (algebraMap F AA (algebraMap A F b)) = algebraMap F AA (algebraMap A F (si b))
  rw [hτF, hσFA]

end G
end PadicSections
