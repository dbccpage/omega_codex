import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.FieldLatticeInvariance
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.TranscendenceDegreeCompositum
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.RelativeTranscendenceDegree

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace GenericPointBaseChange

open IntermediateField Cardinal

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem alg_hom_mono {F F' : Type} [Field F] [Field F'] [Algebra F Ω] [Algebra F' Ω] (f : F →+* F')
    (hf : ∀ x, algebraMap F' Ω (f x) = algebraMap F Ω x) {y : Ω} (hy : IsAlgebraic F y) :
    IsAlgebraic F' y := by
  let _ : Algebra F F' := f.toAlgebra
  have : IsScalarTower F F' Ω := IsScalarTower.of_algebraMap_eq (fun x => (hf x).symm)
  exact hy.extendScalars f.injective

theorem base_change (L L' E : IntermediateField K Ω) (hLL : L ≤ L') :
    Algebra.trdeg K ↥(L' ⊔ E) + Algebra.trdeg K L ≤ Algebra.trdeg K L' + Algebra.trdeg K ↥(L ⊔ E) := by
  let E' : IntermediateField L Ω := adjoin L (E : Set Ω)
  obtain ⟨s, hs, -, has⟩ := PadicSections.G.TranscendenceDegreeSupBound.basis_set E'
  let G : IntermediateField K Ω := L' ⊔ adjoin K s
  have hsub : ∀ x ∈ adjoin L s, x ∈ G := by
    intro x hx
    have : x ∈ (adjoin L s).restrictScalars K := hx
    rw [restrictScalars_adjoin_eq_sup] at this
    exact (sup_le_sup_right (show L ≤ L' from hLL) _) this
  let f : ↥(adjoin L s) →+* ↥G :=
    { toFun := fun x => ⟨x.1, hsub x.1 x.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let Y := (algebraicClosure G Ω).restrictScalars K
  have hle : L' ⊔ E ≤ Y := by
    refine sup_le (fun y hy => ?_) (fun y hy => ?_)
    · rw [mem_restrictScalars, mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨y, (le_sup_left : L' ≤ G) hy⟩ : ↥G)
    · rw [mem_restrictScalars, mem_algebraicClosure_iff]
      exact alg_hom_mono f (fun _ => rfl) (has y (subset_adjoin L _ hy))
  have h1 : Algebra.trdeg K ↥(L' ⊔ E) ≤ Algebra.trdeg K L' + Algebra.trdeg L E' :=
    calc Algebra.trdeg K ↥(L' ⊔ E) ≤ Algebra.trdeg K Y := PadicSections.G.TranscendenceDegreeSupBound.trdeg_mono hle
      _ = Algebra.trdeg K G := PadicSections.G.TranscendenceDegreeSupBound.trdeg_cl_eq G
      _ ≤ Algebra.trdeg K L' + Algebra.trdeg K ↥(adjoin K s) := PadicSections.G.TranscendenceDegreeSupBound.trdeg_sup_le _ _
      _ ≤ Algebra.trdeg K L' + #s := add_le_add le_rfl (PadicSections.G.TranscendenceDegreeSupBound.trdeg_adjoin_le s)
      _ ≤ _ := add_le_add le_rfl hs
  have h2 := PadicSections.G.RelativeTranscendenceDegree.trdeg_rel L E
  rw [h2]
  calc Algebra.trdeg K ↥(L' ⊔ E) + Algebra.trdeg K L
      ≤ Algebra.trdeg K L' + Algebra.trdeg L E' + Algebra.trdeg K L := add_le_add h1 le_rfl
    _ = _ := by rw [add_assoc, add_comm (Algebra.trdeg L E')]

theorem gen_down {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}
    (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (L L' : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (hL' : IsAlgClosedFiniteTrdeg L')
    (hLL : L ≤ L') (X : T.M) (hX : T.Gen h L' X) : T.Gen h L X := by
  rw [ThetaProductGenericPoints.gen_iff T h L' hL'.2] at hX
  rw [ThetaProductGenericPoints.gen_iff T h L hL.2]
  have hb := base_change L L' (T.fl X) hLL
  have hu := ThetaProductPointSplitting.sum_bound L (T.fl X) h (hT.o5b X)
  rw [hX] at hb
  obtain ⟨l0, hl0⟩ := Cardinal.lt_aleph0.1 hL.2
  obtain ⟨l1, hl1⟩ := Cardinal.lt_aleph0.1 hL'.2
  have hafin : Algebra.trdeg K ↥(L ⊔ T.fl X) < ℵ₀ :=
    hu.trans_lt (by rw [hl0]; exact_mod_cast Cardinal.natCast_lt_aleph0)
  obtain ⟨a0, ha0⟩ := Cardinal.lt_aleph0.1 hafin
  rw [hl0, ha0] at hu ⊢
  rw [hl0, hl1, ha0] at hb
  have e1 : a0 ≤ l0 + h := by exact_mod_cast hu
  have e2 : l1 + h + l0 ≤ l1 + a0 := by exact_mod_cast hb
  exact_mod_cast (by omega : a0 = l0 + h)

end GenericPointBaseChange

end PadicSections.G.ThetaVarieties
