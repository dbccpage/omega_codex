import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Models
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RelativeAlgebraicClosure
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.IndependenceOverRationalField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.LinearDisjointness
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.SeparatingElement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem linearIndependent_algebraMap_constants (hM : UltralimitFunctionField.IsModel k1 KK F1 F) (J : Type) (e : J → KK)
    (he : LinearIndependent k1 e) :
    LinearIndependent F1 (fun j => algebraMap KK F (e j)) := by
  classical
  obtain ⟨hk1, hKK, hF1, hF, htop, t0, ht0⟩ := hM
  have := hk1
  obtain ⟨x, hx, hsep⟩ := exists_separating_transcendental₂ hF1
  let f : F1 →ₐ[k1] F := IsScalarTower.toAlgHom k1 F1 F
  let L1 := IntermediateField.adjoin k1 ({x} : Set F1)
  let K : IntermediateField k1 F := IntermediateField.adjoin k1 ({f x} : Set F)
  have hmap : L1.map f = K := by
    simp only [L1, K, IntermediateField.adjoin_map, Set.image_singleton]
  let e1 : L1 ≃+* K :=
    ((IntermediateField.equivMap L1 f).trans (IntermediateField.equivOfEq hmap)).toRingEquiv
  have he1 : ∀ c : L1, ((e1 c : K) : F) = f c := fun c => rfl
  have hKB : ∀ c : K, algebraMap K F c ∈ (algebraMap F1 F).fieldRange := by
    intro c
    refine RingHom.mem_fieldRange.2 ⟨(e1.symm c : F1), ?_⟩
    have := he1 (e1.symm c)
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
  let B : IntermediateField K F := (algebraMap F1 F).fieldRange.toIntermediateField hKB
  let g2 : F1 →+* B := (algebraMap F1 F).codRestrict B
    (fun y => RingHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have hg2 : Function.Bijective g2 := by
    constructor
    · intro a b hab
      exact (algebraMap F1 F).injective (congrArg Subtype.val hab)
    · rintro ⟨z, hz⟩
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hz
      exact ⟨y, rfl⟩
  let e2 : F1 ≃+* B := RingEquiv.ofBijective g2 hg2
  have hcomp : (algebraMap K B).comp (e1 : L1 →+* K) = (e2 : F1 →+* B).comp (algebraMap L1 F1) := by
    ext c
    rfl
  have : Algebra.IsSeparable K B := Algebra.IsSeparable.of_equiv_equiv e1 e2 hcomp
  have hKT : ∀ c : K, (c : F) ∈ IntermediateField.adjoin KK ({f x} : Set F) := by
    intro c
    have hle : K ≤ (IntermediateField.adjoin KK ({f x} : Set F)).restrictScalars k1 :=
      IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self KK (f x))
    exact hle c.2
  have hxKK : Transcendental KK (f x) := by
    intro halg
    have h1 : IsIntegral K ((e2 t0 : B) : F) :=
      ((Algebra.IsSeparable.isSeparable K (e2 t0)).isIntegral).map (IsScalarTower.toAlgHom K B F)
    obtain ⟨p, hpm, hp⟩ := h1
    let ι : K →+* IntermediateField.adjoin KK ({f x} : Set F) :=
      { toFun := fun c => ⟨c, hKT c⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have h2 : IsAlgebraic (IntermediateField.adjoin KK ({f x} : Set F)) (algebraMap F1 F t0) := by
      refine ⟨p.map ι, (hpm.map ι).ne_zero, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hp
    have : Algebra.IsAlgebraic KK (IntermediateField.adjoin KK ({f x} : Set F)) :=
      IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    exact ht0 (h2.restrictScalars KK)
  let A : IntermediateField K F := IntermediateField.adjoin K (Set.range (algebraMap KK F))
  have hAle : ∀ a ∈ A, a ∈ IntermediateField.adjoin KK ({f x} : Set F) := by
    intro a ha
    have ha' : a ∈ A.toSubfield := ha
    rw [IntermediateField.adjoin_toSubfield] at ha'
    refine (Subfield.closure_le.2 ?_) ha'
    rintro y (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · exact hKT c
    · exact (IntermediateField.adjoin KK ({f x} : Set F)).algebraMap_mem c
  have hA : ∀ a : A, IsIntegral K a → a ∈ Set.range (algebraMap K A) := by
    intro a ha
    have h1 : IsIntegral K (a : F) := ha.map (IsScalarTower.toAlgHom K A F)
    have h2 := mem_adjoin_of_isIntegral_of_mem_adjoin_extension (k := k1) (K := KK) (E := F) hxKK (hAle a a.2) h1
    exact ⟨⟨a, h2⟩, Subtype.ext rfl⟩
  have hLD : B.LinearDisjoint A := linearDisjoint_of_isSeparable_of_algClosedIn A hA B
  have h1 := linearIndependent_over_adjoin_transcendental (k := k1) hxKK e he
  let a : J → A := fun j => ⟨algebraMap KK F (e j), IntermediateField.subset_adjoin K _ ⟨e j, rfl⟩⟩
  have h2 : LinearIndependent K a := LinearIndependent.of_comp (A.val.toLinearMap) h1
  have h3 := hLD.linearIndependent_right h2
  rw [linearIndependent_iff'] at h3 ⊢
  intro s g hg i hi
  have h4 := h3 s (fun j => e2 (g j)) (by
    refine Eq.trans ?_ hg
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def]
    rfl) i hi
  exact e2.injective (by rw [h4, map_zero])

theorem linearIndependent_algebraMap_model (hM : UltralimitFunctionField.IsModel k1 KK F1 F) (ι : Type) (b : ι → F1)
    (hb : LinearIndependent k1 b) :
    LinearIndependent KK (fun i => algebraMap F1 F (b i)) := by
  classical
  let AK := (IsScalarTower.toAlgHom k1 KK F).fieldRange
  let iso := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k1 KK F)
  let bas := Module.Basis.ofVectorSpace k1 AK
  have hbas : LinearIndependent k1 (fun j => iso.symm (bas j)) :=
    bas.linearIndependent.map' iso.symm.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
  have h1 := linearIndependent_algebraMap_constants hM _ _ hbas
  have hval : ∀ j, (AK.val (bas j) : F) = algebraMap KK F (iso.symm (bas j)) := by
    intro j
    have := congrArg Subtype.val (iso.apply_symm_apply (bas j))
    exact this.symm
  have hLD : AK.LinearDisjoint F1 := IntermediateField.LinearDisjoint.of_basis_left bas (by
    have e : (AK.val ∘ bas) = fun j => algebraMap KK F (iso.symm (bas j)) := funext hval
    rw [e]
    exact h1)
  have hLD2 := hLD.symm'
  let iso2 := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k1 F1 F)
  have ha : LinearIndependent k1 (fun i => iso2 (b i)) :=
    hb.map' iso2.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
  exact hLD2.linearIndependent_left ha

end G
end PadicSections
