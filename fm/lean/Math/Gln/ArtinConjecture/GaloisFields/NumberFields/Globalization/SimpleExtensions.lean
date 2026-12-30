import Gln.ArtinConjecture.GaloisFields.LocalFields.KrasnerGlobalization.NumberFieldModel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.ExtensionComposition
import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.WeilNormUnderExtension
set_option autoImplicit false
open NumberField Polynomial
open scoped IntermediateField
noncomputable section
namespace ArtinGaloisProofs.globN
open LocalCorrespondence LocalCorrespondence.LF

def comp {x y z : LF} (e0 : Ext x y) (e1 : Ext y z) : Ext x z where
  f := e1.f.comp e0.f
  cont := e1.cont.comp e0.cont
  b := e0.b.trans e1.b
  comm := fun a => by
    show e1.b (e0.b (algebraMap _ _ a)) = algebraMap _ _ (e1.f (e0.f a))
    rw [e0.comm, e1.comm]

theorem comp_b {x y z : LF} (e0 : Ext x y) (e1 : Ext y z) (t : x.Kb) : (comp e0 e1).b t = e1.b (e0.b t) := rfl

def idE (x : LF) : Ext x x where
  f := RingHom.id _
  cont := continuous_id
  b := RingEquiv.refl _
  comm := fun _ => rfl

theorem f_eq_of_b {x y : LF} (e e' : Ext x y) (h : ∀ t, e.b t = e'.b t) (a : x.K) : e.f a = e'.f a := by
  apply (algebraMap y.K y.Kb).injective
  rw [← e.comm, ← e'.comm, h]

theorem ext_of_sub {x y z : LF} (j : Ext x y) (e : Ext x z)
    (hsub : ∀ b : y.K, ∃ c : z.K, e.b.symm (algebraMap z.K z.Kb c) = j.b.symm (algebraMap y.K y.Kb b)) :
    ∃ c : Ext y z, ∀ t, c.b t = e.b (j.b.symm t) := by
  classical
  let B : y.Kb ≃+* z.Kb := j.b.symm.trans e.b
  have hmem : ∀ b : y.K, B (algebraMap y.K y.Kb b) ∈ (algebraMap z.K z.Kb).range := by
    intro b
    obtain ⟨c, hc⟩ := hsub b
    refine ⟨c, ?_⟩
    show algebraMap z.K z.Kb c = e.b (j.b.symm (algebraMap y.K y.Kb b))
    rw [← hc, RingEquiv.apply_symm_apply]
  let R : z.K ≃+* (algebraMap z.K z.Kb).range :=
    RingEquiv.ofBijective (algebraMap z.K z.Kb).rangeRestrict
      ⟨fun a b h => (algebraMap z.K z.Kb).injective (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let φ : y.K →+* z.Kb := B.toRingHom.comp (algebraMap y.K y.Kb)
  let f : y.K →+* z.K := R.symm.toRingHom.comp (φ.codRestrict _ hmem)
  have hf : ∀ b, algebraMap z.K z.Kb (f b) = B (algebraMap y.K y.Kb b) := by
    intro b
    have := R.apply_symm_apply (φ.codRestrict _ hmem b)
    exact congrArg Subtype.val this
  have hfj : ∀ a : x.K, f (j.f a) = e.f a := by
    intro a
    apply (algebraMap z.K z.Kb).injective
    rw [hf, ← j.comm, ← e.comm]
    show e.b (j.b.symm (j.b _)) = _
    rw [RingEquiv.symm_apply_apply]
  have hcont : Continuous f := by
    letI : NontriviallyNormedField x.K := ArtinGaloisProofs.DescentAtP.nontriviallyNormedFieldStructure x.v
    letI := j.f.toAlgebra
    letI := e.f.toAlgebra
    haveI : ContinuousSMul x.K y.K := ⟨(j.cont.comp continuous_fst).mul continuous_snd⟩
    haveI : ContinuousSMul x.K z.K := ⟨(e.cont.comp continuous_fst).mul continuous_snd⟩
    haveI : FiniteDimensional x.K y.K := ArtinGaloisProofs.InducedConductorBound.f_fin j
    let L : y.K →ₗ[x.K] z.K :=
      { toFun := f
        map_add' := map_add f
        map_smul' := fun c b => by
          show f (j.f c * b) = e.f c * f b
          rw [map_mul, hfj] }
    exact L.continuous_of_finiteDimensional
  exact ⟨⟨f, hcont, B, fun b => (hf b).symm⟩, fun t => rfl⟩

theorem ext_inv {x y : LF} (d : Ext x y) (hs : Function.Surjective d.f) :
    ∃ c : Ext y x, ∀ t, c.b t = d.b.symm t := by
  obtain ⟨c, hc⟩ := ext_of_sub d (idE x) fun b => by
    obtain ⟨a, rfl⟩ := hs b
    refine ⟨a, ?_⟩
    show algebraMap x.K x.Kb a = d.b.symm (algebraMap y.K y.Kb (d.f a))
    rw [← d.comm, RingEquiv.symm_apply_apply]
  exact ⟨c, fun t => hc t⟩

theorem gen_sub {x y : LF} (j : Ext x y) :
    ∃ a0 : x.Kb, ∀ b : y.K, j.b.symm (algebraMap y.K y.Kb b) ∈ x.K⟮a0⟯ := by
  have := LocalCorrespondence.KrasnerRootRange.charZero x
  letI := j.f.toAlgebra
  haveI : FiniteDimensional x.K y.K := ArtinGaloisProofs.InducedConductorBound.f_fin j
  obtain ⟨a, ha⟩ := Field.exists_primitive_element x.K y.K
  let φ : y.K →ₐ[x.K] x.Kb :=
    { j.b.symm.toRingHom.comp (algebraMap y.K y.Kb) with
      commutes' := fun c => by
        show j.b.symm (algebraMap y.K y.Kb (j.f c)) = algebraMap x.K x.Kb c
        rw [← j.comm, RingEquiv.symm_apply_apply] }
  refine ⟨φ a, fun b => ?_⟩
  have hb : b ∈ x.K⟮a⟯ := ha ▸ IntermediateField.mem_top
  have : φ b ∈ (x.K⟮a⟯).map φ := ⟨b, hb, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at this
  exact this

theorem adj_sub {x z : LF} (e : Ext x z) (c0 : z.K) (t : x.Kb)
    (ht : t ∈ x.K⟮e.b.symm (algebraMap z.K z.Kb c0)⟯) : ∃ c : z.K, e.b.symm (algebraMap z.K z.Kb c) = t := by
  letI := e.f.toAlgebra
  let ψ : z.K →ₐ[x.K] x.Kb :=
    { e.b.symm.toRingHom.comp (algebraMap z.K z.Kb) with
      commutes' := fun c => by
        show e.b.symm (algebraMap z.K z.Kb (e.f c)) = algebraMap x.K x.Kb c
        rw [← e.comm, RingEquiv.symm_apply_apply] }
  have hle : x.K⟮e.b.symm (algebraMap z.K z.Kb c0)⟯ ≤ ψ.fieldRange :=
    IntermediateField.adjoin_simple_le_iff.2 ⟨c0, rfl⟩
  obtain ⟨c, hc⟩ := AlgHom.mem_fieldRange.1 (hle ht)
  exact ⟨c, hc⟩

end ArtinGaloisProofs.globN
