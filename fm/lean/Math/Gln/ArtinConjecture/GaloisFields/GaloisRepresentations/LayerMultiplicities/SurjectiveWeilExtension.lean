import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.layerMult
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)

def comp {x y z : LocalCorrespondence.LF} (e0 : LocalCorrespondence.Ext x y) (e1 : LocalCorrespondence.Ext y z) : LocalCorrespondence.Ext x z where
  f := e1.f.comp e0.f
  cont := e1.cont.comp e0.cont
  b := e0.b.trans e1.b
  comm := fun a => by simp [e0.comm, e1.comm]

theorem comp_over {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M] {v : RamanujanSelberg.Pl F} {u : RamanujanSelberg.Pl K} {x : RamanujanSelberg.Pl M}
    {e0 : LocalCorrespondence.Ext (lf v) (lf u)} {e1 : LocalCorrespondence.Ext (lf u) (lf x)} (h0 : e0.Over) (h1 : e1.Over) : (comp e0 e1).Over :=
  fun a => by
    show e1.f (e0.f _) = _
    rw [h0 a, IsScalarTower.algebraMap_apply F K M]
    exact h1 _

theorem over_down {F K : DworkFamily.St.Fld} [NumberField F] [NumberField K] (hFK : F ≤ K) {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K}
    (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : letI := ArtinGalois.alg hFK; e.Over) (k : DworkFamily.St.Qb →+* (lf v).Kb)
    (hk : RegularReciprocity.St.Over w (e.b.toRingHom.comp k)) : RegularReciprocity.St.Over v k := by
  let _ := ArtinGalois.alg hFK
  intro a
  apply e.b.injective
  rw [e.comm, he a]
  exact hk (algebraMap F K a)

theorem img_down {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (k : DworkFamily.St.Qb →+* x.Kb) (t : y.W) (t' : x.W) (hIm : e.Im t t')
    (g : DworkFamily.St.AbsGaloisRat) (h : ∀ z, e.b (k (g z)) = t.1.1 (e.b (k z))) : ∀ z, k (g z) = t'.1.1 (k z) := by
  intro z
  apply e.b.injective
  rw [h z, hIm]

theorem res_comp (hS : LocalCorrespondence.LocalDataNonempty) {x y z : LocalCorrespondence.LF} {n : ℕ} (e0 : LocalCorrespondence.Ext x y) (e1 : LocalCorrespondence.Ext y z) (e : LocalCorrespondence.Ext x z)
    (hb : ∀ a, e.b a = e1.b (e0.b a)) {X : LocalCorrespondence.WD x n} {U : LocalCorrespondence.WD y n} {U' : LocalCorrespondence.WD z n}
    (h0 : LocalCorrespondence.WD.IsRes e0 X U) (h1 : LocalCorrespondence.WD.IsRes e1 U U') : LocalCorrespondence.WD.IsRes e X U' := by
  obtain ⟨A, hAN, hA⟩ := h0
  obtain ⟨B, hBN, hB⟩ := h1
  refine ⟨B * A, ?_, ?_⟩
  · simp only [Units.val_mul]
    rw [← mul_assoc, hBN, mul_assoc, hAN, mul_assoc]
  · intro g'' g hg
    obtain ⟨g', hg'⟩ := (hS.2.1 y z e1 g'').exists
    have h0' : e0.Im g' g := by
      intro a
      apply e1.b.injective
      rw [hg', ← hb, hg, hb]
    simp only [Units.val_mul]
    rw [← mul_assoc, hB g'' g' hg', mul_assoc, hA g' g h0', mul_assoc]

def conjAlongExtension {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (hf : Function.Surjective e.f) :
    (x.Kb ≃ₐ[x.K] x.Kb) →* (y.Kb ≃ₐ[y.K] y.Kb) where
  toFun σ := AlgEquiv.ofRingEquiv (f := e.b.symm.trans (σ.toRingEquiv.trans e.b)) (fun a => by
    obtain ⟨a0, rfl⟩ := hf a
    simp only [RingEquiv.trans_apply]
    rw [← e.comm, RingEquiv.symm_apply_apply]
    rw [show σ.toRingEquiv (algebraMap x.K x.Kb a0) = algebraMap x.K x.Kb a0 from σ.commutes a0])
  map_one' := by ext z; simp
  map_mul' σ τ := by ext z; simp

theorem conjAlongExtension_apply {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (hf : Function.Surjective e.f) (σ : x.Kb ≃ₐ[x.K] x.Kb)
    (z : y.Kb) : conjAlongExtension e hf σ z = e.b (σ (e.b.symm z)) := rfl

theorem deg1_onto {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (hf : Function.Surjective e.f) (hq : x.q = y.q) (g : x.W) :
    ∃ g' : y.W, e.Im g' g := by
  let φ := MonoidHom.prodMap (conjAlongExtension e hf) (MonoidHom.id (Multiplicative ℤ))
  have hle : x.W ≤ Subgroup.comap φ y.W := by
    show Subgroup.closure _ ≤ Subgroup.comap φ (Subgroup.closure _)
    rw [Subgroup.closure_le]
    intro w hw
    apply Subgroup.subset_closure
    refine ⟨hw.1, fun ζ m hm hζ => ?_⟩
    show conjAlongExtension e hf w.1 ζ = ζ ^ y.q
    rw [conjAlongExtension_apply]
    have h0 : (e.b.symm ζ) ^ x.q ^ m = e.b.symm ζ := by
      apply e.b.injective
      rw [map_pow, RingEquiv.apply_symm_apply, hq, hζ]
    rw [hw.2 _ m hm h0, map_pow, RingEquiv.apply_symm_apply, hq]
  refine ⟨⟨φ g.1, hle g.2⟩, fun z => ?_⟩
  show e.b (g.1.1 z) = conjAlongExtension e hf g.1.1 (e.b z)
  rw [conjAlongExtension_apply, RingEquiv.symm_apply_apply]

theorem mult_onto (hR : ArtinGalois.CharacterMultiplicity.ResMult) {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (hon : ∀ g : x.W, ∃ g' : y.W, e.Im g' g)
    {n : ℕ} (V : LocalCorrespondence.WD x n) (U : LocalCorrespondence.WD y n) (hVU : LocalCorrespondence.WD.IsRes e V U) (μ : x.W →* ℂˣ) (μ' : y.W →* ℂˣ)
    (hμ : IsOpen {g | μ g = 1}) (hμμ' : ∀ g' g, e.Im g' g → μ' g' = μ g) : mult U μ' = mult V μ := by
  rw [hR x y e n V U hVU (fun g h => hon _) μ μ' hμ hμμ']
  have hS : {α : x.W →* ℂˣ | IsOpen {g | α g = 1} ∧ ∀ g' g, e.Im g' g → α g = 1} = {1} := by
    ext α
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, h⟩
      ext g
      obtain ⟨g', hg'⟩ := hon g
      simp [h g' g hg']
    · rintro rfl
      simp
  rw [hS, finsum_mem_singleton]
  congr 1
  ext g
  simp

end ArtinGaloisProofs.layerMult
