import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.CharacterExtension
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.Lift
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
import Gln.ArtinConjecture.GaloisFields.LocalFields.CharacterExtension.AbelianQuotient
set_option autoImplicit false
open NumberField DworkFamily.St
open LocalCorrespondence (lf)
noncomputable section
namespace ArtinGaloisProofs.charExt
open LocalCorrespondence

def ecomp {x y z : LF} (e₁ : Ext x y) (e₂ : Ext y z) : Ext x z where
  f := e₂.f.comp e₁.f
  cont := e₂.cont.comp e₁.cont
  b := e₁.b.trans e₂.b
  comm := fun a => by
    show e₂.b (e₁.b _) = _
    rw [e₁.comm, e₂.comm]; rfl

theorem im_mul {x y : LF} {e : Ext x y} {a' b' : y.W} {a b : x.W} (ha : e.Im a' a) (hb : e.Im b' b) :
    e.Im (a' * b') (a * b) := fun z => by
  show e.b (a.1.1 (b.1.1 z)) = a'.1.1 (b'.1.1 (e.b z))
  rw [ha, hb]

theorem im_one {x y : LF} (e : Ext x y) : e.Im 1 1 := fun _ => rfl

theorem im_inv {x y : LF} {e : Ext x y} {a' : y.W} {a : x.W} (ha : e.Im a' a) : e.Im a'⁻¹ a⁻¹ := fun z => by
  show e.b (a.1.1.symm z) = a'.1.1.symm (e.b z)
  apply a'.1.1.injective
  rw [AlgEquiv.apply_symm_apply, ← ha, AlgEquiv.apply_symm_apply]

def WeilGroupImage {x y : LF} (e : Ext x y) : Subgroup x.W where
  carrier := {g | ∃ g', e.Im g' g}
  mul_mem' := fun ⟨a', ha⟩ ⟨b', hb⟩ => ⟨a' * b', im_mul ha hb⟩
  one_mem' := ⟨1, im_one e⟩
  inv_mem' := fun ⟨a', ha⟩ => ⟨a'⁻¹, im_inv ha⟩

theorem im_desc {x y z : LF} {e₁ : Ext x y} {e₂ : Ext y z} {g'' : z.W} {g' : y.W} {g : x.W}
    (h3 : (ecomp e₁ e₂).Im g'' g) (h1 : e₁.Im g' g) : e₂.Im g'' g' := fun t => by
  obtain ⟨s, rfl⟩ := e₁.b.surjective t
  rw [← h1]
  exact h3 s

theorem img_mul {F : Fld} [NumberField F] {u : RamanujanSelberg.Pl F} {i : Qb →+* (lf u).Kb} {a b : (lf u).W} {γ δ : AbsGaloisRat}
    (ha : RegularReciprocity.St.IsWeilGroupImage i a γ) (hb : RegularReciprocity.St.IsWeilGroupImage i b δ) : RegularReciprocity.St.IsWeilGroupImage i (a * b) (γ * δ) := fun z => by
  show i (γ (δ z)) = a.1.1 (b.1.1 (i z))
  rw [ha, hb]

theorem img_inv {F : Fld} [NumberField F] {u : RamanujanSelberg.Pl F} {i : Qb →+* (lf u).Kb} {a : (lf u).W} {γ : AbsGaloisRat}
    (ha : RegularReciprocity.St.IsWeilGroupImage i a γ) : RegularReciprocity.St.IsWeilGroupImage i a⁻¹ γ⁻¹ := fun z => by
  show i (γ.symm z) = a.1.1.symm (i z)
  apply a.1.1.injective
  rw [AlgEquiv.apply_symm_apply, ← ha, AlgEquiv.apply_symm_apply]

theorem comp_over {F E E' : Fld} [NumberField F] [NumberField E] [NumberField E'] (hFE : F ≤ E) (hEE' : E ≤ E')
    {u : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl E} {w' : RamanujanSelberg.Pl E'} {e₁ : Ext (lf u) (lf w)} {e₂ : Ext (lf w) (lf w')}
    (h1 : (letI := ArtinGalois.alg hFE; e₁.Over)) (h2 : (letI := ArtinGalois.alg hEE'; e₂.Over)) :
    (letI := ArtinGalois.alg (hFE.trans hEE'); (ecomp e₁ e₂).Over) := fun a => by
  show e₂.f (e₁.f _) = _
  rw [h1 a]
  exact h2 _

theorem under_comp {F E E' : Fld} [NumberField F] [NumberField E] [NumberField E'] (hFE : F ≤ E) (hEE' : E ≤ E')
    {u : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl E} {w' : RamanujanSelberg.Pl E'} (h1 : (letI := ArtinGalois.alg hFE; w.under (𝓞 F) = u))
    (h2 : (letI := ArtinGalois.alg hEE'; w'.under (𝓞 E) = w)) : (letI := ArtinGalois.alg (hFE.trans hEE'); w'.under (𝓞 F) = u) := by
  letI := ArtinGalois.alg hFE
  letI := ArtinGalois.alg hEE'
  letI := ArtinGalois.alg (hFE.trans hEE')
  have : IsScalarTower F E E' := IsScalarTower.of_algebraMap_eq fun a => rfl
  have : IsScalarTower (𝓞 F) (𝓞 E) (𝓞 E') :=
    IsScalarTower.of_algebraMap_eq fun a => RingOfIntegers.ext (IsScalarTower.algebraMap_apply F E E' a)
  rw [← h1, ← h2]
  apply IsDedekindDomain.HeightOneSpectrum.ext
  exact (Ideal.under_under w'.asIdeal).symm

theorem prim (E' : Fld) [NumberField E'] : ∃ θ : Qb, E' = IntermediateField.adjoin ℚ {θ} := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ E'
  refine ⟨θ, le_antisymm (fun y hy => ?_) (IntermediateField.adjoin_simple_le_iff.2 θ.2)⟩
  have hs : (DivisionRing.toRatAlgebra : Algebra ℚ E') = (IntermediateField.algebra' E' : Algebra ℚ E') :=
    Subsingleton.elim _ _
  rw [hs] at hθ
  have h1 : (⟨y, hy⟩ : E') ∈ @IntermediateField.adjoin ℚ _ E' _ (IntermediateField.algebra' E') {θ} :=
    hθ ▸ IntermediateField.mem_top
  have h2 : y ∈ IntermediateField.map E'.val (@IntermediateField.adjoin ℚ _ E' _ (IntermediateField.algebra' E') {θ}) :=
    (IntermediateField.mem_map _).2 ⟨_, h1, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
  exact h2

end ArtinGaloisProofs.charExt
