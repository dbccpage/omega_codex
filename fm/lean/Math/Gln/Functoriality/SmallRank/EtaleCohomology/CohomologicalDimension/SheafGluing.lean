import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.CohomologicalDimension.GaloisExtensionSpec
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
section site
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
theorem isSheaf_smallEtale_comp_forget (F : Sh Λ X) : Presieve.IsSheaf X.smallEtaleTopology (F.obj ⋙ forget _) :=
  (isSheaf_iff_isSheaf_of_type _ _).1 (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget _) F.2)
theorem section_ext_of_etale_cover (F : Sh Λ X) {Y : X.Etale} {ι : Type} {V : ι → X.Etale} (g : ∀ i, V i ⟶ Y)
    (hcov : ⋃ i, Set.range (g i).left = Set.univ) (a b : F.obj.obj (op Y))
    (h : ∀ i, F.obj.map (g i).op a = F.obj.map (g i).op b) : a = b := by
  have hS : Sieve.ofArrows V g ∈ X.smallEtaleTopology Y := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]; exact hcov
  have hsep := ((isSheaf_smallEtale_comp_forget F) _ hS).isSeparatedFor
  rw [← Presieve.isSeparatedFor_iff_generate] at hsep
  refine hsep.ext (fun Z f hf => ?_)
  obtain ⟨i⟩ := hf
  exact h i
theorem exists_section_glue_of_surjective_etale (F : Sh Λ X) {Y U : X.Etale} (f : U ⟶ Y) (hcov : Set.range f.left = Set.univ)
    (t : F.obj.obj (op U))
    (ht : ∀ (Z : X.Etale) (g₁ g₂ : Z ⟶ U), g₁ ≫ f = g₂ ≫ f → F.obj.map g₁.op t = F.obj.map g₂.op t) :
    ∃ s : F.obj.obj (op Y), F.obj.map f.op s = t := by
  have hS : Sieve.ofArrows (fun _ : PUnit.{1} => U) (fun _ => f) ∈ X.smallEtaleTopology Y := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.iUnion_const]; exact hcov
  have hsh := (isSheaf_smallEtale_comp_forget F) _ hS
  rw [← Presieve.isSheafFor_iff_generate, Presieve.ofArrows_pUnit, Presieve.isSheafFor_singleton] at hsh
  obtain ⟨s, hs, -⟩ := hsh t (fun p₁ p₂ h => ht _ p₁ p₂ h)
  exact ⟨s, hs⟩
end site
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
section fld
variable {E L : Type} [Field E] [Field L] [Algebra E L]
theorem etale_spm_algebraMap_of_isSeparable [FiniteDimensional E L] [Algebra.IsSeparable E L] : Etale (specMapOfRingHom₂ (algebraMap E L)) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  have : Algebra.FormallyEtale E L := Algebra.FormallyEtale.of_isSeparable E L
  have : Algebra.FinitePresentation E L :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale E L := ⟨inferInstance, inferInstance⟩
  exact RingHom.etale_algebraMap.2 this
theorem isFinite_spm_algebraMap [FiniteDimensional E L] : IsFinite (specMapOfRingHom₂ (algebraMap E L)) := by
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.2 inferInstance
theorem surjective_spm_algebraMap₂ : Surjective (specMapOfRingHom₂ (algebraMap E L)) :=
  ⟨fun x => ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
end fld
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
section gd
variable (E L : Type) [Field E] [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L]
instance etale_spec_fieldExtension : Etale (specMapOfRingHom₂ (algebraMap E L)) := etale_spm_algebraMap_of_isSeparable
instance isFinite_spec_fieldExtension : IsFinite (specMapOfRingHom₂ (algebraMap E L)) := isFinite_spm_algebraMap
instance surjective_spec_fieldExtension : Surjective (specMapOfRingHom₂ (algebraMap E L)) := surjective_spm_algebraMap₂
variable {E L}
theorem galois_exists_algEquiv_opens_comp_eq_spm {Y : SmallScheme₂} (g h : Y ⟶ Sp L) (w : g ≫ specMapOfRingHom₂ (algebraMap E L) = h ≫ specMapOfRingHom₂ (algebraMap E L))
    (y : Y) : ∃ (σ : L ≃ₐ[E] L) (W : Y.Opens), y ∈ W ∧ W.ι ≫ h = W.ι ≫ g ≫ specMapOfRingHom₂ (σ : L →+* L) := by
  let j := Y.fromSpecResidueField y
  let a := Spec.preimage (j ≫ g)
  let b := Spec.preimage (j ≫ h)
  have ha : Spec.map a = j ≫ g := Spec.map_preimage _
  have hb : Spec.map b = j ≫ h := Spec.map_preimage _
  have hab : CommRingCat.ofHom (algebraMap E L) ≫ a = CommRingCat.ofHom (algebraMap E L) ≫ b := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ha, hb, Category.assoc, Category.assoc, w]
  let _ : Algebra E (Y.residueField y) := (a.hom.comp (algebraMap E L)).toAlgebra
  let a' : L →ₐ[E] Y.residueField y := { a.hom with commutes' := fun r => rfl }
  let b' : L →ₐ[E] Y.residueField y := { b.hom with commutes' := fun r =>
    (congrArg (fun φ => φ.hom r) hab).symm }
  obtain ⟨σ, hσ⟩ := exists_algEquiv_eq_comp_of_normal a' b'
  have hbσ : b = CommRingCat.ofHom (σ : L →+* L) ≫ a := by
    ext x; exact congrArg (fun φ : L →ₐ[E] Y.residueField y => φ x) hσ
  have hy : j ≫ g ≫ specMapOfRingHom₂ (σ : L →+* L) = j ≫ h := by
    rw [← hb, hbσ, Spec.map_comp, ha, Category.assoc]
  obtain ⟨W, hW, hW'⟩ := exists_opens_comp_eq_of_residueField_eq (specMapOfRingHom₂ (algebraMap E L)) (g ≫ specMapOfRingHom₂ (σ : L →+* L)) h
    (by rw [Category.assoc, galois_spm_algEquiv_comp_spm_algebraMap, w]) y hy
  exact ⟨σ, W, hW, hW'.symm⟩
variable (E L) in
def extensionEtaleSpec : (Sp E).Etale := Scheme.Etale.mk (specMapOfRingHom₂ (algebraMap E L))
@[simp] theorem eh_extensionEtaleSpec : eh (extensionEtaleSpec E L) = specMapOfRingHom₂ (algebraMap E L) := rfl
def extensionEtaleSpecAut (σ : L ≃ₐ[E] L) : extensionEtaleSpec E L ⟶ extensionEtaleSpec E L := etaleHomMk (specMapOfRingHom₂ (σ : L →+* L)) (galois_spm_algEquiv_comp_spm_algebraMap σ)
variable (E L) in
def extensionEtaleSpecToTop : extensionEtaleSpec E L ⟶ top (Sp E) := (topTerm _).from _
@[simp] theorem extensionEtaleSpecToTop_left : (extensionEtaleSpecToTop E L).left = specMapOfRingHom₂ (algebraMap E L) := rfl
variable {Λ : Type} [CommRing Λ]
theorem section_eq_zero_of_map_extension_eq_zero (F : Sh Λ (Sp E)) (s : F.obj.obj (op (top (Sp E)))) (h : F.obj.map (extensionEtaleSpecToTop E L).op s = 0) :
    s = 0 :=
  section_ext_of_etale_cover F (fun _ : Unit => extensionEtaleSpecToTop E L) (by
    rw [Set.iUnion_const, extensionEtaleSpecToTop_left]; exact Set.range_eq_univ.2 (specMapOfRingHom₂ (algebraMap E L)).surjective) s 0
    (fun _ => by rw [h, map_zero])
theorem exists_section_of_galois_invariant (F : Sh Λ (Sp E)) (t : F.obj.obj (op (extensionEtaleSpec E L)))
    (ht : ∀ σ : L ≃ₐ[E] L, F.obj.map (extensionEtaleSpecAut σ).op t = t) : ∃ s, F.obj.map (extensionEtaleSpecToTop E L).op s = t := by
  refine exists_section_glue_of_surjective_etale F (extensionEtaleSpecToTop E L) (Set.range_eq_univ.2 (specMapOfRingHom₂ (algebraMap E L)).surjective) t
    (fun Z g₁ g₂ _ => ?_)
  have hw : g₁.left ≫ specMapOfRingHom₂ (algebraMap E L) = g₂.left ≫ specMapOfRingHom₂ (algebraMap E L) := by
    rw [← eh_extensionEtaleSpec, e_w, e_w]
  choose σ W hW hW' using fun z : Z.left => galois_exists_algEquiv_opens_comp_eq_spm g₁.left g₂.left hw z
  let V : Z.left → (Sp E).Etale := fun z => Scheme.Etale.mk ((W z).ι ≫ eh Z)
  let k : ∀ z, V z ⟶ Z := fun z => etaleHomMk (W z).ι rfl
  refine section_ext_of_etale_cover F k ?_ _ _ (fun z => ?_)
  · refine Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 ⟨z, ?_⟩
    show z ∈ Set.range (W z).ι
    rw [Scheme.Opens.range_ι]; exact hW z
  · have e1 : k z ≫ g₂ = (k z ≫ g₁) ≫ extensionEtaleSpecAut (σ z) := e_ext (by
      simp only [e_comp_left]; exact hW' z)
    have key : F.obj.map ((k z ≫ g₁) ≫ extensionEtaleSpecAut (σ z)).op t = F.obj.map (k z ≫ g₁).op t := by
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ht]
    rw [← e1] at key
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply] at key
    exact key.symm
end gd
end EtaleCohomologyTheory
end
end
