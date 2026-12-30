import Gln.Functoriality.SmallRank.EtaleCohomology.CohomologicalDimension.SheafGluing
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.SheafOfUnits
import Mathlib
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.GlobalSections
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
theorem exists_etale_local_lift_of_epi {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {I Q : Sh Λ X} (g : I ⟶ Q) [Epi g] (U : X.Etale)
    (q : Q.obj.obj (op U)) (y : U.left) : ∃ (V : X.Etale) (a : V ⟶ U) (_ : V.left) (i : I.obj.obj (op V)),
      g.hom.app (op V) i = Q.obj.map a.op q := by
  have h : Sheaf.IsLocallySurjective g := (Sheaf.isLocallySurjective_iff_epi' _ g).2 inferInstance
  obtain ⟨V, a, ⟨i, hi⟩, v, -⟩ := gm_cov_pt (Presheaf.imageSieve_mem X.smallEtaleTopology g.hom q) y
  exact ⟨V, a, v, i, hi⟩
theorem exists_isGalois_algHom_of_isSeparable (E A : Type) [Field E] [Field A] [Algebra E A] [Module.Finite E A] [Algebra.IsSeparable E A] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra E L) (_ : FiniteDimensional E L) (_ : IsGalois E L),
      Nonempty (A →ₐ[E] L) := by
  let φ : A →ₐ[E] SeparableClosure E := IsSepClosed.lift
  let L := IntermediateField.normalClosure E A (SeparableClosure E)
  have : IsGalois E L := {}
  exact ⟨L, inferInstance, inferInstance, inferInstance, this,
    ⟨(normalClosure.algHomEquiv E A (SeparableClosure E)).symm φ⟩⟩
theorem exists_isGalois_hom_etale (E : Type) [Field E] (V : (Sp E).Etale) (v : V.left) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra E L) (_ : FiniteDimensional E L) (_ : IsGalois E L),
      Nonempty (extensionEtaleSpec E L ⟶ V) := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hv, -⟩ := V.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ v) isOpen_univ
  have hW : IsAffineOpen W := hW
  let φ := Spec.preimage (hW.fromSpec ≫ eh V)
  have hφ : Spec.map φ = hW.fromSpec ≫ eh V := Spec.map_preimage _
  have he : Etale (Spec.map φ) := by rw [hφ]; infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @Etale)] at he
  let _ : Algebra E Γ(V.left, W) := φ.hom.toAlgebra
  have he' : Algebra.Etale E Γ(V.left, W) := he
  have : Nonempty W := ⟨⟨v, hv⟩⟩
  have : Nontrivial Γ(V.left, W) := inferInstance
  obtain ⟨I, _, A, _, _, e, hA⟩ := (Algebra.Etale.iff_exists_algEquiv_prod E _).1 he'
  have : Nonempty I := by
    by_contra h
    have := not_nonempty_iff.1 h
    exact not_subsingleton Γ(V.left, W) e.injective.subsingleton
  obtain ⟨i⟩ := this
  obtain ⟨h1, h2⟩ := hA i
  obtain ⟨L, _, _, _, _, ⟨ψ⟩⟩ := exists_isGalois_algHom_of_isSeparable E (A i)
  let χ : Γ(V.left, W) →ₐ[E] L := ψ.comp ((Pi.evalAlgHom E A i).comp e.toAlgHom)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨etaleHomMk (Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ hW.fromSpec) ?_⟩⟩
  show (Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ hW.fromSpec) ≫ eh V = specMapOfRingHom₂ (algebraMap E L)
  rw [Category.assoc, ← hφ, ← Spec.map_comp]
  congr 1
  ext x
  exact χ.commutes x
end EtaleCohomologyTheory
end
end
section
noncomputable section
namespace EtaleCohomologyTheory

theorem hilbert90_exists_coboundary (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (c : Gal(L/K) → Lˣ) (hc : ∀ σ τ : Gal(L/K), (c (σ * τ) : L) = c σ * σ (c τ)) :
    ∃ b : Lˣ, ∀ σ : Gal(L/K), (c σ : L) = σ b / b := by
  obtain ⟨x, hx⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units c
    (fun g h => by ext; simp [AlgEquiv.smul_units_def, hc, mul_comm])
  refine ⟨x, fun σ => ?_⟩
  have := congrArg Units.val (hx σ)
  simpa [AlgEquiv.smul_units_def] using this.symm

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
theorem exists_section_lift_of_exact_of_mono {S : ShortComplex (Sh Λ X)} (hS : S.Exact) [Mono S.f] (U : X.Etale)
    (x : S.X₂.obj.obj (op U)) (hx : S.g.hom.app (op U) x = 0) : ∃ y, S.f.hom.app (op U) y = x := by
  let ev : Sh Λ X ⥤ ModuleCat.{0} Λ := sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)
  have : ev.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have h := hS.map_of_mono_of_preservesKernel ev inferInstance inferInstance
  exact (ShortComplex.moduleCat_exact_iff _).1 h x hx
theorem injective_app_of_mono_etale {F G : Sh Λ X} (f : F ⟶ G) [Mono f] (U : X.Etale) : Function.Injective (f.hom.app (op U)) := by
  let ev : Sh Λ X ⥤ ModuleCat.{0} Λ := sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)
  have : Mono (ev.map f) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this
theorem etaleModuleSheaf_hom_naturality {F G : Sh Λ X} (f : F ⟶ G) {U V : X.Etale} (a : V ⟶ U) (x : F.obj.obj (op U)) :
    f.hom.app (op V) (F.obj.map a.op x) = G.obj.map a.op (f.hom.app (op U) x) :=
  ConcreteCategory.congr_hom (f.hom.naturality a.op) x
theorem etaleSheaf_map_map_op (F : Sh Λ X) {U V W : X.Etale} (a : V ⟶ U) (b : W ⟶ V) (x : F.obj.obj (op U)) :
    F.obj.map b.op (F.obj.map a.op x) = F.obj.map (b ≫ a).op x := by
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
theorem extensionEtaleSpecAut_mul {E L : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L]
    (σ τ : L ≃ₐ[E] L) : extensionEtaleSpecAut (σ * τ) = extensionEtaleSpecAut σ ≫ extensionEtaleSpecAut τ :=
  e_ext (spm_comp_eq_comp_spm (τ : L →+* L) (σ : L →+* L))
def GaloisCocyclesTrivial {E : Type} [Field E] (A : Sh Λ (Sp E)) : Prop :=
  ∀ (L : Type) [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L]
    (c : (L ≃ₐ[E] L) → A.obj.obj (op (extensionEtaleSpec E L))), (∀ σ τ, c (σ * τ) = c σ + A.obj.map (extensionEtaleSpecAut σ).op (c τ)) →
    ∃ a, ∀ σ, c σ = A.obj.map (extensionEtaleSpecAut σ).op a - a
theorem exists_global_lift_of_galoisCocyclesTrivial {E : Type} [Field E] {S : ShortComplex (Sh Λ (Sp E))} (hS : S.ShortExact) (H : GaloisCocyclesTrivial S.X₁)
    (q : S.X₃.obj.obj (op (top (Sp E)))) : ∃ i, S.g.hom.app (op (top (Sp E))) i = q := by
  have := hS.epi_g
  have := hS.mono_f
  obtain ⟨V, a, v, i₀, hi₀⟩ := exists_etale_local_lift_of_epi S.g (top _) q (default : Sp E)
  obtain ⟨L, _, _, _, _, ⟨b⟩⟩ := exists_isGalois_hom_etale E V v
  let i := S.X₂.obj.map b.op i₀
  have hi : S.g.hom.app _ i = S.X₃.obj.map (extensionEtaleSpecToTop E L).op q := by
    rw [etaleModuleSheaf_hom_naturality, hi₀, etaleSheaf_map_map_op, (topTerm _).hom_ext (b ≫ a) (extensionEtaleSpecToTop E L)]
  have hq : ∀ σ, S.X₃.obj.map (extensionEtaleSpecAut σ).op (S.X₃.obj.map (extensionEtaleSpecToTop E L).op q) = S.X₃.obj.map (extensionEtaleSpecToTop E L).op q :=
    fun σ => by rw [etaleSheaf_map_map_op, (topTerm _).hom_ext (extensionEtaleSpecAut σ ≫ extensionEtaleSpecToTop E L) (extensionEtaleSpecToTop E L)]
  choose c hc using fun σ : L ≃ₐ[E] L => exists_section_lift_of_exact_of_mono hS.exact (extensionEtaleSpec E L)
    (S.X₂.obj.map (extensionEtaleSpecAut σ).op i - i) (by rw [map_sub, etaleModuleSheaf_hom_naturality, hi, hq, sub_self])
  obtain ⟨y, hy⟩ := H L c (fun σ τ => injective_app_of_mono_etale S.f _ (by
    rw [map_add, etaleModuleSheaf_hom_naturality, hc, hc, hc, map_sub, etaleSheaf_map_map_op _ (extensionEtaleSpecAut τ) (extensionEtaleSpecAut σ), ← extensionEtaleSpecAut_mul]; abel))
  obtain ⟨s, hs⟩ := exists_section_of_galois_invariant S.X₂ (i - S.f.hom.app _ y) (fun σ => by
    have := hc σ
    rw [hy, map_sub, etaleModuleSheaf_hom_naturality] at this
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub, ← this])
  refine ⟨s, sub_eq_zero.1 (section_eq_zero_of_map_extension_eq_zero (L := L) _ _ ?_)⟩
  have z : S.g.hom.app _ (S.f.hom.app (op (extensionEtaleSpec E L)) y) = 0 :=
    ConcreteCategory.congr_hom (congrArg (fun φ : S.X₁ ⟶ S.X₃ => φ.hom.app (op (extensionEtaleSpec E L))) S.zero) y
  rw [map_sub, ← etaleModuleSheaf_hom_naturality, hs, map_sub, hi, z, sub_zero, sub_self]
theorem subsingleton_cohomology_one_of_injective (I : Sh Λ X) [Injective I] : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj I) 1) := by
  have : Subsingleton (Ext (one Λ X) I (0 + 1)) :=
    ⟨fun a b => by rw [Ext.eq_zero_of_injective a, Ext.eq_zero_of_injective b]⟩
  exact (extEquiv (one Λ X) I (0 + 1)).symm.injective.subsingleton
theorem subsingleton_cohomology_one_of_surjective_sections {S : ShortComplex (Sh Λ X)} (hS : S.ShortExact)
    (h₂ : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj S.X₂) 1)) (h : Function.Surjective ((Γ' Λ X).map S.g)) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj S.X₁) 1) := by
  let T := Tri.ofSES hS
  suffices ∀ x : EtaleHypercohomology ((singleTerm₂ Λ X).obj S.X₁) 1, x = 0 from ⟨fun a b => by rw [this a, this b]⟩
  intro x
  obtain ⟨y, rfl⟩ := T.ex₁ 0 1 (by simp) (done Λ X) x (Subsingleton.elim _ _)
  obtain ⟨i, hi⟩ := h (h0Equiv _ y)
  obtain ⟨z, rfl⟩ := (h0Equiv S.X₂).surjective i
  rw [← h0Equiv_map, (h0Equiv _).injective.eq_iff, DerivedArrowOver.act_id_map] at hi
  rw [← hi, ← DerivedArrowOver.comp_assoc T.c _ z (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
    (add_zero 1) (add_zero 0) (add_zero 1)]
  erw [T.c_b]
  exact DerivedArrowOver.zero_comp _ _ _
theorem subsingleton_cohomology_one_of_galoisCocyclesTrivial {E : Type} [Field E] (A : Sh Λ (Sp E)) (H : GaloisCocyclesTrivial A) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj A) 1) := by
  let ι := Injective.ι A
  let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (S.exact_of_g_is_cokernel (cokernelIsCokernel ι)) inferInstance inferInstance
  exact subsingleton_cohomology_one_of_surjective_sections hS (subsingleton_cohomology_one_of_injective (Injective.under A)) (exists_global_lift_of_galoisCocyclesTrivial hS H)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
theorem galoisCocyclesTrivial_Gm (E : Type) [Field E] : GaloisCocyclesTrivial (Gm (Sp E)) := by
  intro L _ _ _ _ c hc
  let e : Γ(Sp L, ⊤) ≃+* L := (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv
  have he : ∀ (σ : L ≃ₐ[E] L) (t : Γ(Sp L, ⊤)), e (fn (specMapOfRingHom₂ (σ : L →+* L)) t) = σ (e t) := fun σ t =>
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (σ : L →+* L))) t
  let c' : (L ≃ₐ[E] L) → (Γ(Sp L, ⊤))ˣ := fun σ => unitOfSection (c σ)
  have hc' : ∀ σ τ, c' (σ * τ) = c' σ * gmMap (specMapOfRingHom₂ (σ : L →+* L)) (c' τ) := fun σ τ => congrArg unitOfSection (hc σ τ)
  obtain ⟨b, hb⟩ := hilbert90_exists_coboundary E L (fun σ => Units.map e.toMonoidHom (c' σ)) (fun σ τ => by
    show e (c' (σ * τ) : Γ(Sp L, ⊤)) = e (c' σ : Γ(Sp L, ⊤)) * σ (e (c' τ : Γ(Sp L, ⊤)))
    rw [hc', Units.val_mul, map_mul, gmMap_val, he])
  let b' : (Γ(Sp L, ⊤))ˣ := Units.map e.symm.toMonoidHom b
  have hb' : e (b' : Γ(Sp L, ⊤)) = b := e.apply_symm_apply _
  refine ⟨unitsPresheafMk (V := extensionEtaleSpec E L) b', fun σ => ?_⟩
  have : c' σ * b' = gmMap (specMapOfRingHom₂ (σ : L →+* L)) b' := Units.ext (e.injective (by
    have h : e (c' σ : Γ(Sp L, ⊤)) = σ b / b := hb σ
    rw [Units.val_mul, map_mul, gmMap_val, he, hb', h, div_mul_cancel₀ _ b.ne_zero]))
  exact eq_sub_of_add_eq (congrArg (unitsPresheafMk (V := extensionEtaleSpec E L)) this)
theorem hilbert90_subsingleton_cohomology_Gm (L : Type) [Field L] : Subsingleton (EtaleHypercohomology ((singleTerm₂ ℤ (Sp L)).obj (Gm (Sp L))) 1) :=
  subsingleton_cohomology_one_of_galoisCocyclesTrivial _ (galoisCocyclesTrivial_Gm L)
end EtaleCohomologyTheory
end
end
