import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationLemmaStatements
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.SchwartzImageLemmas
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter CategoryTheory
noncomputable section
namespace ArtinAllFieldsLemmas.SchwartzHomologyAnnihilation
open ArtinAllFieldsProofs.P3_11

theorem hMap_smul {k : Type} [CommRing k] {C D : ChainComplex (ModuleCat k) ℕ} (φ : C ⟶ D) (r : k) (n : ℕ) :
    HomologicalComplex.homologyMap (r • φ) n = r • HomologicalComplex.homologyMap φ n := by
  show ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ n).map (r • φ)) = _
  exact ShortComplex.homologyMap_smul (S₁ := C.sc n) (S₂ := D.sc n)
    ((HomologicalComplex.shortComplexFunctor _ _ n).map φ) r

theorem groupHomology_map_smul {k Γ : Type} [CommRing k] [Group Γ] {A B : Rep k Γ} (φ : A ⟶ B) (r : k) (n : ℕ) :
    (groupHomology.functor k Γ n).map (r • φ) = r • (groupHomology.functor k Γ n).map φ := by
  have h : groupHomology.chainsMap (B := B) (MonoidHom.id Γ) (r • φ)
      = r • groupHomology.chainsMap (B := B) (MonoidHom.id Γ) φ := by
    ext i : 1
    refine ModuleCat.hom_ext (Finsupp.lhom_ext fun x a => ?_)
    simp [groupHomology.chainsMap_f, Rep.smul_hom]
  simp only [groupHomology.functor_map, groupHomology.map]
  rw [h, hMap_smul]
  rfl

variable {G Γ O V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Γ] [CommRing O]
  [AddCommGroup V] [Module O V]

def fA (M : Type) [AddCommGroup M] [Module O M] (J : Subgroup G) (σ : Representation O J V) (ι : Γ →* G)
    (x : MonoidAlgebra O G) (hx : ∀ F ∈ SchwartzLifting.A M J σ, ArithmeticGroupCohomology.transl (V ⊗[O] M) x F ∈ SchwartzLifting.A M J σ) :
    Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι) ⟶ Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι) :=
  Rep.ofHom
    { toLinearMap := (ArithmeticGroupCohomology.transl (V ⊗[O] M) x).restrict hx
      isIntertwining' := fun γ => LinearMap.ext fun F => Subtype.ext (funext fun g =>
        ArithmeticGroupCohomology.transl_left (V ⊗[O] M) x F.1 (ι γ)⁻¹ g) }

theorem e_add {M : Type} [AddCommGroup M] [Module O M] {Np J : Subgroup G} {σ : Representation O J V}
    (ell : V →ₗ[O] O) (t : G) (l : ℕ) (hN : IsClosed (Np : Set G)) (hJ : IsOpen (J : Set G))
    {F F' : G → V ⊗[O] M} (hF : F ∈ SchwartzLifting.A M J σ) (hF' : F' ∈ SchwartzLifting.A M J σ) :
    SchwartzLifting.e Np J t l ell (F + F') = SchwartzLifting.e Np J t l ell F + SchwartzLifting.e Np J t l ell F' := funext fun g => by
  simp only [SchwartzLifting.e, Pi.add_apply, map_add]
  exact finsum_add_distrib (ArtinAllFieldsLemmas.ProjectionSchwartzTorsion.finite_terms hN hJ hF _) (ArtinAllFieldsLemmas.ProjectionSchwartzTorsion.finite_terms hN hJ hF' _)

theorem e_smul {M : Type} [AddCommGroup M] [Module O M] {Np J : Subgroup G} {σ : Representation O J V}
    (ell : V →ₗ[O] O) (t : G) (l : ℕ) (hN : IsClosed (Np : Set G)) (hJ : IsOpen (J : Set G))
    {F : G → V ⊗[O] M} (c : O) (hF : F ∈ SchwartzLifting.A M J σ) :
    SchwartzLifting.e Np J t l ell (c • F) = c • SchwartzLifting.e Np J t l ell F := funext fun g => by
  simp only [SchwartzLifting.e, Pi.smul_apply, map_smul]
  exact (smul_finsum' c (ArtinAllFieldsLemmas.ProjectionSchwartzTorsion.finite_terms hN hJ hF _)).symm

def eHom {M : Type} [AddCommGroup M] [Module O M] (Np J J0 : Subgroup G) (σ : Representation O J V)
    (lam : J0 →* Oˣ) (ell : V →ₗ[O] O) (t : G) (l : ℕ) (ι : Γ →* G)
    (hN : IsClosed (Np : Set G)) (hJ : IsOpen (J : Set G))
    (h : ∀ F : G → V ⊗[O] M, F ∈ SchwartzLifting.A M J σ → SchwartzLifting.e Np J t l ell F ∈ SchwartzModule.sub M Np J0 lam) :
    Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι) ⟶ Rep.of (SchwartzModule.rho M Np J0 lam ι) :=
  Rep.ofHom
    { toFun := fun F => ⟨SchwartzLifting.e Np J t l ell F.1, h _ F.2⟩
      map_add' := fun F F' => Subtype.ext (e_add ell t l hN hJ F.2 F'.2)
      map_smul' := fun c F => Subtype.ext (e_smul ell t l hN hJ c F.2)
      isIntertwining' := fun γ => LinearMap.ext fun F => Subtype.ext (funext fun g => by
        show SchwartzLifting.e Np J t l ell (fun y => F.1 ((ι γ)⁻¹ * y)) g = SchwartzLifting.e Np J t l ell F.1 ((ι γ)⁻¹ * g)
        simp only [SchwartzLifting.e, mul_assoc]) }

theorem kill {M : Type} [AddCommGroup M] [Module O M] (Np J J0 : Subgroup G) (σ : Representation O J V)
    (lam : J0 →* Oˣ) (ell : V →ₗ[O] O) (t : G) (ι : Γ →* G) (n : ℕ) (x : MonoidAlgebra O G) (r : O)
    (hN : IsClosed (Np : Set G)) (hJ : IsOpen (J : Set G))
    (hmem : ∀ (l : ℕ) (F : G → V ⊗[O] M), F ∈ SchwartzLifting.A M J σ → SchwartzLifting.e Np J t l ell F ∈ SchwartzModule.sub M Np J0 lam)
    (hlift : ∀ y : groupHomology (Rep.of (SchwartzModule.rho M Np J0 lam ι)) n, ∀ᶠ l in atTop,
      ∀ E : Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι) ⟶ Rep.of (SchwartzModule.rho M Np J0 lam ι),
        (∀ F g, (E.hom F).1 g = SchwartzLifting.e Np J t l ell F.1 g) →
        ∃ z, (groupHomology.map (MonoidHom.id Γ) E n).hom z = y)
    (hA : ∀ F ∈ SchwartzLifting.A M J σ, ArithmeticGroupCohomology.transl (V ⊗[O] M) x F ∈ SchwartzLifting.A M J σ)
    (hcomm : ∀ F ∈ SchwartzLifting.A M J σ, ∀ l, SchwartzLifting.e Np J t l ell (ArithmeticGroupCohomology.transl (V ⊗[O] M) x F) =
      ArithmeticGroupCohomology.transl M x (SchwartzLifting.e Np J t l ell F))
    (hkill : ∀ z, r • ((groupHomology.functor O Γ n).map (fA M J σ ι x hA)).hom z = 0)
    (f : Rep.of (SchwartzModule.rho M Np J0 lam ι) ⟶ Rep.of (SchwartzModule.rho M Np J0 lam ι))
    (hf : ∀ φ g, (f.hom φ).1 g = ArithmeticGroupCohomology.transl M (r • x) φ.1 g) :
    (groupHomology.functor O Γ n).map f = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  obtain ⟨l, hl⟩ := (hlift y).exists
  obtain ⟨z, rfl⟩ := hl (eHom Np J J0 σ lam ell t l ι hN hJ (hmem l)) fun F g => rfl
  have hc : eHom Np J J0 σ lam ell t l ι hN hJ (hmem l) ≫ f =
      fA M J σ ι x hA ≫ (r • eHom Np J J0 σ lam ell t l ι hN hJ (hmem l)) := by
    ext F : 3
    refine Subtype.ext (funext fun g => ?_)
    refine (hf _ g).trans ?_
    rw [map_smul]
    show r • ArithmeticGroupCohomology.transl M x (SchwartzLifting.e Np J t l ell F.1) g = r • SchwartzLifting.e Np J t l ell (ArithmeticGroupCohomology.transl (V ⊗[O] M) x F.1) g
    rw [hcomm _ F.2 l]
  have h2 := congrArg (fun φ => (groupHomology.functor O Γ n).map φ) hc
  simp only [Functor.map_comp, groupHomology_map_smul] at h2
  have h3 := congrArg (fun φ => φ.hom z) h2
  simp only [ModuleCat.hom_comp, ModuleCat.hom_smul] at h3
  refine Eq.trans h3 ?_
  exact (LinearMap.map_smul _ r _).symm.trans ((congrArg _ (hkill z)).trans (LinearMap.map_zero _))

end ArtinAllFieldsLemmas.SchwartzHomologyAnnihilation
