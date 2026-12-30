import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ConstantCoefficients
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ExtFunctoriality
section
open CategoryTheory Limits Opposite
noncomputable section
namespace EtaleCohomologyTheory
lemma pi_epi {R : Type} [Ring R] {ι : Type} {f g : ι → ModuleCat.{0} R}
    (p : ∀ i, f i ⟶ g i) [∀ i, Epi (p i)] : Epi (Limits.Pi.map p) := by
  have : ∀ i : Discrete ι, Epi ((Discrete.natTrans (fun i => p i.as) :
      Discrete.functor f ⟶ Discrete.functor g).app i) := fun i => (inferInstance : Epi (p i.as))
  have : Epi (Discrete.natTrans (fun i => p i.as) : Discrete.functor f ⟶ Discrete.functor g) :=
    NatTrans.epi_of_epi_app _
  exact (inferInstance : Epi (lim.map (Discrete.natTrans (fun i => p i.as) :
    Discrete.functor f ⟶ Discrete.functor g)))
lemma epi_map_pi_map {S : Type*} [Category* S] {R : Type} [Ring R] {ι : Type}
    [HasProductsOfShape ι S] (E : S ⥤ ModuleCat.{0} R) [PreservesLimitsOfShape (Discrete ι) E]
    {f g : ι → S} (p : ∀ i, f i ⟶ g i) (hp : ∀ i, Epi (E.map (p i))) :
    Epi (E.map (Limits.Pi.map p)) := by
  have e : E.map (Limits.Pi.map p) = piComparison E f ≫ Limits.Pi.map (fun i => E.map (p i)) ≫
      inv (piComparison E g) := by
    rw [← Category.assoc, IsIso.eq_comp_inv]
    apply Limits.Pi.hom_ext; intro i
    rw [Category.assoc, Category.assoc, piComparison_comp_π, Limits.Pi.map_π,
      piComparison_comp_π_assoc, ← E.map_comp, ← E.map_comp, Limits.Pi.map_π]
  have : Epi (Limits.Pi.map (fun i => E.map (p i))) := pi_epi _
  rw [e]; infer_instance
lemma exists_lift_of_projective_adjunction {M S : Type*} [Category* M] [Category* S] {L : M ⥤ S} {G : S ⥤ M} (adj : L ⊣ G)
    (P : M) [Projective P] {A B : S} (φ : A ⟶ B) [Epi (G.map φ)] (y : L.obj P ⟶ B) :
    ∃ z, z ≫ φ = y :=
  ⟨(adj.homEquiv _ _).symm (Projective.factorThru (adj.homEquiv _ _ y) (G.map φ)), by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, Projective.factorThru_comp]⟩
lemma exists_mono_to_prod_of_jointly_faithful {M S : Type*} [Category* M] [Category* S] [HasZeroMorphisms M] {ι : Type}
    [HasProductsOfShape ι S] [HasCoproductsOfShape ι M] {L : ι → S ⥤ M} {K : ι → M ⥤ S}
    (adj : ∀ s, L s ⊣ K s) (hL : ∀ {A B : S} (f g : A ⟶ B), (∀ s, (L s).map f = (L s).map g) → f = g)
    (F : S) : ∃ (N : M) (f : F ⟶ ∏ᶜ fun s => (K s).obj N), Mono f := by
  refine ⟨∐ fun s => (L s).obj F, Limits.Pi.lift fun s =>
    (adj s).homEquiv _ _ (Sigma.ι (fun s => (L s).obj F) s), ⟨fun {A} f g h => hL _ _ fun s => ?_⟩⟩
  have := h =≫ Limits.Pi.π _ s
  simp only [Category.assoc, CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π] at this
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left] at this
  exact (cancel_mono _).1 (((adj s).homEquiv _ _).injective this)
section
variable {C : Type*} [Category* C] {J : GrothendieckTopology C} (Φ : GrothendieckTopology.Point.{0} J)
  {A B : Type*} [Category* A] [Category* B] [HasProducts.{0} A] [HasProducts.{0} B] (F : A ⥤ B)
  [J.HasSheafCompose F] [∀ α : Type, PreservesLimitsOfShape (Discrete α) F]
set_option backward.isDefEq.respectTransparency false in
lemma sheafCompose_skyscraper_iso (N : A) : Nonempty ((sheafCompose J F).obj (Φ.skyscraperSheafFunctor.obj N) ≅
    Φ.skyscraperSheafFunctor.obj (F.obj N)) := by
  refine ⟨(fullyFaithfulSheafToPresheaf J B).preimageIso (NatIso.ofComponents
    (fun U => PreservesProduct.iso F (fun _ : Φ.fiber.obj U.unop => N)) ?_)⟩
  intro U V a
  apply Limits.Pi.hom_ext; intro i
  change (F.map (Limits.Pi.map' (f := fun _ : Φ.fiber.obj U.unop => N)
      (g := fun _ : Φ.fiber.obj V.unop => N) (Φ.fiber.map a.unop) fun _ => 𝟙 N) ≫
      piComparison F (fun _ : Φ.fiber.obj V.unop => N)) ≫ Limits.Pi.π (fun _ => F.obj N) i =
    (piComparison F (fun _ : Φ.fiber.obj U.unop => N) ≫
      Limits.Pi.map' (f := fun _ : Φ.fiber.obj U.unop => F.obj N)
      (g := fun _ : Φ.fiber.obj V.unop => F.obj N) (Φ.fiber.map a.unop) fun _ => 𝟙 (F.obj N)) ≫
      Limits.Pi.π (fun _ => F.obj N) i
  rw [Category.assoc, Category.assoc, piComparison_comp_π, Limits.Pi.map'_comp_π, ← F.map_comp,
    Limits.Pi.map'_comp_π, Category.comp_id, Category.comp_id, piComparison_comp_π]
end
lemma subsingleton_ext_of_iso₂ {C : Type*} [Category* C] [Abelian C] [HasExt C] {O A B : C} (e : A ≅ B) (i : ℕ)
    (h : Subsingleton (Abelian.Ext O B i)) : Subsingleton (Abelian.Ext O A i) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have : x = (x.comp (Abelian.Ext.mk₀ e.hom) (add_zero i)).comp (Abelian.Ext.mk₀ e.inv) (add_zero i) := by
    simp
  rw [this, h.elim (x.comp _ _) 0, Abelian.Ext.zero_comp]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits Abelian
namespace EtaleCohomologyTheory
universe w w'
attribute [local instance] Ext.subsingleton_of_injective in
lemma subsingleton_ext_prod_succ {M S : Type*} [Category* M] [Category* S] [Abelian M] [Abelian S]
    [EnoughInjectives M] [HasExt.{w} S] {ι : Type} [HasProductsOfShape ι S] (K : ι → M ⥤ S)
    [∀ s, PreservesFiniteLimits (K s)] [∀ s, (K s).PreservesZeroMorphisms]
    (hinj : ∀ s (I : M), Injective I → Injective ((K s).obj I)) (O : S)
    (hepi : ∀ {A B : M} (q : A ⟶ B) [Epi q], Epi (Limits.Pi.map fun s => (K s).map q))
    (hl : ∀ {A B : M} (q : A ⟶ B) [Epi q] (y : O ⟶ ∏ᶜ fun s => (K s).obj B),
      ∃ z, z ≫ (Limits.Pi.map fun s => (K s).map q) = y)
    (i : ℕ) (N : M) : Subsingleton (Ext.{w} O (∏ᶜ fun s => (K s).obj N) (i + 1)) := by
  induction' i with i ih generalizing N
  all_goals
    let I : InjectivePresentation N := Classical.arbitrary _
    let T : ShortComplex S := ShortComplex.mk (Limits.Pi.map fun s => (K s).map I.f)
      (Limits.Pi.map fun s => (K s).map (cokernel.π I.f)) (by
        ext s; simp [← Functor.map_comp])
    have hI : ∀ s, Injective ((K s).obj I.J) := fun s => hinj s _ I.injective
    have : Injective T.X₂ := ⟨fun g m _ => ⟨Limits.Pi.lift fun s =>
      Injective.factorThru (g ≫ Limits.Pi.π (fun s => (K s).obj I.J) s) m, by
        apply Limits.Pi.hom_ext; intro s; simp⟩⟩
    have hm : Mono T.f := inferInstanceAs (Mono (Limits.Pi.map fun s => (K s).map I.f))
    have he : Epi T.g := hepi _
    have hk := fun s => KernelFork.mapIsLimit _
      (ShortComplex.ShortExact.fIsKernel (S := ShortComplex.mk _ _ (cokernel.condition I.f))
        { exact := ShortComplex.exact_cokernel I.f }) (K s)
    have hT : T.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (
      KernelFork.IsLimit.ofι' _ _ fun {W} k hk0 => by
        have h0 : ∀ s, (k ≫ Limits.Pi.π (fun s => (K s).obj I.J) s) ≫ (K s).map (cokernel.π I.f) = 0 :=
          fun s => by
            have := hk0 =≫ Limits.Pi.π (fun s => (K s).obj (cokernel I.f)) s
            simpa [T] using this
        refine ⟨Limits.Pi.lift fun s => (KernelFork.IsLimit.lift' (hk s) _ (h0 s)).1, ?_⟩
        apply Limits.Pi.hom_ext; intro s
        have := (KernelFork.IsLimit.lift' (hk s) _ (h0 s)).2
        simp [T]; exact this) }
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ O hT x (by subsingleton) rfl
  · obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    obtain ⟨z, rfl⟩ := hl (cokernel.π I.f) y
    change (Ext.mk₀ (z ≫ T.g)).comp hT.extClass _ = 0
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hT.comp_extClass, Ext.comp_zero]
  · have := ih (cokernel I.f)
    rw [Subsingleton.elim y 0, Ext.zero_comp]

lemma bijective_ext_mapExactFunctor {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasExt.{w} A] [HasExt.{w'} B] (R : A ⥤ B) [R.Additive] [PreservesFiniteLimits R]
    [PreservesFiniteColimits R] {O' : A} {O : B} (u : O ⟶ R.obj O')
    (h0 : ∀ F : A, Function.Bijective fun g : O' ⟶ F => u ≫ R.map g)
    (hemb : ∀ F : A, ∃ (G : A) (f : F ⟶ G), Mono f ∧ (∀ i, Subsingleton (Ext.{w} O' G (i + 1))) ∧
      ∀ i, Subsingleton (Ext.{w'} O (R.obj G) (i + 1))) (F : A) (n : ℕ) :
    Function.Bijective fun x : Ext.{w} O' F n =>
      (Ext.mk₀ u).comp (x.mapExactFunctor R : Ext.{w'} _ _ n) (zero_add n) := by
  let θ : ∀ (F : A) (n : ℕ), Ext.{w} O' F n →+ Ext.{w'} O (R.obj F) n := fun F n =>
    ((Ext.mk₀ u).precomp (R.obj F) (zero_add n)).comp (R.mapExtAddHom O' F n)
  have hθ : ∀ F n x, θ F n x = (Ext.mk₀ u).comp (x.mapExactFunctor R) (zero_add n) :=
    fun _ _ _ => rfl
  change Function.Bijective (θ F n)
  induction n generalizing F with
  | zero =>
    have e : θ F 0 ∘ Ext.mk₀ = Ext.mk₀ ∘ fun g : O' ⟶ F => u ≫ R.map g := by
      funext g; simp [hθ, Ext.mapExactFunctor_mk₀]
    exact (Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective _ _)).1
      (e ▸ (Ext.mk₀_bijective _ _).comp (h0 F))
  | succ n hn =>
    obtain ⟨G, f, _, h1, h2⟩ := hemb F
    let S := ShortComplex.mk _ _ (cokernel.condition f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
      (θ S.X₂ n) (θ S.X₃ n) (θ S.X₁ (n + 1))
      (by
        ext x
        change ((θ _ _ x).comp (Ext.mk₀ (R.map S.g)) (add_zero n)) = θ _ _ (x.comp (Ext.mk₀ S.g) (add_zero n))
        rw [hθ, hθ, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
        exact Ext.comp_assoc _ _ _ _ _ (by omega))
      (by
        ext x
        change ((θ _ _ x).comp (hS.map_of_exact R).extClass rfl) = θ _ _ (x.comp hS.extClass rfl)
        rw [hθ, hθ, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
        exact Ext.comp_assoc _ _ _ _ _ (by omega))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' O' hS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' O (hS.map_of_exact R) n (n + 1) rfl))
      (hn _).surjective (hn _)
      (fun x₁ ↦ Ext.covariant_sequence_exact₁ _ hS x₁ ((h1 n).elim _ _) rfl)
      (fun y₁ ↦ Ext.covariant_sequence_exact₁ _ (hS.map_of_exact R) y₁ ((h2 n).elim _ _) rfl)
end EtaleCohomologyTheory
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {Λ' : Type} [CommRing Λ'] (σ : Λ →+* Λ')
def restrictScalarsSheaf (X : SmallScheme₂) : Sh Λ' X ⥤ Sh Λ X := sheafCompose _ (ModuleCat.restrictScalars σ)
def sheafCoextendScalars (X : SmallScheme₂) : Sh Λ X ⥤ Sh Λ' X := sheafCompose _ (ModuleCat.coextendScalars σ)
def restrictCoextendAdj (X : SmallScheme₂) : restrictScalarsSheaf σ X ⊣ sheafCoextendScalars σ X :=
  Adjunction.mkOfUnitCounit
  { unit :=
      { app := fun F => ⟨Functor.whiskerLeft F.obj (ModuleCat.restrictCoextendScalarsAdj σ).unit⟩,
        naturality := fun F G φ => Sheaf.hom_ext (NatTrans.ext (funext fun V =>
          (ModuleCat.restrictCoextendScalarsAdj σ).unit.naturality (φ.hom.app V))) },
    counit :=
      { app := fun F => ⟨Functor.whiskerLeft F.obj (ModuleCat.restrictCoextendScalarsAdj σ).counit⟩,
        naturality := fun F G φ => Sheaf.hom_ext (NatTrans.ext (funext fun V =>
          (ModuleCat.restrictCoextendScalarsAdj σ).counit.naturality (φ.hom.app V))) },
    left_triangle := NatTrans.ext (funext fun F => Sheaf.hom_ext (NatTrans.ext (funext fun V =>
      (ModuleCat.restrictCoextendScalarsAdj σ).left_triangle_components (F.obj.obj V)))),
    right_triangle := NatTrans.ext (funext fun F => Sheaf.hom_ext (NatTrans.ext (funext fun V =>
      (ModuleCat.restrictCoextendScalarsAdj σ).right_triangle_components (F.obj.obj V)))) }
instance (X : SmallScheme₂) : (restrictScalarsSheaf σ X).IsLeftAdjoint := (restrictCoextendAdj σ X).isLeftAdjoint
instance (X : SmallScheme₂) : PreservesFiniteColimits (restrictScalarsSheaf σ X) := inferInstance
instance (X : SmallScheme₂) : PreservesFiniteLimits (restrictScalarsSheaf σ X) := by
  have : PreservesFiniteLimits (restrictScalarsSheaf σ X ⋙ sheafToPresheaf _ _) :=
    inferInstanceAs (PreservesFiniteLimits
      (sheafToPresheaf _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars σ)))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)
instance (X : SmallScheme₂) : (restrictScalarsSheaf σ X).Additive := Functor.additive_of_preserves_binary_products _
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
lemma mate_isIso {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {F₁ : A ⥤ C} {U₁ : C ⥤ A}
    {F₂ : B ⥤ D} {U₂ : D ⥤ B} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : F₁ ⊣ U₁) (adj₄ : F₂ ⊣ U₂)
    (β : TwoSquare R₁ F₂ F₁ R₂) (h : IsIso (mateEquiv adj₄ adj₃ β).natTrans) :
    IsIso ((mateEquiv adj₁ adj₂).symm β).natTrans := by
  have e := iterated_mateEquiv_conjugateEquiv adj₁ adj₂ adj₃ adj₄ ((mateEquiv adj₁ adj₂).symm β)
  rw [Equiv.apply_symm_apply] at e
  have : IsIso (conjugateEquiv (adj₁.comp adj₄) (adj₃.comp adj₂) ((mateEquiv adj₁ adj₂).symm β)) :=
    e ▸ h
  exact conjugateEquiv_of_iso (adj₁.comp adj₄) (adj₃.comp adj₂) _
variable {Λ : Type} [CommRing Λ] {Λ' : Type} [CommRing Λ'] (σ : Λ →+* Λ') {X Y : SmallScheme₂}
def pushRestrictScalarsSq (f : X ⟶ Y) : TwoSquare (push Λ' f) (restrictScalarsSheaf σ X) (restrictScalarsSheaf σ Y) (push Λ f) :=
  TwoSquare.mk _ _ _ _ (𝟙 _)
lemma pushSq_mate (f : X ⟶ Y) (G : Sh Λ X) (V : Y.Etaleᵒᵖ) :
    (((mateEquiv (restrictCoextendAdj σ X) (restrictCoextendAdj σ Y) (pushRestrictScalarsSq σ f)).natTrans.app G).hom.app V) = 𝟙 _ := by
  simp [mateEquiv, restrictCoextendAdj, pushRestrictScalarsSq, sheafCoextendScalars, restrictScalarsSheaf]
  exact (ModuleCat.restrictCoextendScalarsAdj σ).right_triangle_components _
def sectionsRestrictScalarsSq (X : SmallScheme₂) :
    TwoSquare (Γ' Λ' X) (restrictScalarsSheaf σ X) (ModuleCat.restrictScalars σ) (Γ' Λ X) :=
  TwoSquare.mk _ _ _ _ (𝟙 _)
lemma ΓSq_mate (X : SmallScheme₂) (G : Sh Λ X) :
    (mateEquiv (restrictCoextendAdj σ X) (ModuleCat.restrictCoextendScalarsAdj σ) (sectionsRestrictScalarsSq σ X)).natTrans.app G
      = 𝟙 _ := by
  simp [mateEquiv, restrictCoextendAdj, sectionsRestrictScalarsSq, sheafCoextendScalars, restrictScalarsSheaf, Γ']
  exact (ModuleCat.restrictCoextendScalarsAdj σ).right_triangle_components _
instance isIso_mate_pushRestrictScalarsSq (f : X ⟶ Y) :
    IsIso ((mateEquiv (etalePullbackPushAdj Λ' f) (etalePullbackPushAdj Λ f)).symm (pushRestrictScalarsSq σ f)).natTrans := by
  refine mate_isIso _ _ (restrictCoextendAdj σ Y) (restrictCoextendAdj σ X) _ ?_
  have : ∀ G, IsIso ((mateEquiv (restrictCoextendAdj σ X) (restrictCoextendAdj σ Y) (pushRestrictScalarsSq σ f)).natTrans.app G) :=
    fun G => by
      have : (mateEquiv (restrictCoextendAdj σ X) (restrictCoextendAdj σ Y) (pushRestrictScalarsSq σ f)).natTrans.app G = 𝟙 _ :=
        Sheaf.hom_ext (NatTrans.ext (funext fun V => pushSq_mate σ f G V))
      rw [this]; exact IsIso.id _
  exact NatIso.isIso_of_isIso_app _
instance cst_isIso (X : SmallScheme₂) :
    IsIso ((mateEquiv (cstAdj Λ' X) (cstAdj Λ X)).symm (sectionsRestrictScalarsSq σ X)).natTrans := by
  refine mate_isIso _ _ (ModuleCat.restrictCoextendScalarsAdj σ) (restrictCoextendAdj σ X) _ ?_
  have : ∀ G, IsIso ((mateEquiv (restrictCoextendAdj σ X) (ModuleCat.restrictCoextendScalarsAdj σ)
      (sectionsRestrictScalarsSq σ X)).natTrans.app G) := fun G => by rw [ΓSq_mate]; exact IsIso.id _
  exact NatIso.isIso_of_isIso_app _
def constRestrictScalarsIso (X : SmallScheme₂) : cst Λ' X ⋙ restrictScalarsSheaf σ X ≅ ModuleCat.restrictScalars σ ⋙ cst Λ X :=
  (asIso ((mateEquiv (cstAdj Λ' X) (cstAdj Λ X)).symm (sectionsRestrictScalarsSq σ X)).natTrans).symm
def pullbackRestrictScalarsIso (f : X ⟶ Y) : restrictScalarsSheaf σ Y ⋙ pb Λ f ≅ pb Λ' f ⋙ restrictScalarsSheaf σ X :=
  asIso ((mateEquiv (etalePullbackPushAdj Λ' f) (etalePullbackPushAdj Λ f)).symm (pushRestrictScalarsSq σ f)).natTrans
theorem pullbackRestrictScalarsIso_unit₂ (f : X ⟶ Y) (F : Sh Λ' Y) :
    (etalePullbackPushAdj Λ f).unit.app ((restrictScalarsSheaf σ Y).obj F) ≫ (push Λ f).map ((pullbackRestrictScalarsIso σ f).hom.app F) =
      (restrictScalarsSheaf σ Y).map ((etalePullbackPushAdj Λ' f).unit.app F) :=
  (unit_mateEquiv_symm (etalePullbackPushAdj Λ' f) (etalePullbackPushAdj Λ f) (pushRestrictScalarsSq σ f) F).symm.trans
    (Category.comp_id _)
theorem constRestrictScalarsIso_unit (X : SmallScheme₂) (M : ModuleCat.{0} Λ') :
    (cstAdj Λ X).unit.app _ ≫ (Γ' Λ X).map ((constRestrictScalarsIso σ X).inv.app M) =
      (ModuleCat.restrictScalars σ).map ((cstAdj Λ' X).unit.app M) :=
  (unit_mateEquiv_symm (cstAdj Λ' X) (cstAdj Λ X) (sectionsRestrictScalarsSq σ X) M).symm.trans
    (Category.comp_id _)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {Λ' : Type} [CommRing Λ'] (σ : Λ →+* Λ') {X Y : SmallScheme₂}
def restrictScalarsUnit (X : SmallScheme₂) : one Λ X ⟶ (restrictScalarsSheaf σ X).obj (one Λ' X) :=
  (cst Λ X).map (ConcreteCategory.ofHom (C := ModuleCat.{0} Λ) (X := ModuleCat.of Λ Λ)
    (Y := (ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ'))
    (LinearMap.toSpanSingleton Λ ((ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ')) (1 : Λ'))) ≫
    (constRestrictScalarsIso σ X).inv.app (ModuleCat.of Λ' Λ')
lemma constantSheafPullbackIso_unit (Λ : Type) [CommRing Λ] (f : X ⟶ Y) (N : ModuleCat.{0} Λ) :
    (cstAdj Λ Y).unit.app N ≫ (Γ' Λ Y).map ((etalePullbackPushAdj Λ f).unit.app _ ≫
      (push Λ f).map ((constantSheafPullbackIso Λ f).hom.app N)) = (cstAdj Λ X).unit.app N ≫ (pushΓ Λ f).inv.app _ := by
  have := unit_conjugateEquiv (cstAdj Λ X) ((cstAdj Λ Y).comp (etalePullbackPushAdj Λ f)) (constantSheafPullbackIso Λ f).hom N
  rw [conj_constantSheafPullbackIso] at this
  rw [this, Adjunction.comp_unit_app, Category.assoc]
  exact congrArg (fun g => (cstAdj Λ Y).unit.app N ≫ g) ((Γ' Λ Y).map_comp _ _)
lemma constantSheafPullbackIso_unit_map_comp (Λ : Type) [CommRing Λ] (f : X ⟶ Y) (N : ModuleCat.{0} Λ) :
    ((cstAdj Λ Y).unit.app N ≫ (Γ' Λ Y).map ((etalePullbackPushAdj Λ f).unit.app _)) ≫
      (Γ' Λ Y).map ((push Λ f).map ((constantSheafPullbackIso Λ f).hom.app N)) =
      (cstAdj Λ X).unit.app N ≫ (pushΓ Λ f).inv.app _ := by
  have := unit_conjugateEquiv (cstAdj Λ X) ((cstAdj Λ Y).comp (etalePullbackPushAdj Λ f)) (constantSheafPullbackIso Λ f).hom N
  rw [conj_constantSheafPullbackIso] at this
  rw [this, Adjunction.comp_unit_app]
  rfl
lemma sections_map_restrictScalars (X : SmallScheme₂) {F G : Sh Λ' X} (g : F ⟶ G) :
    (Γ' Λ X).map ((restrictScalarsSheaf σ X).map g) = (ModuleCat.restrictScalars σ).map ((Γ' Λ' X).map g) := rfl
lemma push_map_rsc_map (f : X ⟶ Y) {F G : Sh Λ' X} (g : F ⟶ G) :
    (push Λ f).map ((restrictScalarsSheaf σ X).map g) = (restrictScalarsSheaf σ Y).map ((push Λ' f).map g) := rfl
lemma restrictScalars_map_pushSections_inv (f : X ⟶ Y) (F : Sh Λ' X) :
    (ModuleCat.restrictScalars σ).map ((pushΓ Λ' f).inv.app F) = (pushΓ Λ f).inv.app ((restrictScalarsSheaf σ X).obj F) :=
  rfl
lemma unit_comp_restrictScalars_const_pullback (f : X ⟶ Y) (M : ModuleCat.{0} Λ') :
    (cstAdj Λ Y).unit.app _ ≫ (Γ' Λ Y).map ((constRestrictScalarsIso σ Y).inv.app M ≫ (etalePullbackPushAdj Λ f).unit.app _ ≫
      (push Λ f).map ((pb Λ f).map ((constRestrictScalarsIso σ Y).hom.app M) ≫ (constantSheafPullbackIso Λ f).hom.app _)) =
    (cstAdj Λ X).unit.app _ ≫ (pushΓ Λ f).inv.app _ := by
  have n := (etalePullbackPushAdj Λ f).unit.naturality ((constRestrictScalarsIso σ Y).hom.app M)
  have e : (constRestrictScalarsIso σ Y).inv.app M ≫ (etalePullbackPushAdj Λ f).unit.app _ ≫
      (push Λ f).map ((pb Λ f).map ((constRestrictScalarsIso σ Y).hom.app M) ≫ (constantSheafPullbackIso Λ f).hom.app _) =
      (etalePullbackPushAdj Λ f).unit.app _ ≫ (push Λ f).map ((constantSheafPullbackIso Λ f).hom.app _) := by
    rw [(push Λ f).map_comp, ← Category.assoc ((etalePullbackPushAdj Λ f).unit.app _)]
    rw [Functor.id_map] at n
    erw [← n]
    rw [Category.assoc, Iso.inv_hom_id_app_assoc]
    rfl
  rw [e, (Γ' Λ Y).map_comp, ← Category.assoc]; exact constantSheafPullbackIso_unit_map_comp Λ f _
lemma unit_comp_pullback_restrictScalars_const (f : X ⟶ Y) (M : ModuleCat.{0} Λ') :
    (cstAdj Λ Y).unit.app _ ≫ (Γ' Λ Y).map ((constRestrictScalarsIso σ Y).inv.app M ≫ (etalePullbackPushAdj Λ f).unit.app _ ≫
      (push Λ f).map ((pullbackRestrictScalarsIso σ f).hom.app _ ≫ (restrictScalarsSheaf σ X).map ((constantSheafPullbackIso Λ' f).hom.app M) ≫
        (constRestrictScalarsIso σ X).hom.app M)) =
    (cstAdj Λ X).unit.app _ ≫ (pushΓ Λ f).inv.app _ := by
  have e1 : (etalePullbackPushAdj Λ f).unit.app _ ≫ (push Λ f).map ((pullbackRestrictScalarsIso σ f).hom.app _ ≫
      (restrictScalarsSheaf σ X).map ((constantSheafPullbackIso Λ' f).hom.app M) ≫ (constRestrictScalarsIso σ X).hom.app M) =
      (restrictScalarsSheaf σ Y).map ((etalePullbackPushAdj Λ' f).unit.app _) ≫ (restrictScalarsSheaf σ Y).map ((push Λ' f).map ((constantSheafPullbackIso Λ' f).hom.app M)) ≫
        (push Λ f).map ((constRestrictScalarsIso σ X).hom.app M) := by
    rw [(push Λ f).map_comp, reassoc_of% (pullbackRestrictScalarsIso_unit₂ σ f _), (push Λ f).map_comp]
    rfl
  have n := (pushΓ Λ f).inv.naturality ((constRestrictScalarsIso σ X).hom.app M)
  have c := constantSheafPullbackIso_unit_map_comp Λ' f M
  rw [Category.assoc] at c
  calc _ = (cstAdj Λ Y).unit.app _ ≫ (Γ' Λ Y).map ((constRestrictScalarsIso σ Y).inv.app M) ≫
        (ModuleCat.restrictScalars σ).map ((Γ' Λ' Y).map ((etalePullbackPushAdj Λ' f).unit.app _) ≫
          (Γ' Λ' Y).map ((push Λ' f).map ((constantSheafPullbackIso Λ' f).hom.app M))) ≫
        (Γ' Λ Y).map ((push Λ f).map ((constRestrictScalarsIso σ X).hom.app M)) := by rw [e1]; rfl
    _ = (ModuleCat.restrictScalars σ).map ((cstAdj Λ' Y).unit.app M ≫ (Γ' Λ' Y).map ((etalePullbackPushAdj Λ' f).unit.app _) ≫
          (Γ' Λ' Y).map ((push Λ' f).map ((constantSheafPullbackIso Λ' f).hom.app M))) ≫
        (Γ' Λ Y).map ((push Λ f).map ((constRestrictScalarsIso σ X).hom.app M)) := by
          rw [reassoc_of% (constRestrictScalarsIso_unit σ Y M)]
          exact (Functor.map_comp_assoc _ _ _ _).symm
    _ = (ModuleCat.restrictScalars σ).map ((cstAdj Λ' X).unit.app M) ≫
        (pushΓ Λ f).inv.app ((restrictScalarsSheaf σ X).obj ((cst Λ' X).obj M)) ≫
        (Γ' Λ Y).map ((push Λ f).map ((constRestrictScalarsIso σ X).hom.app M)) := by
          rw [c, Functor.map_comp]; exact Category.assoc (obj := ModuleCat.{0} Λ) _ _ _
    _ = (ModuleCat.restrictScalars σ).map ((cstAdj Λ' X).unit.app M) ≫
        (Γ' Λ X).map ((constRestrictScalarsIso σ X).hom.app M) ≫ (pushΓ Λ f).inv.app _ := by
          exact congrArg (fun g => (ModuleCat.restrictScalars σ).map ((cstAdj Λ' X).unit.app M) ≫ g) n.symm
    _ = _ := by
      have h5 : (Γ' Λ X).map ((constRestrictScalarsIso σ X).inv.app M) ≫ (Γ' Λ X).map ((constRestrictScalarsIso σ X).hom.app M) ≫
          (pushΓ Λ f).inv.app _ = (pushΓ Λ f).inv.app _ := by
        rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, (Γ' Λ X).map_id, Category.id_comp]
      rw [← constRestrictScalarsIso_unit σ X M]
      exact (Category.assoc (obj := ModuleCat.{0} Λ) _ _ _).trans (congrArg _ h5)
theorem pullbackRestrictScalarsIso_cst (f : X ⟶ Y) (M : ModuleCat.{0} Λ') :
    (pb Λ f).map ((constRestrictScalarsIso σ Y).hom.app M) ≫ (constantSheafPullbackIso Λ f).hom.app _ =
      (pullbackRestrictScalarsIso σ f).hom.app _ ≫ (restrictScalarsSheaf σ X).map ((constantSheafPullbackIso Λ' f).hom.app M) ≫ (constRestrictScalarsIso σ X).hom.app M := by
  apply ((etalePullbackPushAdj Λ f).homEquiv _ _).injective
  rw [← cancel_epi ((constRestrictScalarsIso σ Y).inv.app M)]
  apply ((cstAdj Λ Y).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  exact (unit_comp_restrictScalars_const_pullback σ f M).trans (unit_comp_pullback_restrictScalars_const σ f M).symm
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
set_option backward.isDefEq.respectTransparency false in
lemma conjugateEquiv_comp_baseChange_compat {X Y Z X' Y' Z' : Type*} [Category* X] [Category* Y] [Category* Z]
    [Category* X'] [Category* Y'] [Category* Z']
    {Lf : Y ⥤ X} {Rf : X ⥤ Y} (af : Lf ⊣ Rf) {Lg : Z ⥤ Y} {Rg : Y ⥤ Z} (ag : Lg ⊣ Rg)
    {Lh : Z ⥤ X} {Rh : X ⥤ Z} (ah : Lh ⊣ Rh)
    {Lf' : Y' ⥤ X'} {Rf' : X' ⥤ Y'} (af' : Lf' ⊣ Rf') {SupportCharacterSeparation : Z' ⥤ Y'} {Rg' : Y' ⥤ Z'} (ag' : SupportCharacterSeparation ⊣ Rg')
    {Lh' : Z' ⥤ X'} {Rh' : X' ⥤ Z'} (ah' : Lh' ⊣ Rh')
    (ρX : X' ⥤ X) (ρY : Y' ⥤ Y) (ρZ : Z' ⥤ Z)
    (βf : TwoSquare Rf' ρX ρY Rf) (βg : TwoSquare Rg' ρY ρZ Rg) (βh : TwoSquare Rh' ρX ρZ Rh)
    (p : Lg ⋙ Lf ⟶ Lh) (p' : SupportCharacterSeparation ⋙ Lf' ⟶ Lh')
    (hq : ∀ G, ρZ.map ((conjugateEquiv ah' (ag'.comp af') p').app G) ≫ βg.natTrans.app (Rf'.obj G) ≫
      Rg.map (βf.natTrans.app G) =
      βh.natTrans.app G ≫ (conjugateEquiv ah (ag.comp af) p).app (ρX.obj G)) (F : Z') :
    p.app (ρZ.obj F) ≫ ((mateEquiv ah' ah).symm βh).natTrans.app F =
      Lf.map (((mateEquiv ag' ag).symm βg).natTrans.app F) ≫
        ((mateEquiv af' af).symm βf).natTrans.app (SupportCharacterSeparation.obj F) ≫ ρX.map (p'.app F) := by
  have u := unit_conjugateEquiv ah (ag.comp af) p (ρZ.obj F)
  have u' := unit_conjugateEquiv ah' (ag'.comp af') p' F
  have mf := unit_mateEquiv_symm af' af βf (SupportCharacterSeparation.obj F)
  have mg := unit_mateEquiv_symm ag' ag βg F
  have mh := unit_mateEquiv_symm ah' ah βh F
  have hq' := hq (Lh'.obj F)
  have nq := (conjugateEquiv ah (ag.comp af) p).naturality (((mateEquiv ah' ah).symm βh).natTrans.app F)
  have nf := βf.natTrans.naturality (p'.app F)
  have ng := βg.natTrans.naturality (af'.unit.app (SupportCharacterSeparation.obj F) ≫ Rf'.map (p'.app F))
  generalize conjugateEquiv ah (ag.comp af) p = q at *
  generalize conjugateEquiv ah' (ag'.comp af') p' = q' at *
  generalize (mateEquiv ah' ah).symm βh = αh at *
  generalize (mateEquiv ag' ag).symm βg = αg at *
  generalize (mateEquiv af' af).symm βf = αf at *
  apply ((ag.comp af).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have u'' := congrArg ρZ.map u'
  clear u' hq
  simp only [TwoSquare.natTrans, Functor.comp_obj, Functor.id_obj, Functor.comp_map,
    Adjunction.comp_unit_app, Functor.map_comp, Category.assoc] at *
  rw [← reassoc_of% u, ← nq, ← reassoc_of% mh, ← hq', reassoc_of% u'']
  have k : Rg.map (af.unit.app (Lg.obj (ρZ.obj F))) ≫ Rg.map (Rf.map (Lf.map (αg.app F))) ≫
      Rg.map (Rf.map (αf.app (SupportCharacterSeparation.obj F))) =
      Rg.map (αg.app F) ≫ Rg.map (ρY.map (af'.unit.app (SupportCharacterSeparation.obj F))) ≫ Rg.map (βf.app _) := by
    simp only [← Rg.map_comp]
    rw [mf]
    exact congrArg Rg.map (af.unit_naturality_assoc (αg.app F) _)
  rw [reassoc_of% k, ← reassoc_of% mg, reassoc_of% ng, ← Rg.map_comp (βf.app _), ← nf, Rg.map_comp]
variable {Λ : Type} [CommRing Λ] {Λ' : Type} [CommRing Λ'] (σ : Λ →+* Λ') {X Y Z : SmallScheme₂}
theorem pullbackRestrictScalarsIso_pbComp (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (F : Sh Λ' Z) :
    (pbComp Λ f g fg h).hom.app ((restrictScalarsSheaf σ Z).obj F) ≫ (pullbackRestrictScalarsIso σ fg).hom.app F =
      (pb Λ f).map ((pullbackRestrictScalarsIso σ g).hom.app F) ≫ (pullbackRestrictScalarsIso σ f).hom.app ((pb Λ' g).obj F) ≫
        (restrictScalarsSheaf σ X).map ((pbComp Λ' f g fg h).hom.app F) :=
  conjugateEquiv_comp_baseChange_compat (etalePullbackPushAdj Λ f) (etalePullbackPushAdj Λ g) (etalePullbackPushAdj Λ fg) (etalePullbackPushAdj Λ' f) (etalePullbackPushAdj Λ' g) (etalePullbackPushAdj Λ' fg) _ _ _
    (pushRestrictScalarsSq σ f) (pushRestrictScalarsSq σ g) (pushRestrictScalarsSq σ fg) _ _ (fun G => by
      rw [conj_pbComp, conj_pbComp]
      refine Sheaf.hom_ext (NatTrans.ext (funext fun V => ?_))
      rfl) F
def pushRestrictScalarsIso (c : X ⟶ Y) : push Λ' c ⋙ restrictScalarsSheaf σ Y ≅ restrictScalarsSheaf σ X ⋙ push Λ c := Iso.refl _
theorem pullbackRestrictScalarsIso_counit (c : X ⟶ Y) (G : Sh Λ' X) :
    (pb Λ c).map ((pushRestrictScalarsIso σ c).hom.app G) ≫ (etalePullbackPushAdj Λ c).counit.app ((restrictScalarsSheaf σ X).obj G) =
      (pullbackRestrictScalarsIso σ c).hom.app ((push Λ' c).obj G) ≫ (restrictScalarsSheaf σ X).map ((etalePullbackPushAdj Λ' c).counit.app G) :=
  mateEquiv_counit_symm (etalePullbackPushAdj Λ' c) (etalePullbackPushAdj Λ c) (pushRestrictScalarsSq σ c) G
theorem pullbackRestrictScalarsIso_unit (c : X ⟶ Y) (F : Sh Λ' Y) :
    (restrictScalarsSheaf σ Y).map ((etalePullbackPushAdj Λ' c).unit.app F) ≫ (pushRestrictScalarsIso σ c).hom.app ((pb Λ' c).obj F) =
      (etalePullbackPushAdj Λ c).unit.app ((restrictScalarsSheaf σ Y).obj F) ≫ (push Λ c).map ((pullbackRestrictScalarsIso σ c).hom.app F) :=
  unit_mateEquiv_symm (etalePullbackPushAdj Λ' c) (etalePullbackPushAdj Λ c) (pushRestrictScalarsSq σ c) F
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
def separableGeomPoint (X : SmallScheme₂) (s : X) : GrothendieckTopology.Point.{0} X.smallEtaleTopology :=
  Scheme.pointSmallEtale ((Scheme.SpecToEquivOfField (SeparableClosure (X.residueField s)) _).2
    ⟨s, CommRingCat.ofHom (algebraMap (X.residueField s) _)⟩)
def skyscraperAt (R : Type) [CommRing R] (X : SmallScheme₂) (s : X) : ModuleCat.{0} R ⥤ Sh R X :=
  (separableGeomPoint X s).skyscraperSheafFunctor
def stalkAt₂ (R : Type) [CommRing R] (X : SmallScheme₂) (s : X) : Sh R X ⥤ ModuleCat.{0} R :=
  (separableGeomPoint X s).sheafFiber
def stalkSkyscraperAdj (R : Type) [CommRing R] (X : SmallScheme₂) (s : X) : stalkAt₂ R X s ⊣ skyscraperAt R X s :=
  (separableGeomPoint X s).skyscraperSheafAdjunction
variable {R : Type} [CommRing R] {X : SmallScheme₂}
instance etaleModuleSheaf_hasProductsOfShape (ι : Type) : HasProductsOfShape ι (Sh R X) :=
  (IsGrothendieckAbelian.hasLimits.{0} (Sh R X)).has_limits_of_shape _
instance etale_evaluation_preservesLimits (U : X.Etaleᵒᵖ) : PreservesLimitsOfSize.{0, 0}
    (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} R) ⋙ (evaluation _ _).obj U) := inferInstance
lemma app_epi {A B : ModuleCat.{0} R} (q : A ⟶ B) [Epi q] (U : X.Etaleᵒᵖ) :
    Epi ((sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} R) ⋙ (evaluation _ _).obj U).map
      (Limits.Pi.map fun s => (skyscraperAt R X s).map q)) :=
  epi_map_pi_map _ _ fun s =>
    pi_epi (fun _ : (separableGeomPoint X s).fiber.obj U.unop => q)
lemma subsingleton_ext_prod_skyscraperAt (i : ℕ) (N : ModuleCat.{0} R) :
    Subsingleton (Ext (one R X) (∏ᶜ fun s => (skyscraperAt R X s).obj N) (i + 1)) := by
  have : ∀ s, (skyscraperAt R X s).IsRightAdjoint := fun s => (stalkSkyscraperAdj R X s).isRightAdjoint
  have : ∀ s, PreservesFiniteLimits (skyscraperAt R X s) := fun s => inferInstance
  refine subsingleton_ext_prod_succ (skyscraperAt R X) (fun s I hI => ?_) _ (fun {A B} q _ => ?_) (fun {A B} q _ y => ?_) i N
  · have : PreservesFiniteLimits (stalkAt₂ R X s) :=
      inferInstanceAs (PreservesFiniteLimits (separableGeomPoint X s).sheafFiber)
    exact (stalkSkyscraperAdj R X s).map_injective I hI
  · have : ∀ U, Epi (((sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} R)).map
        (Limits.Pi.map fun s => (skyscraperAt R X s).map q)).app U) := app_epi q
    have := NatTrans.epi_of_epi_app ((sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} R)).map
        (Limits.Pi.map fun s => (skyscraperAt R X s).map q))
    exact (sheafToPresheaf _ _).epi_of_epi_map this
  · have : Epi ((Γ' R X).map (Limits.Pi.map fun s => (skyscraperAt R X s).map q)) := app_epi q _
    exact exists_lift_of_projective_adjunction (cstAdj R X) _ _ y
lemma etaleModuleSheaf_hom_ext_stalkAt {A B : Sh R X} (f g : A ⟶ B) (h : ∀ s, (stalkAt₂ R X s).map f = (stalkAt₂ R X s).map g) :
    f = g :=
  ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyFaithful
    (ModuleCat.{0} R)).map_injective fun ⟨_, ⟨s⟩⟩ => h s
variable {Λ : Type} [CommRing Λ] {Λ' : Type} [CommRing Λ'] (σ : Λ →+* Λ')
instance rsc_preservesLimits (X : SmallScheme₂) : PreservesLimitsOfSize.{0, 0} (restrictScalarsSheaf σ X) := by
  have : PreservesLimitsOfSize.{0, 0} (restrictScalarsSheaf σ X ⋙ sheafToPresheaf _ _) :=
    inferInstanceAs (PreservesLimitsOfSize.{0, 0}
      (sheafToPresheaf _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars σ)))
  exact preservesLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)
lemma mod_bij (N : ModuleCat.{0} Λ') : Function.Bijective fun h : ModuleCat.of Λ' Λ' ⟶ N =>
    (ConcreteCategory.ofHom (C := ModuleCat.{0} Λ) (X := ModuleCat.of Λ Λ)
    (Y := (ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ'))
    (LinearMap.toSpanSingleton Λ ((ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ')) (1 : Λ'))) ≫
      (ModuleCat.restrictScalars σ).map h := by
  constructor
  · intro a b h
    have := congrArg (fun k : ModuleCat.of Λ Λ ⟶ (ModuleCat.restrictScalars σ).obj N => k.hom (1 : Λ)) h
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    change a.hom (σ 1 • (1 : Λ')) = b.hom (σ 1 • (1 : Λ')) at this
    simpa using this
  · intro k
    refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton Λ' N (k.hom (1 : Λ))), ?_⟩
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    change (σ 1 • (1 : Λ')) • (show N from k.hom (1 : Λ)) = k.hom 1
    rw [map_one, smul_eq_mul, mul_one]
    exact one_smul Λ' (show N from k.hom (1 : Λ))
lemma bijective_comp_map_of_bijective {M M' S S' : Type*} [Category* M] [Category* M'] [Category* S] [Category* S']
    {c : M ⥤ S} {g : S ⥤ M} (adj : c ⊣ g) {c' : M' ⥤ S'} {g' : S' ⥤ M'} (adj' : c' ⊣ g')
    (r : M' ⥤ M) (ρ : S' ⥤ S) (e : ρ ⋙ g ≅ g' ⋙ r) {P : M} {P' : M'} (t : P ⟶ r.obj P')
    (v : c.obj (r.obj P') ⟶ ρ.obj (c'.obj P'))
    (hv : adj.unit.app _ ≫ g.map v ≫ e.hom.app _ = r.map (adj'.unit.app P'))
    (ht : ∀ N, Function.Bijective fun h : P' ⟶ N => t ≫ r.map h) (F : S') :
    Function.Bijective fun k : c'.obj P' ⟶ F => (c.map t ≫ v) ≫ ρ.map k := by
  have h : ((fun z => z ≫ e.hom.app F) ∘ adj.homEquiv _ _) ∘
      (fun k : c'.obj P' ⟶ F => (c.map t ≫ v) ≫ ρ.map k) =
      (fun h : P' ⟶ g'.obj F => t ≫ r.map h) ∘ adj'.homEquiv _ _ := by
    funext k
    have n := e.hom.naturality k
    dsimp at n hv
    simp [Adjunction.homEquiv_unit, n, reassoc_of% hv]
  have hb : Function.Bijective ((fun z => z ≫ e.hom.app F) ∘ adj.homEquiv P (ρ.obj F)) :=
    ((Iso.refl P).homCongr (e.app F)).bijective.comp (Equiv.bijective _) |>.imp
      (fun a => by convert a; simp) (fun a => by convert a; simp)
  exact (Function.Bijective.of_comp_iff' hb _).1 (h ▸ (ht _).comp (Equiv.bijective _))
theorem bijective_ext_restrictScalars (F : Sh Λ' X) (n : ℕ) : Function.Bijective fun x : Ext (one Λ' X) F n =>
    (Ext.mk₀ (restrictScalarsUnit σ X)).comp (x.mapExactFunctor (restrictScalarsSheaf σ X)) (zero_add n) := by
  refine bijective_ext_mapExactFunctor (restrictScalarsSheaf σ X) (restrictScalarsUnit σ X) (fun F => ?_) (fun F => ?_) F n
  · exact bijective_comp_map_of_bijective (cstAdj Λ X) (cstAdj Λ' X) (ModuleCat.restrictScalars σ) (restrictScalarsSheaf σ X) (Iso.refl _) _ _
      ((congrArg _ (Category.comp_id _)).trans (constRestrictScalarsIso_unit σ X _)) (mod_bij σ) F
  · obtain ⟨N, f, hf⟩ := exists_mono_to_prod_of_jointly_faithful (stalkSkyscraperAdj Λ' X) etaleModuleSheaf_hom_ext_stalkAt F
    refine ⟨_, f, hf, fun i => subsingleton_ext_prod_skyscraperAt i N, fun i => ?_⟩
    exact subsingleton_ext_of_iso₂ (PreservesProduct.iso (restrictScalarsSheaf σ X) _ ≪≫ Limits.Pi.mapIso fun s =>
      (sheafCompose_skyscraper_iso (separableGeomPoint X s) (ModuleCat.restrictScalars σ) N).some) _
      (subsingleton_ext_prod_skyscraperAt i ((ModuleCat.restrictScalars σ).obj N))
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ Λ' Λ'' : Type} [CommRing Λ] [CommRing Λ'] [CommRing Λ''] (σ : Λ →+* Λ') (σ' : Λ' →+* Λ'') {X Y : SmallScheme₂}
structure RestrictScalarsIdentification (N : ModuleCat.{0} Λ) (M : ModuleCat.{0} Λ') where
  e : M ≃+ N
  smul : ∀ (r : Λ) (m : M), e (σ r • m) = r • e m
variable {σ σ'}
def RestrictScalarsIdentification.iso {N : ModuleCat.{0} Λ} {M : ModuleCat.{0} Λ'} (r : RestrictScalarsIdentification σ N M) : (ModuleCat.restrictScalars σ).obj M ≅ N :=
  LinearEquiv.toModuleIso (show ((ModuleCat.restrictScalars σ).obj M) ≃ₗ[Λ] N from { r.e with map_smul' := r.smul })
def RestrictScalarsIdentification.trans {N : ModuleCat.{0} Λ} {M : ModuleCat.{0} Λ'} {L : ModuleCat.{0} Λ''} (r : RestrictScalarsIdentification σ N M) (r' : RestrictScalarsIdentification σ' M L) :
    RestrictScalarsIdentification (σ'.comp σ) N L := ⟨r'.e.trans r.e, fun a m => by simp [← r.smul, ← r'.smul]⟩
variable {N N₁ N₂ : ModuleCat.{0} Λ} {M M₁ M₂ : ModuleCat.{0} Λ'} {L : ModuleCat.{0} Λ''}
def RestrictScalarsIdentification.sh (r : RestrictScalarsIdentification σ N M) (X : SmallScheme₂) : (restrictScalarsSheaf σ X).obj ((cst Λ' X).obj M) ≅ (cst Λ X).obj N :=
  (constRestrictScalarsIso σ X).app M ≪≫ (cst Λ X).mapIso r.iso
def RestrictScalarsIdentification.ext (r₁ : RestrictScalarsIdentification σ N₁ M₁) (r₂ : RestrictScalarsIdentification σ N₂ M₂) {i : ℕ} (y : Ext ((cst Λ' X).obj M₁) ((cst Λ' X).obj M₂) i) :
    Ext ((cst Λ X).obj N₁) ((cst Λ X).obj N₂) i :=
  (Ext.mk₀ (r₁.sh X).inv).comp ((y.mapExactFunctor (restrictScalarsSheaf σ X)).comp (Ext.mk₀ (r₂.sh X).hom) (add_zero i)) (zero_add i)
lemma bijective_ext_comp_mk_iso {C : Type*} [Category C] [Abelian C] [HasExt C] {A B B' : C} (e : B ≅ B') (i : ℕ) :
    Function.Bijective fun y : Ext A B i => y.comp (Ext.mk₀ e.hom) (add_zero i) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun y => y.comp (Ext.mk₀ e.inv) (add_zero i), fun y => ?_, fun y => ?_⟩
  · simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id]
  · simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id]
lemma chg_bij (r : RestrictScalarsIdentification σ N M) (X : SmallScheme₂) (i : ℕ) : Function.Bijective fun x : ConstantSheafCohomology X M i =>
    (Ext.mk₀ (restrictScalarsUnit σ X)).comp ((x.mapExactFunctor (restrictScalarsSheaf σ X)).comp (Ext.mk₀ (r.sh X).hom) (add_zero i)) (zero_add i) := by
  have h := (bijective_ext_comp_mk_iso (r.sh X) i).comp (bijective_ext_restrictScalars σ ((cst Λ' X).obj M) i)
  convert h using 1
  funext x
  simp only [Function.comp_apply]
  exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm
def RestrictScalarsIdentification.chg (r : RestrictScalarsIdentification σ N M) (X : SmallScheme₂) (i : ℕ) : ConstantSheafCohomology X M i ≃+ ConstantSheafCohomology X N i :=
  AddEquiv.ofBijective
    ({ toFun := fun x => (Ext.mk₀ (restrictScalarsUnit σ X)).comp
        ((x.mapExactFunctor (restrictScalarsSheaf σ X)).comp (Ext.mk₀ (r.sh X).hom) (add_zero i)) (zero_add i)
       map_zero' := by simp
       map_add' := fun x y => by simp [Ext.add_comp, Ext.comp_add] } : ConstantSheafCohomology X M i →+ ConstantSheafCohomology X N i) (chg_bij r X i)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {σ : Λ →+* Λ'} {X : SmallScheme₂}
variable {N N₁ N₂ : ModuleCat.{0} Λ} {M M₁ M₂ : ModuleCat.{0} Λ'}
theorem restrictScalarsIdentification_chg_apply (r : RestrictScalarsIdentification σ N M) (i : ℕ) (x : ConstantSheafCohomology X M i) : r.chg X i x = (Ext.mk₀ (restrictScalarsUnit σ X)).comp
    ((x.mapExactFunctor (restrictScalarsSheaf σ X)).comp (Ext.mk₀ (r.sh X).hom) (add_zero i)) (zero_add i) := rfl
theorem etaleExt_map_apply {M M' : ModuleCat.{0} Λ} (a : M ⟶ M') (i : ℕ) (x : ConstantSheafCohomology X M i) :
    ConstantSheafCohomology.map X a i x = x.comp (Ext.mk₀ ((cst Λ X).map a)) (add_zero i) := rfl
theorem rsc_map_smul_id (F : Sh Λ' X) (a : Λ) : (restrictScalarsSheaf σ X).map (σ a • 𝟙 F) = a • 𝟙 ((restrictScalarsSheaf σ X).obj F) := by
  apply Sheaf.hom_ext; ext V m; rfl
theorem restrictScalarsIdentification_sh_naturality (r₁ : RestrictScalarsIdentification σ N₁ M₁) (r₂ : RestrictScalarsIdentification σ N₂ M₂) (a : M₁ ⟶ M₂) (b : N₁ ⟶ N₂)
    (h : ∀ m, r₂.e (a m) = b (r₁.e m)) :
    (restrictScalarsSheaf σ X).map ((cst Λ' X).map a) ≫ (r₂.sh X).hom = (r₁.sh X).hom ≫ (cst Λ X).map b := by
  have n := (constRestrictScalarsIso σ X).hom.naturality a
  simp only [RestrictScalarsIdentification.sh, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  rw [← Category.assoc]
  erw [n]
  rw [Category.assoc, Category.assoc, Functor.comp_map, ← (cst Λ X).map_comp, ← (cst Λ X).map_comp]
  congr 2
  ext m
  exact h m
theorem RestrictScalarsIdentification.chg_smul (r : RestrictScalarsIdentification σ N M) (i : ℕ) (a : Λ) (x : ConstantSheafCohomology X M i) : r.chg X i (σ a • x) = a • r.chg X i x := by
  rw [restrictScalarsIdentification_chg_apply, restrictScalarsIdentification_chg_apply, Ext.smul_eq_comp_mk₀ x (σ a)]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, rsc_map_smul_id, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Linear.smul_comp, Category.id_comp, Ext.mk₀_smul, Ext.comp_smul, Ext.comp_smul]
theorem RestrictScalarsIdentification.chg_map (r₁ : RestrictScalarsIdentification σ N₁ M₁) (r₂ : RestrictScalarsIdentification σ N₂ M₂) (a : M₁ ⟶ M₂) (b : N₁ ⟶ N₂) (h : ∀ m, r₂.e (a m) = b (r₁.e m))
    (i : ℕ) (x : ConstantSheafCohomology X M₁ i) : r₂.chg X i (ConstantSheafCohomology.map X a i x) = ConstantSheafCohomology.map X b i (r₁.chg X i x) := by
  rw [restrictScalarsIdentification_chg_apply, restrictScalarsIdentification_chg_apply, etaleExt_map_apply, etaleExt_map_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, restrictScalarsIdentification_sh_naturality r₁ r₂ a b h]
theorem RestrictScalarsIdentification.chg_comp (r₁ : RestrictScalarsIdentification σ N₁ M₁) (r₂ : RestrictScalarsIdentification σ N₂ M₂) {i j k : ℕ} (h : i + j = k) (x : ConstantSheafCohomology X M₁ i)
    (y : Ext ((cst Λ' X).obj M₁) ((cst Λ' X).obj M₂) j) :
    r₂.chg X k (x.comp y h) = (r₁.chg X i x).comp (r₁.ext r₂ y) h := by
  rw [restrictScalarsIdentification_chg_apply, restrictScalarsIdentification_chg_apply, RestrictScalarsIdentification.ext, Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc (Ext.mk₀ _) _ _ (zero_add i) h (by omega), Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]
theorem restrictScalarsUnit_eq (r₁ : RestrictScalarsIdentification σ N₁ (ModuleCat.of Λ' Λ')) (a : ModuleCat.of Λ Λ ⟶ N₁)
    (ha : a (1 : Λ) = r₁.e (1 : Λ')) : restrictScalarsUnit σ X = (cst Λ X).map a ≫ (r₁.sh X).inv := by
  rw [Iso.eq_comp_inv]
  simp only [restrictScalarsUnit, RestrictScalarsIdentification.sh, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  rw [← Functor.map_comp]
  congr 1
  ext : 1
  apply LinearMap.ext_ring
  show r₁.e _ = _
  convert ha.symm using 2
  exact congrArg r₁.e (one_smul Λ (show ↑((ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ')) from (1 : Λ')))
theorem RestrictScalarsIdentification.chg_eq_ext (r₁ : RestrictScalarsIdentification σ N₁ (ModuleCat.of Λ' Λ')) (r₂ : RestrictScalarsIdentification σ N₂ M₂) (a : ModuleCat.of Λ Λ ⟶ N₁)
    (ha : a (1 : Λ) = r₁.e (1 : Λ')) (i : ℕ) (y : ConstantSheafCohomology X M₂ i) :
    r₂.chg X i y = (Ext.mk₀ ((cst Λ X).map a)).comp (r₁.ext r₂ y) (zero_add i) := by
  rw [restrictScalarsIdentification_chg_apply, RestrictScalarsIdentification.ext, Ext.mk₀_comp_mk₀_assoc, ← restrictScalarsUnit_eq r₁ a ha]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
section abstract
universe w w' w'' u u' u'' v v' v''
variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {E : Type u''} [Category.{v''} E] [Abelian E]
lemma ext_mapExactFunctor_trans [HasExt.{w} C] [HasExt.{w'} D] [HasExt.{w''} E] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (H : C ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] (τ : H ⟶ F ⋙ G)
    {A B : C} {A' B' : D} {A'' B'' : E} (u : A' ⟶ F.obj A) (v : A'' ⟶ G.obj A') (w : A'' ⟶ H.obj A)
    (s : F.obj B ⟶ B') (t : G.obj B' ⟶ B'') (q : H.obj B ⟶ B'')
    (h₁ : w ≫ τ.app A = v ≫ G.map u) (h₂ : τ.app B ≫ G.map s ≫ t = q) {n : ℕ} (x : Ext.{w} A B n) :
    (Ext.mk₀ w).comp ((x.mapExactFunctor H).comp (Ext.mk₀ q) (add_zero n)) (zero_add n) =
      ((Ext.mk₀ v).comp ((((Ext.mk₀ u).comp ((x.mapExactFunctor F).comp (Ext.mk₀ s) (add_zero n)) (zero_add n) :
        Ext.{w'} _ _ n).mapExactFunctor G).comp (Ext.mk₀ t) (add_zero n)) (zero_add n) : Ext.{w''} _ _ n) := by
  have e := ext_map_nat τ x
  rw [ext_map_comp.{w, w', w''} F G x] at e
  let y : Ext.{w''} (G.obj (F.obj A)) (G.obj (F.obj B)) n := (x.mapExactFunctor F).mapExactFunctor G
  let a : H.obj A ⟶ G.obj (F.obj A) := τ.app A
  let b : H.obj B ⟶ G.obj (F.obj B) := τ.app B
  have e' : (Ext.mk₀ a).comp y (zero_add n) = (x.mapExactFunctor H).comp (Ext.mk₀ b) (add_zero n) := e
  have h₁' : w ≫ a = v ≫ G.map u := h₁
  have h₂' : b ≫ G.map s ≫ t = q := h₂
  rw [← h₂', ← Ext.mk₀_comp_mk₀ b, ← Ext.comp_assoc_of_third_deg_zero (x.mapExactFunctor H), ← e', Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, h₁', Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc]
end abstract
variable {Λ Λ' Λ'' : Type} [CommRing Λ] [CommRing Λ'] [CommRing Λ''] (σ : Λ →+* Λ') (σ' : Λ' →+* Λ'') {X : SmallScheme₂}
def restrictScalarsCompMap (X : SmallScheme₂) : restrictScalarsSheaf (σ'.comp σ) X ⟶ restrictScalarsSheaf σ' X ⋙ restrictScalarsSheaf σ X where
  app F := ⟨Functor.whiskerLeft F.obj (ModuleCat.restrictScalarsComp σ σ').hom⟩
  naturality _ _ φ := Sheaf.hom_ext (NatTrans.ext (funext fun V =>
    (ModuleCat.restrictScalarsComp σ σ').hom.naturality (φ.hom.app V)))
lemma constRestrictScalarsIso_inv_unit_apply (M : ModuleCat.{0} Λ') (m : M) :
    ((Γ' Λ X).map ((constRestrictScalarsIso σ X).inv.app M)).hom (((cstAdj Λ X).unit.app ((ModuleCat.restrictScalars σ).obj M)).hom m) =
      ((cstAdj Λ' X).unit.app M).hom m := by
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (constRestrictScalarsIso_unit σ X M)) m
  exact h
lemma constRestrictScalarsIso_comp (L : ModuleCat.{0} Λ'') :
    (constRestrictScalarsIso (σ'.comp σ) X).inv.app L ≫ (restrictScalarsCompMap σ σ' X).app _ =
      (cst Λ X).map ((ModuleCat.restrictScalarsComp σ σ').hom.app L) ≫ (constRestrictScalarsIso σ X).inv.app _ ≫
        (restrictScalarsSheaf σ X).map ((constRestrictScalarsIso σ' X).inv.app L) := by
  apply ((cstAdj Λ X).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left]
  simp only [Adjunction.homEquiv_unit]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  have h1 := constRestrictScalarsIso_inv_unit_apply (X := X) (σ'.comp σ) L m
  have h2 := constRestrictScalarsIso_inv_unit_apply (X := X) σ ((ModuleCat.restrictScalars σ').obj L) m
  have h3 := constRestrictScalarsIso_inv_unit_apply (X := X) σ' L m
  exact h1.trans (h3.symm.trans (congrArg ((Γ' Λ' X).map ((constRestrictScalarsIso σ' X).inv.app L)).hom h2.symm))
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ Λ' Λ'' : Type} [CommRing Λ] [CommRing Λ'] [CommRing Λ''] (σ : Λ →+* Λ') (σ' : Λ' →+* Λ'') {X : SmallScheme₂}
lemma constRestrictScalarsIso_inv_naturality {M M' : ModuleCat.{0} Λ'} (a : M ⟶ M') :
    (constRestrictScalarsIso σ X).inv.app M ≫ (restrictScalarsSheaf σ X).map ((cst Λ' X).map a) =
      (cst Λ X).map ((ModuleCat.restrictScalars σ).map a) ≫ (constRestrictScalarsIso σ X).inv.app M' :=
  ((constRestrictScalarsIso σ X).inv.naturality a).symm
lemma neews_key {N : ModuleCat.{0} Λ} {M : ModuleCat.{0} Λ'} {L : ModuleCat.{0} Λ''}
    (a : N ⟶ (ModuleCat.restrictScalars σ).obj M) (b : M ⟶ (ModuleCat.restrictScalars σ').obj L)
    (c : N ⟶ (ModuleCat.restrictScalars (σ'.comp σ)).obj L) (h : ∀ n, (c.hom n : L) = b.hom (a.hom n)) :
    ((cst Λ X).map c ≫ (constRestrictScalarsIso (σ'.comp σ) X).inv.app L) ≫ (restrictScalarsCompMap σ σ' X).app _ =
      ((cst Λ X).map a ≫ (constRestrictScalarsIso σ X).inv.app M) ≫
        (restrictScalarsSheaf σ X).map ((cst Λ' X).map b ≫ (constRestrictScalarsIso σ' X).inv.app L) := by
  have e : c ≫ (ModuleCat.restrictScalarsComp σ σ').hom.app L = a ≫ (ModuleCat.restrictScalars σ).map b :=
    ModuleCat.hom_ext (LinearMap.ext h)
  have e1 := congrArg (fun g => (cst Λ X).map c ≫ g) (constRestrictScalarsIso_comp (X := X) σ σ' L)
  have e2 := congrArg (fun g => (cst Λ X).map a ≫ g ≫ (restrictScalarsSheaf σ X).map ((constRestrictScalarsIso σ' X).inv.app L))
    (constRestrictScalarsIso_inv_naturality (X := X) σ b)
  refine (Category.assoc _ _ _).trans (e1.trans ?_)
  refine (((cst Λ X).map_comp_assoc _ _ _).symm.trans ?_)
  refine (congrArg (fun g => (cst Λ X).map g ≫ _) e).trans ?_
  refine ((cst Λ X).map_comp_assoc _ _ _).trans ?_
  refine Eq.trans ?_ (e2.symm.trans ?_)
  · exact congrArg (fun g => (cst Λ X).map a ≫ g) (Category.assoc _ _ _).symm
  · simp only [Functor.map_comp, Category.assoc]
lemma restrictScalarsUnit_comp : restrictScalarsUnit (σ'.comp σ) X ≫ (restrictScalarsCompMap σ σ' X).app _ =
    restrictScalarsUnit σ X ≫ (restrictScalarsSheaf σ X).map (restrictScalarsUnit σ' X) := by
  refine neews_key σ σ' _ _ _ fun n => ?_
  show σ' (σ n) * 1 = σ' (σ n * 1) * 1
  rw [mul_one (σ n)]
variable {σ σ'} {N : ModuleCat.{0} Λ} {M : ModuleCat.{0} Λ'} {L : ModuleCat.{0} Λ''}
lemma restrictScalarsIdentification_sh_trans (r : RestrictScalarsIdentification σ N M) (r' : RestrictScalarsIdentification σ' M L) :
    (restrictScalarsCompMap σ σ' X).app _ ≫ (restrictScalarsSheaf σ X).map (r'.sh X).hom ≫ (r.sh X).hom = ((r.trans r').sh X).hom := by
  have e : ((r.trans r').sh X).inv ≫ (restrictScalarsCompMap σ σ' X).app _ = (r.sh X).inv ≫ (restrictScalarsSheaf σ X).map (r'.sh X).inv :=
    neews_key σ σ' r.iso.inv r'.iso.inv (r.trans r').iso.inv fun _ => rfl
  have e' : (restrictScalarsCompMap σ σ' X).app _ = ((r.trans r').sh X).hom ≫ (r.sh X).inv ≫ (restrictScalarsSheaf σ X).map (r'.sh X).inv :=
    (Iso.inv_comp_eq _).1 e
  have e'' : ((r.sh X).inv ≫ (restrictScalarsSheaf σ X).map (r'.sh X).inv) ≫ (restrictScalarsSheaf σ X).map (r'.sh X).hom ≫ (r.sh X).hom = 𝟙 _ := by
    rw [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  refine (congrArg (fun g => g ≫ (restrictScalarsSheaf σ X).map (r'.sh X).hom ≫ (r.sh X).hom) e').trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (fun g => ((r.trans r').sh X).hom ≫ g) e'').trans (Category.comp_id _)
theorem RestrictScalarsIdentification.chg_trans (r : RestrictScalarsIdentification σ N M) (r' : RestrictScalarsIdentification σ' M L) (i : ℕ) (x : ConstantSheafCohomology X L i) :
    (r.trans r').chg X i x = r.chg X i (r'.chg X i x) :=
  ext_mapExactFunctor_trans (restrictScalarsSheaf σ' X) (restrictScalarsSheaf σ X) (restrictScalarsSheaf (σ'.comp σ) X) (restrictScalarsCompMap σ σ' X) (restrictScalarsUnit σ' X) (restrictScalarsUnit σ X)
    (restrictScalarsUnit (σ'.comp σ) X) (r'.sh X).hom (r.sh X).hom ((r.trans r').sh X).hom (restrictScalarsUnit_comp σ σ')
    (restrictScalarsIdentification_sh_trans r r') x
end EtaleCohomologyTheory
end
end
