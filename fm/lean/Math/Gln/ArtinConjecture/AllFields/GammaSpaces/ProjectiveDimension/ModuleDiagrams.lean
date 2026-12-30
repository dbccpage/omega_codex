import Gln.ArtinConjecture.AllFields.GammaSpaces.ProjectiveDimension.ComplexDimension
open CategoryTheory Limits Abelian
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension

variable {k : Type} [Field k] {I : Type} [SmallCategory I] {Γ : Type} [Group Γ] {V : Type} [AddCommGroup V] [Module k V]

lemma shortExact_of_app {B : Type 1} [Category.{0} B] [Abelian B] {S : ShortComplex (I ⥤ B)}
    (h : ∀ i, (S.map ((evaluation _ _).obj i)).ShortExact) : S.ShortExact :=
  (JointlyReflectIsomorphisms.shortExact_iff (F := (evaluation I B).obj) ⟨fun f h => (NatTrans.isIso_iff_isIso_app f).2 h⟩ S).2 h

variable (k Γ) in
abbrev RepresentationDiagram : Type 1 := SingleObj Γ ⥤ ModuleCat.{0} k

abbrev und (Z : RepresentationDiagram k Γ) : ModuleCat.{0} k := Z.obj (.star Γ)

def arr (g : Γ) : SingleObj.star Γ ⟶ SingleObj.star Γ := g

def rho (Z : RepresentationDiagram k Γ) : Representation k Γ (und Z) where
  toFun g := (Z.map (arr g)).hom
  map_one' := congrArg ModuleCat.Hom.hom (Z.map_id _)
  map_mul' g h := congrArg ModuleCat.Hom.hom (Z.map_comp (arr h) (arr g))

def ofRep (ρ : Representation k Γ V) : RepresentationDiagram k Γ where
  obj _ := .of k V
  map g := ModuleCat.ofHom (ρ g)
  map_id _ := ModuleCat.hom_ext ρ.map_one
  map_comp g h := ModuleCat.hom_ext (ρ.map_mul h g)

variable {Z W U : RepresentationDiagram k Γ}

def lm (f : Z ⟶ W) : und Z →ₗ[k] und W := (f.app _).hom

@[simp] lemma lm_rho (f : Z ⟶ W) (g x) : lm f (rho Z g x) = rho W g (lm f x) := ConcreteCategory.congr_hom (f.naturality (arr g)) x

lemma lm_ext {f g : Z ⟶ W} (h : ∀ x, lm f x = lm g x) : f = g := NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext h))

def homMk (f : und Z →ₗ[k] und W) (h : ∀ g x, f (rho Z g x) = rho W g (f x)) : Z ⟶ W where
  app _ := ModuleCat.ofHom f
  naturality _ _ g := ModuleCat.hom_ext (LinearMap.ext (h g))

@[simp] lemma lm_homMk (f : und Z →ₗ[k] und W) (h) : lm (homMk f h) = f := rfl
@[simp] lemma lm_comp (f : Z ⟶ W) (g : W ⟶ U) (x) : lm (f ≫ g) x = lm g (lm f x) := rfl
lemma lm_injective (f : Z ⟶ W) [Mono f] : Function.Injective (lm f) := (ModuleCat.mono_iff_injective (f.app _)).1 inferInstance
lemma lm_surjective (f : Z ⟶ W) [Epi f] : Function.Surjective (lm f) := (ModuleCat.epi_iff_surjective (f.app _)).1 inferInstance

lemma lm_exact {S : ShortComplex (RepresentationDiagram k Γ)} (h : S.ShortExact) : Function.Exact (lm S.f) (lm S.g) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (h.map_of_exact ((evaluation _ _).obj (.star Γ))).exact

lemma shortExact_of_lm (f : Z ⟶ W) (g : W ⟶ U) (h : Function.Exact (lm f) (lm g)) (hf : Function.Injective (lm f))
    (hg : Function.Surjective (lm g)) : (ShortComplex.mk f g (lm_ext h.apply_apply_eq_zero)).ShortExact :=
  shortExact_of_app fun _ => ModuleCat.shortComplex_shortExact _ h hf hg

def HasMean (ρ : Representation k Γ V) : Prop :=
  ∃ μ : (Γ → V) →ₗ[k] V, (∀ v, μ (fun _ => v) = v) ∧ ∀ g h, μ (fun γ => ρ g (h (g⁻¹ * γ))) = ρ g (μ h)

lemma injective_of_mean (h : HasMean (rho Z)) : Injective Z := by
  obtain ⟨μ, h1, h2⟩ := h
  refine ⟨fun {X Y} f i _ => ?_⟩
  obtain ⟨r, hr⟩ := (lm i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (lm_injective i))
  have hr (x) : r (lm i x) = x := LinearMap.congr_fun hr x
  refine ⟨homMk (μ ∘ₗ LinearMap.pi fun γ => rho Z γ ∘ₗ lm f ∘ₗ r ∘ₗ rho Y γ⁻¹) fun g x => ?_, lm_ext fun x => ?_⟩
  · exact Eq.trans (congrArg μ (funext fun γ => by simp)) (h2 g _)
  · refine Eq.trans (congrArg μ (funext fun γ => ?_)) (h1 _)
    change rho Z γ (lm f (r (rho Y γ⁻¹ (lm i x)))) = _
    rw [← lm_rho i, hr]; simp

section
variable [Fintype Γ]

def HigmanCondition₂ (ρ : Representation k Γ V) : Prop := ∃ θ : V →ₗ[k] V, ∀ v, ∑ g, ρ g (θ (ρ g⁻¹ v)) = v

lemma HigmanCondition₂.hasMean {ρ : Representation k Γ V} (h : HigmanCondition₂ ρ) : HasMean ρ := by
  obtain ⟨θ, h⟩ := h
  refine ⟨∑ g, ρ g ∘ₗ θ ∘ₗ ρ g⁻¹ ∘ₗ LinearMap.proj g, by simpa using h, fun g x => ?_⟩
  simp only [LinearMap.sum_apply, map_sum]
  exact (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun γ => by simp).symm

theorem projective_iff_higman : Projective Z ↔ HigmanCondition₂ (rho Z) := by
  classical
  refine ⟨fun _ => ?_, fun ⟨θ, h⟩ => ⟨fun {E X} f e _ => ?_⟩⟩
  · let τ : Representation k Γ (Γ → und Z) :=
      { toFun g := LinearMap.funLeft k _ (g⁻¹ * ·)
        map_one' := LinearMap.ext fun _ => funext fun _ => by simp
        map_mul' _ _ := LinearMap.ext fun _ => funext fun _ => by simp [mul_assoc] }
    obtain ⟨ε, hε⟩ : ∃ ε : (Γ → und Z) →ₗ[k] und Z, ∀ x, ε x = ∑ g, rho Z g (x g) := ⟨∑ g, rho Z g ∘ₗ LinearMap.proj g, by simp⟩
    have h1 (g x) : ε (τ g x) = rho Z g (ε x) := by
      simp only [hε, map_sum]
      exact (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun γ => by simp [τ]).symm
    have h2 : Function.Surjective ε := fun v => ⟨Pi.single 1 v, by rw [hε, Finset.sum_eq_single 1] <;> simp +contextual⟩
    let e : ofRep τ ⟶ Z := homMk ε h1
    have : Epi e := (NatTrans.epi_iff_epi_app e).2 fun _ => (ModuleCat.epi_iff_surjective _).2 h2
    obtain ⟨s, h3, h4⟩ : ∃ s : und Z →ₗ[k] Γ → und Z, (∀ g v, s (rho Z g v) = τ g (s v)) ∧ ∀ v, ε (s v) = v := by
      obtain ⟨s, hs⟩ := Projective.factors (𝟙 Z) e
      exact ⟨lm s, lm_rho s, fun v => congrArg (lm · v) hs⟩
    exact ⟨LinearMap.proj 1 ∘ₗ s, fun v => by simpa [hε, h3, τ] using h4 v⟩
  · obtain ⟨l, hl⟩ := Module.projective_lifting_property (lm e) (lm f) (lm_surjective e)
    have hl (x) : lm e (l x) = lm f x := LinearMap.congr_fun hl x
    refine ⟨homMk (∑ g, rho E g ∘ₗ l ∘ₗ θ ∘ₗ rho Z g⁻¹) fun g x => ?_, lm_ext fun x => ?_⟩
    · simp only [LinearMap.sum_apply, map_sum]
      exact (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun γ => by simp).symm
    · simpa [hl] using congrArg (lm f) (h x)
end

def elts (Z : I ⥤ Type) : I ⥤ Type where
  obj i := Σ j : Σ j, Z.obj j, j.1 ⟶ i
  map f := ↾fun x => ⟨x.1, x.2 ≫ f⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => by simp
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x => by simp

def elementsDesc {Z E : I ⥤ Type} (u : ∀ j : Σ j, Z.obj j, E.obj j.1) : elts Z ⟶ E where
  app _ := ↾fun x => E.map x.2 (u x.1)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x => ConcreteCategory.congr_hom (E.map_comp x.2 f) _

lemma projective_free (Ω : I ⥤ Type)
    (h : ∀ (E X : I ⥤ Type) (f : Ω ⟶ X) (e : E ⟶ X), (∀ i, Function.Surjective (e.app i)) → ∃ l, l ≫ e = f) :
    Projective (Ω ⋙ ModuleCat.free k) := by
  let adj := (ModuleCat.adj k).whiskerRight I
  change Projective (((Functor.whiskeringRight I _ _).obj (ModuleCat.free k)).obj Ω)
  refine ⟨fun f e _ => ?_⟩
  obtain ⟨l, hl⟩ := h _ _ (adj.homEquiv _ _ f) (((Functor.whiskeringRight I _ _).obj (forget _)).map e)
    fun i => (ModuleCat.epi_iff_surjective (e.app i)).1 inferInstance
  exact ⟨(adj.homEquiv _ _).symm l, by rw [← adj.homEquiv_naturality_right_symm, hl, Equiv.symm_apply_apply]⟩

lemma exists_epi (Z : I ⥤ ModuleCat.{0} k) : ∃ e : elts (Z ⋙ forget _) ⋙ ModuleCat.free k ⟶ Z, Epi e := by
  let adj := (ModuleCat.adj k).whiskerRight I
  obtain ⟨e, he⟩ := (adj.homEquiv (elts (Z ⋙ forget _)) Z).surjective (elementsDesc (·.2))
  rw [adj.homEquiv_unit] at he
  exact ⟨e, (NatTrans.epi_iff_epi_app e).2 fun i => (ModuleCat.epi_iff_surjective _).2 fun z =>
    ⟨_, (ConcreteCategory.congr_hom (NatTrans.congr_app he i) ⟨⟨i, z⟩, 𝟙 i⟩).trans (ConcreteCategory.congr_hom (Z.map_id i) z)⟩⟩

scoped instance enoughProjectives : EnoughProjectives (I ⥤ ModuleCat.{0} k) := by
  refine ⟨fun Z => ?_⟩
  obtain ⟨e, _⟩ := exists_epi Z
  have (Z : I ⥤ Type) : Projective (elts Z ⋙ ModuleCat.free k) := projective_free _ fun E X f e he => by
    choose u hu using fun j : Σ j, Z.obj j => he j.1 (f.app _ ⟨j, 𝟙 _⟩)
    refine ⟨elementsDesc u, NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ ?_)⟩
    rintro ⟨j, a⟩
    exact (NatTrans.naturality_apply e a (u j)).trans <| (congrArg (X.map a) (hu j)).trans <|
      (NatTrans.naturality_apply f a _).symm.trans (congrArg (fun a => f.app i ⟨j, a⟩) (Category.id_comp a))
  exact ⟨{ p := _, f := e }⟩

scoped instance grothendieck {B : Type 1} [Category.{0} B] [Abelian B] [IsGrothendieckAbelian.{0} B] : IsGrothendieckAbelian.{0} (I ⥤ B) where
  ab5OfSize := ⟨fun _ _ _ => inferInstance⟩
  hasSeparator := HasSeparator.of_equivalence (opOpEquivalence I).congrLeft

abbrev action (Ω : SingleObj Γ ⥤ Type) : MulAction Γ (Ω.obj (.star Γ)) where
  smul g x := Ω.map (arr g) x
  one_smul := ConcreteCategory.congr_hom (Ω.map_id _)
  mul_smul g h := ConcreteCategory.congr_hom (Ω.map_comp (arr h) (arr g))

lemma lift_free {Ω E X : Type} (_ : MulAction Γ Ω) (_ : MulAction Γ E) (_ : MulAction Γ X) (h : ∀ (g g' : Γ) (x : Ω), g • x = g' • x → g = g')
    (f : Ω → X) (e : E → X) (hf : ∀ (g : Γ) x, f (g • x) = g • f x) (he : ∀ (g : Γ) x, e (g • x) = g • e x) (s : Function.Surjective e) :
    ∃ l : Ω → E, (∀ (g : Γ) x, l (g • x) = g • l x) ∧ ∀ x, e (l x) = f x := by
  obtain ⟨r, h1, h2⟩ : ∃ r : Ω → Ω, (∀ (g : Γ) x, r (g • x) = r x) ∧ ∀ x, ∃ g : Γ, g • r x = x :=
    ⟨fun x => (_root_.Quotient.mk (MulAction.orbitRel Γ Ω) x).out, fun g x => congrArg _ (_root_.Quotient.sound ⟨g, rfl⟩),
      fun x => (MulAction.orbitRel Γ Ω).symm (Quotient.mk_out x)⟩
  choose c hc using h2
  choose s hs using s
  have this (g x) : c (g • x) = g * c x := h _ _ (r x) (by rw [mul_smul, hc, ← h1 g x, hc])
  exact ⟨fun x => c x • s (f (r x)), fun g x => by simp only [this, h1, mul_smul], fun x => by rw [he, hs, ← hf, hc]⟩

theorem projective_res (u : SingleObj Γ ⥤ I) (hu : ∀ j (a : j ⟶ u.obj (.star Γ)) g g', a ≫ u.map (arr g) = a ≫ u.map (arr g') → g = g')
    (Z : I ⥤ ModuleCat.{0} k) (_ : Projective Z) : Projective (u ⋙ Z) := by
  obtain ⟨e, _⟩ := exists_epi Z
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 Z) e
  have h (Z : I ⥤ Type) : Projective ((u ⋙ elts Z) ⋙ ModuleCat.free k) := projective_free _ fun E X f e he => by
    obtain ⟨l, h1, h2⟩ := lift_free (action (u ⋙ elts Z)) (action E) (action X)
      (fun g g' x h => hu _ x.2 g g' (sigma_mk_injective (β := fun j : Σ j, Z.obj j => j.1 ⟶ u.obj (.star Γ)) h)) (f.app _) (e.app _)
      (fun g => NatTrans.naturality_apply f (arr g)) (fun g => NatTrans.naturality_apply e (arr g)) (he _)
    exact ⟨{ app _ := ↾l, naturality _ _ g := ConcreteCategory.hom_ext _ _ (h1 g) },
      NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ h2)⟩
  exact @Retract.projective _ _ _ _ (Retract.map ⟨s, e, hs⟩ ((Functor.whiskeringLeft _ _ _).obj u)) (h _)

theorem projective_of_dim [Finite Γ] {r : ℕ} (h : HasProjectiveDimensionLT Z (r + 1)) : Projective Z := by
  have := Fintype.ofFinite Γ
  induction r generalizing Z with
  | zero => exact (projective_iff_hasProjectiveDimensionLT_one (X := Z)).2 h
  | succ r ih =>
    have hS := shortExact_ker (Projective.π Z)
    have := injective_of_mean (projective_iff_higman.1 (ih ((hS.hasProjectiveDimensionLT_X₃_iff r (Projective.projective_over Z)).1 h))).hasMean
    exact Retract.projective (Y := Projective.over Z) ⟨_, _, hS.splittingOfInjective.s_g⟩

end ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension
