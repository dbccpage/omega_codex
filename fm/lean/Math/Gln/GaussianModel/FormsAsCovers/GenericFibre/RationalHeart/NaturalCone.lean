import Gln.GaussianModel.Ramanujan.Module.Large.Defs
import Gln.GaussianModel.Ramanujan.Descent.Cone
import Mathlib.Algebra.Homology.Localization
import Mathlib.CategoryTheory.Localization.Composition

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Rational
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Descent CochainComplex

section
open mappingCone
variable {A : Type*} [Category A] [Abelian A] {F F' : A ⥤ A} [F.Additive] [F'.Additive] (τ : F ⟶ F') {K L M : CochainComplex A ℤ}

def Splits (S : ShortComplex (CochainComplex A ℤ)) : Prop := ∀ n, Nonempty (S.map (HomologicalComplex.eval _ _ n)).Splitting

def coneTerm (u : ∀ n, K.X n ⟶ L.X n) (n : ℤ) :
    (mappingCone ((τ.mapHomologicalComplex _).app K)).X n ⟶ (mappingCone ((τ.mapHomologicalComplex _).app L)).X n :=
  (fst _).1.v n (n + 1) rfl ≫ F.map (u _) ≫ (inl ((τ.mapHomologicalComplex _).app L)).v (n + 1) n (by omega) +
    (snd _).v n n (add_zero n) ≫ F'.map (u n) ≫ (inr ((τ.mapHomologicalComplex _).app L)).f n

theorem coneTerm_id (n) : coneTerm τ (fun n => 𝟙 (K.X n)) n = 𝟙 _ := by
  rw [coneTerm, F.map_id, F'.map_id]
  exact (congrArg₂ _ (_ ≫= Category.id_comp _) (_ ≫= Category.id_comp _)).trans (id_X _ n (n + 1) rfl)

theorem coneTerm_comp (u : ∀ n, K.X n ⟶ L.X n) (v : ∀ n, L.X n ⟶ M.X n) (n) : coneTerm τ u n ≫ coneTerm τ v n = coneTerm τ (fun n => u n ≫ v n) n := by
  simp [coneTerm]

theorem coneTerm_add (u v : ∀ n, K.X n ⟶ L.X n) (n) : coneTerm τ u n + coneTerm τ v n = coneTerm τ (fun n => u n + v n) n := by
  simp only [coneTerm, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]; abel

theorem map_f (f : K ⟶ L) (n) : (map _ _ _ _ ((τ.mapHomologicalComplex (.up ℤ)).naturality f).symm).f n = coneTerm τ f.f n := by
  simp [map, desc_f _ _ _ _ n (n + 1) rfl, coneTerm]

def naturalConeFunctor : CochainComplex A ℤ ⥤ CochainComplex A ℤ where
  obj K := mappingCone ((τ.mapHomologicalComplex _).app K)
  map f := map _ _ _ _ ((τ.mapHomologicalComplex (.up ℤ)).naturality f).symm
  map_id _ := HomologicalComplex.hom_ext _ _ fun n => (map_f ..).trans (coneTerm_id τ n)
  map_comp _ _ := HomologicalComplex.hom_ext _ _ fun n => by rw [HomologicalComplex.comp_f, map_f, map_f, map_f, coneTerm_comp]; rfl

theorem naturalConeFunctor_map_f (f : K ⟶ L) (n) : ((naturalConeFunctor τ).map f).f n = coneTerm τ f.f n := map_f ..

instance : (naturalConeFunctor τ).Additive :=
  ⟨HomologicalComplex.hom_ext _ _ fun n => by rw [HomologicalComplex.add_f_apply, naturalConeFunctor_map_f, naturalConeFunctor_map_f, naturalConeFunctor_map_f, coneTerm_add]; rfl⟩

theorem Splits.cone {S : ShortComplex (CochainComplex A ℤ)} (h : Splits S) : Splits (S.map (naturalConeFunctor τ)) := fun n => by
  have id {K : CochainComplex A ℤ} {u : ∀ n, K.X n ⟶ K.X n} (e : ∀ n, u n = 𝟙 _) : coneTerm τ u n = 𝟙 _ := by rw [funext e, coneTerm_id]
  refine ⟨coneTerm τ (K := S.X₂) (L := S.X₁) (h · |>.some.r) n, coneTerm τ (K := S.X₃) (L := S.X₂) (h · |>.some.s) n, ?_, ?_, ?_⟩
  · exact (naturalConeFunctor_map_f τ S.f n =≫ _).trans ((coneTerm_comp ..).trans (id (h · |>.some.f_r)))
  · exact (_ ≫= naturalConeFunctor_map_f τ S.g n).trans ((coneTerm_comp ..).trans (id (h · |>.some.s_g)))
  exact (congrArg₂ _ ((_ ≫= naturalConeFunctor_map_f τ S.f n).trans (coneTerm_comp ..)) ((naturalConeFunctor_map_f τ S.g n =≫ _).trans (coneTerm_comp ..))).trans
    ((coneTerm_add ..).trans (id (h · |>.some.id)))

end

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {r : ℕ} (𝔸 : Axes 𝒜 r) (R : Type) [Ring R] [BigLength R]

abbrev weak : MorphismProperty (GradedComplex 𝒜 R) := (MorphismProperty.isomorphisms _).inverseImage (𝔸.Q R)

instance : (𝔸.Q R).IsLocalization (weak 𝔸 R) :=
  .comp _ _ (HomologicalComplex.homotopyEquivalences _ _) (𝔸.null R).trW _ (fun _ _ _ => id)
    (fun _ _ f h => have := HomotopyCategory.quotient_inverts_homotopyEquivalences _ _ f h; (𝔸.LargeLocalisation R).map_isIso _) fun ⟨K⟩ ⟨L⟩ f h => by
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
    exact ⟨K, L, f, Localization.inverts (𝔸.LargeLocalisation R) (𝔸.null R).trW _ h, ⟨.refl _⟩⟩

structure Operation where
  F : GradedComplex 𝒜 R ⥤ GradedComplex 𝒜 R
  [additive : F.Additive]
  splits {S : ShortComplex (GradedComplex 𝒜 R)} : Splits S → Splits (S.map F)
  weak {K L : GradedComplex 𝒜 R} (f : K ⟶ L) : weak 𝔸 R f → weak 𝔸 R (F.map f)

attribute [instance] Operation.additive
variable {𝔸 R}

theorem Splits.isTri {S : ShortComplex (GradedComplex 𝒜 R)} (h : Splits S) : IsTri ((𝔸.Q R).map S.f) ((𝔸.Q R).map S.g) :=
  𝔸.isTri_Q (HomologicalComplex.shortExact_of_degreewise_shortExact S fun n => (h n).some.shortExact)

theorem exists_splits {X Y Z : 𝔸.Large R} {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsTri f g) : ∃ S, Splits S ∧ Nonempty (.mk f g t.zero ≅ S.map (𝔸.Q R)) := by
  obtain ⟨T, e, d⟩ := ((𝔸.LargeLocalisation R).distTriang_iff _).1 t.choose_spec
  obtain ⟨S, s, ⟨i⟩⟩ := (HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit T).1 d
  replace e := e ≪≫ (𝔸.LargeLocalisation R).mapTriangle.mapIso i
  exact ⟨S, fun n => ⟨s n⟩, ⟨ShortComplex.isoMk (Pretriangulated.Triangle.π₁.mapIso e) (Pretriangulated.Triangle.π₂.mapIso e)
    (Pretriangulated.Triangle.π₃.mapIso e) e.hom.comm₁.symm e.hom.comm₂.symm⟩⟩

namespace Operation

protected def id : Operation 𝔸 R := ⟨𝟭 _, id, fun _ => id⟩
def comp (T U : Operation 𝔸 R) : Operation 𝔸 R := ⟨T.F ⋙ U.F, fun h => U.splits (T.splits h), fun f h => U.weak _ (T.weak f h)⟩

def congr (T : Operation 𝔸 R) {K L} (e : (𝔸.Q R).obj K ≅ (𝔸.Q R).obj L) : (𝔸.Q R).obj (T.F.obj K) ≅ (𝔸.Q R).obj (T.F.obj L) :=
  have i := Localization.fac (W := Rational.weak 𝔸 R) (T.F ⋙ 𝔸.Q R) (fun _ _ => T.weak) (𝔸.Q R)
  (i.app K).symm ≪≫ (Localization.lift _ _ (𝔸.Q R)).mapIso e ≪≫ i.app L

variable {F F' : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜 (ModuleCat.{0} R)} [F.Additive] [F'.Additive] [Derives 𝔸 𝔸 F] [Derives 𝔸 𝔸 F']

variable (𝔸) in
protected def cone (τ : F ⟶ F') : Operation 𝔸 R where
  F := naturalConeFunctor τ
  splits h := h.cone τ
  weak {K L} f (h : IsIso _) :=
    Pretriangulated.isIso₃_of_isIso₁₂ ((𝔸.LargeLocalisation R).mapTriangle.map ((HomotopyCategory.quotient _ _).mapTriangle.map
      (mappingCone.triangleMap _ _ _ _ ((τ.mapHomologicalComplex (.up ℤ)).naturality f).symm)))
      ((𝔸.LargeLocalisation R).map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished _))
      ((𝔸.LargeLocalisation R).map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished _))
      ((NatIso.isIso_map_iff (deriveQ 𝔸 𝔸 F) f).1 ((derive 𝔸 𝔸 F).map_isIso ((𝔸.Q R).map f)))
      ((NatIso.isIso_map_iff (deriveQ 𝔸 𝔸 F') f).1 ((derive 𝔸 𝔸 F').map_isIso ((𝔸.Q R).map f)))

def coneIso (τ : F ⟶ F') {X K} (e : X ≅ (𝔸.Q R).obj K) : cone ((deriveMap 𝔸 𝔸 τ).app X) ≅ (𝔸.Q R).obj ((naturalConeFunctor τ).obj K) :=
  (coneCongr _ _ ((model 𝔸 𝔸 F).strict (model 𝔸 𝔸 F') (τ.mapHomologicalComplex _) e)).symm ≪≫ (𝔸.isTri_cone _).coneIso

end Operation
end FormsAsCovers.GenericFibreTheory.Rational
