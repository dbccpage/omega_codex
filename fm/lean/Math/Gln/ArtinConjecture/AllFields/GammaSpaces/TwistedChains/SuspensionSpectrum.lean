import Gln.ArtinConjecture.AllFields.GammaSpaces.TwistedChains.StableChains
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.InductionDefs
open CategoryTheory Limits HomologicalComplex Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Twist

variable (R : Type) [CommRing R] {A : Type} [CommGroup A]

theorem exists_freeBasis (S : Type) : ∃ b : Module.Basis S R ((lin R).obj ((Functor.const _).obj S ⊗ GammaSet₂.unit)),
    ∀ s, b s = linMk R (X := (Functor.const _).obj S ⊗ GammaSet₂.unit) (s, some ()) := by
  let X := (Functor.const _).obj S ⊗ GammaSet₂.unit
  let v (s : S) (k : Option Unit) : S →₀ R := k.elim 0 fun _ => .single s 1
  let g (s : S) := linMk R (X := X) (s, some ())
  have h (s) (k : Option Bool) : v s (k.bind (FinPt.ind (K := .of Bool) .univ).fn) =
      v s (k.bind (FinPt.ind (K := .of Bool) {true}).fn) + v s (k.bind (FinPt.ind (K := .of Bool) {false}).fn) := by
    rcases k with _ | _ | _ <;> simp [v, FinPt.ind]
  obtain ⟨l, hl⟩ : ∃ l : (lin R).obj X →ₗ[R] S →₀ R, ∀ x, l (linMk R x) = v x.1 x.2 :=
    ⟨_, linDesc_mk R (X := X) (fun x => v x.1 x.2) fun x => h x.1 x.2⟩
  have e (s) : Finsupp.linearCombination R g (.single s 1) = g s := by simp
  refine ⟨⟨.ofLinear (re₁₂ := inferInstance) (re₂₁ := inferInstance) l (Finsupp.linearCombination R g)
    (Finsupp.lhom_ext' fun s => LinearMap.ext_ring ((congrArg l (e s)).trans (hl _))) (lin_ext fun x => ?_)⟩, e⟩
  rw [LinearMap.comp_apply, hl]
  obtain ⟨s, _ | _⟩ := x
  exacts [(map_zero _).trans (linMk_null R (X := X) (K := .one) (s, none)).symm, e s]

theorem exists_basis_slin_free : ∃ b : ∀ (B : SSet.{0}) n, Module.Basis (B.obj n) R (((free ⋙ underivedChains R).obj B).obj n),
    (∀ {B B'} (f : B ⟶ B') n s, ((free ⋙ underivedChains R).map f).app n (b B n s) = b B' n (f.app n s)) ∧
    ∀ B {n m} (θ : n ⟶ m) s, ((free ⋙ underivedChains R).obj B).map θ (b B n s) = b B m (B.map θ s) := by
  choose b hb using exists_freeBasis R
  have h {S T : Type} (f : S ⟶ T) (s) : (lin R).map ((Functor.const _).map f ▷ GammaSet₂.unit) (b S s) = b T (f s) := by
    rw [hb, hb]; exact lin_map_mk R _ _
  exact ⟨fun B n => b (B.obj n), fun f n => h (f.app n), fun B _ _ θ => h (B.map θ)⟩

variable {R}

theorem exists_toChains {χ : A →* R} (hχ : Tr.Faithful χ) {F : SSet.{0} ⥤ ModuleChainComplex R} {L : SSet.{0} ⥤ SimplicialObject (ModuleCat.{0} R)}
    (hF : IsPerm F) (τ : F ⟶ L ⋙ alternatingFaceMapComplex _) (hτ : ∀ B, QuasiIso (τ.app B))
    (b : ∀ (B : SSet.{0}) n, Module.Basis (B.obj n) R ((L.obj B).obj n))
    (h₁ : ∀ {B B'} (f : B ⟶ B') n s, (L.map f).app n (b B n s) = b B' n (f.app n s))
    (h₂ : ∀ B {n m} (θ : n ⟶ m) s, (L.obj B).map θ (b B n s) = b B m (B.map θ s)) :
    ∃ α : each _ F ⋙ cv χ ⟶ Action.FunctorCategoryEquivalence.inverse ⋙ Tr.chains χ, ∀ Y, QuasiIso (α.app Y) := by
  let l (Y : Tr.Space A) (n) := (b Y.V n).constr R (Tr.TwistedCoefficientModule.of χ)
  have hl (Y : Tr.Space A) (n s) : l Y n (b Y.V n s) = Tr.TwistedCoefficientModule.of χ s := Module.Basis.constr_basis ..
  clear_value l
  let σ : Action.forget _ A ⋙ L ⟶ Tr.linearize χ :=
    ⟨fun Y => ⟨fun n => ModuleCat.ofHom (l Y n), fun n m θ => ModuleCat.hom_ext ((b Y.V n).ext fun s =>
        show l Y m ((L.obj Y.V).map θ (b Y.V n s)) = Tr.TwistedCoefficientModule.map χ (fun x => Y.V.map θ x) (Tr.face_smul θ) (l Y n (b Y.V n s)) by
          rw [h₂, hl, hl, Tr.TwistedCoefficientModule.map_of])⟩,
      fun Y Z f => NatTrans.ext (funext fun n => ModuleCat.hom_ext ((b Y.V n).ext fun s =>
        show l Z n ((L.map f.hom).app n (b Y.V n s)) = Tr.TwistedCoefficientModule.map χ (fun x => f.hom.app n x) (Tr.hom_smul f) (l Y n (b Y.V n s)) by
          rw [h₁, hl, hl, Tr.TwistedCoefficientModule.map_of]))⟩
  let σ' : ev A _ ⋙ L ⋙ alternatingFaceMapComplex _ ⟶ Action.FunctorCategoryEquivalence.inverse ⋙ Tr.chains χ :=
    Functor.whiskerLeft Action.FunctorCategoryEquivalence.inverse (Functor.whiskerRight σ (alternatingFaceMapComplex _))
  have co (Y : Tr.Space A) (n) := isCo_tw (b Y.V n) (fun a => ((L.map (Y.ρ a)).app n).hom) (fun a => h₁ (Y.ρ a) n) (l Y n) (hl Y n)
  obtain ⟨ρ, -⟩ := Uni.factor (coinvariantsMk₂ χ (L ⋙ alternatingFaceMapComplex _)) (G' := Action.FunctorCategoryEquivalence.inverse ⋙ Tr.chains χ) (χ' := χ)
    ⟨fun Y => .of (σ'.app Y), fun f n x => congrArg (·.f n x) (σ'.naturality f).symm,
      fun Y n => co (Action.FunctorCategoryEquivalence.inverse.obj Y) (op ⦋n⦌)⟩ (.id R) (fun _ => rfl) fun _ => rfl
  have hL : IsPerm (L ⋙ alternatingFaceMapComplex _) := fun n => ⟨(evaluation _ _).obj (op ⦋n⦌), fun B => b B _, fun f => h₁ f _⟩
  have fin {P Q T : (SingleObj A ⥤ SSet.{0}) ⥤ ModuleChainComplex R} (β : P ⟶ Q) (ρ : ComplexFunctorBaseChange (.id R) Q T) (h : ∀ Y, QuasiIso (β.app Y)) :
      ∃ α : P ⟶ T, ∀ Y, QuasiIso (α.app Y) :=
    ⟨β ≫ ⟨fun Y => (ρ.app Y).hom, fun _ _ f => hom_ext _ _ fun n => ConcreteCategory.hom_ext _ _ fun x => (ρ.nat f n x).symm⟩, fun Y =>
      quasiIso_comp (β.app Y) (ρ.app Y).hom (hφ' := (SMap.semilinear_quasiIso_of_iff _).1 ((ρ.app Y).semilinear_quasiIso_of_bijective fun n => (ρ.isBC Y n).bijective))⟩
  exact fin (Functor.whiskerRight ((Functor.whiskeringRight _ _ _).map τ) (cv χ)) ρ
    fun Y => quasiIso_twisted_coinvariants hχ (hF.comp Y) (hL.comp Y) (Functor.whiskerLeft Y τ) (hτ _)

theorem exists_quasiIso_twistedChains_free {χ : A →* R} (hχ : Tr.Faithful χ) :
    ∃ α : each _ free ⋙ tch χ ⟶ Action.FunctorCategoryEquivalence.inverse ⋙ Tr.chains χ, ∀ Y, QuasiIso (α.app Y) := by
  obtain ⟨b, h₁, h₂⟩ := exists_basis_slin_free R
  have e (F : GSp ⥤ ModuleChainComplex R) (K : SSet.{0} ⥤ GSp) (G : (SingleObj A ⥤ ModuleChainComplex R) ⥤ ModuleChainComplex R) : each _ K ⋙ each _ F ⋙ G = each _ (K ⋙ F) ⋙ G := rfl
  rw [tch, e]
  exact exists_toChains hχ (L := free ⋙ underivedChains R) ((isPermutation_chains R).comp free) (Functor.whiskerLeft free (Functor.whiskerRight (resolvedToUnderivedChains R) (alternatingFaceMapComplex _)))
    (fun B => quasiIso_resolvedToUnderivedChains R (X := free.obj B) ((flat_cst B).prod flat_sphere)) b h₁ h₂

theorem exists_twistedChainsDiagram {χ : A →* R} (hχ : Tr.Faithful χ) (I : Type) [SmallCategory I] :
    ∃ α : ∀ Y, (diagramTwistedChains χ I).obj (Y ⋙ free) ⟶ (twistedChainsDiagram χ I).obj Y, (∀ Y i, QuasiIso ((α Y).app i)) ∧
      ∀ {Y Y'} (f : Y ⟶ Y'), (diagramTwistedChains χ I).map (Functor.whiskerRight f free) ≫ α Y' = α Y ≫ (twistedChainsDiagram χ I).map f := by
  obtain ⟨α, h⟩ := exists_quasiIso_twistedChains_free hχ
  unfold diagramTwistedChains twistedChainsDiagram
  generalize tch χ = F at *
  generalize Tr.chains χ = G at *
  generalize free = K at *
  exact ⟨fun Y => Functor.whiskerLeft (Functor.curry.obj Y) α, fun Y i => h ((Functor.curry.obj Y).obj i),
    fun f => NatTrans.ext (funext fun i => α.naturality ((Functor.curry.map f).app i))⟩

def homologyDiagramIso {I : Type} [SmallCategory I] {F G : I ⥤ ModuleChainComplex R} (f : F ⟶ G) (_ : ∀ i, QuasiIso (f.app i)) (n : ℕ) : homologyDiagram F n ≅ homologyDiagram G n :=
  NatIso.ofComponents (fun i => isoOfQuasiIsoAt (f.app i) n) fun u => (Functor.whiskerRight f (homologyFunctor _ _ n)).naturality u

theorem fixDiag_one {κ Γ Λ : Type} [Field κ] [Group Γ] [CommGroup Λ] (F : SingleObj Γ ⥤ Tr.Space κˣ) (ρ : Λ →* Γ) :
    Nonempty (fixDiag (autOf F 1) ((autOf F).comp ρ) ≅ ρ.toFunctor ⋙ F) := by
  rw [map_one, fixDiag, dif_pos fun _ => Commute.one_left _]
  exact ⟨NatIso.ofComponents (fun _ => ⟨Tr.fixι 1, Tr.fixLift 1 (𝟙 _) rfl, rfl, rfl⟩) fun _ => rfl⟩

theorem fixedLocusHomology_one {κ Γ Λ : Type} [Field κ] [Group Γ] [CommGroup Λ] (χ : κˣ →* R) (Y : UnitsActionSSetDiagram κ (SingleObj Γ)) (ρ : Λ →* Γ) (i : ℕ) :
    Nonempty (fixedLocusHomology χ Y 1 ρ i ≅ ρ.toFunctor ⋙ homologyDiagram ((twistedChainsDiagram χ _).obj Y) i) := by
  unfold fixedLocusHomology twistedChainsDiagram Tr.Hmg
  generalize Tr.chains χ = G
  exact ⟨Functor.isoWhiskerRight (fixDiag_one ((spaces _).obj Y) ρ).some _⟩

end ArtinAllFields.GammaSpaceModel.Twist
