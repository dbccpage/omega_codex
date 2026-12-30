import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Flat
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cross

def barAug : bar ⟶ disc where
  app X := { app := barEval X, naturality _ _ θ := barMap_eval X θ }
  naturality _ _ f := NatTrans.ext (funext (bar_map_eval f))

variable (L : Gam)

def extra (n : ℕ) : barObj (GammaSet₂.corep (Gam.ι.obj L)) (op ⦋n⦌) ⟶ barObj (GammaSet₂.corep (Gam.ι.obj L)) (op ⦋n + 1⦌) where
  app _ := ↾fun x => ⟨ComposableArrows.precomp (n := n) x.1 (X := L) (InducedCategory.homMk x.2.1), 𝟙 (Gam.ι.obj L), x.2.2⟩
  naturality _ _ _ := rfl

def succFn {m n : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) : Fin (m + 2) → Fin (n + 2)
    := fun j => Nat.casesOn (motive := fun a => a < m + 2 → Fin (n + 2)) j.1 (fun _ => ⟨0, by omega⟩)
      (fun j h => ⟨(θ ⟨j, by omega⟩).1 + 1, by omega⟩) j.2

lemma extra_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (θ' : ⦋m + 1⦌ ⟶ ⦋n + 1⦌) (h0 : θ'.toOrderHom 0 = 0)
    (h : ∀ j : Fin (m + 1), θ'.toOrderHom j.succ = (θ.toOrderHom j).succ) :
    extra L n ≫ barMap _ θ'.op = barMap _ θ.op ≫ extra L m := by
  have e : ⇑θ'.toOrderHom = succFn θ.toOrderHom := funext fun j : Fin (m + 2) => by
    cases j using Fin.cases with
    | zero => exact h0
    | succ j => exact h j
  have hm : Monotone (succFn θ.toOrderHom) := e ▸ θ'.toOrderHom.monotone
  obtain rfl : θ' = SimplexCategory.Hom.mk ⟨succFn θ.toOrderHom, hm⟩ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ e)
  refine GammaSet₂.hom_ext fun K x => Sigma.ext ?_ ?_
  · refine ComposableArrows.ext_succ (n := m) rfl rfl (Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm)
    exact (ComposableArrows.precomp (n := n) x.1 (X := L) (InducedCategory.homMk x.2.1)).map'_comp 0 1 ((θ.toOrderHom 0).1 + 1)
      (by omega) (by omega) (θ.toOrderHom 0).2
  · rfl

def extraDegeneracy : SimplicialObject.Augmented.ExtraDegeneracy
    (C := GammaSet₂) ⟨bar.obj (GammaSet₂.corep (Gam.ι.obj L)), GammaSet₂.corep (Gam.ι.obj L), barAug.app _⟩ where
  s' := { app _ := ↾fun f => ⟨ComposableArrows.mk₀ L, 𝟙 (Gam.ι.obj L), f⟩, naturality _ _ _ := rfl }
  s := extra L
  s'_comp_ε := GammaSet₂.hom_ext fun _ _ => rfl
  s₀_comp_δ₁ := GammaSet₂.hom_ext fun K x => by
    obtain ⟨σ, x, f⟩ := x
    obtain ⟨M, rfl⟩ := ComposableArrows.mk₀_surjective σ
    refine Sigma.ext (ComposableArrows.ext₀ rfl) ?_
    refine @heq_of_eq ((Gam.ι.obj L ⟶ Gam.ι.obj L) × (Gam.ι.obj L ⟶ K)) _ _ (Prod.ext (by rfl) ?_)
    exact congrArg (fun u : Gam.ι.obj L ⟶ Gam.ι.obj M => u ≫ f) (Category.comp_id x).symm
  s_comp_δ₀ n := GammaSet₂.hom_ext fun K x =>
    Bar.ext (X := GammaSet₂.corep (Gam.ι.obj L)) (σ := x.1) rfl (congrArg (· ≫ x.2.2) ((x.1 ⋙ Gam.ι).map_id _))
  s_comp_δ n i := extra_map L (SimplexCategory.δ i) (SimplexCategory.δ i.succ) (Fin.succ_succAbove_zero i)
    fun j => Fin.succ_succAbove_succ i j
  s_comp_σ n i := extra_map L (SimplexCategory.σ i) (SimplexCategory.σ i.succ) (Fin.predAbove_right_zero (i := i.succ))
    fun j => Fin.succ_predAbove_succ i j

theorem quasiIso_corep (R : Type) [CommRing R] :
    QuasiIso ((underivedChains R ⋙ alternatingFaceMapComplex _).map (barAug.app (GammaSet₂.corep (Gam.ι.obj L)))) := by
  let X := GammaSet₂.corep (Gam.ι.obj L)
  let A : SimplicialObject.Augmented GammaSet₂ := ⟨bar.obj X, X, barAug.app _⟩
  let B : SimplicialObject.Augmented GammaSet₂ := ⟨disc.obj X, X, 𝟙 _⟩
  let u : A ⟶ B := ⟨barAug.app X, 𝟙 X, rfl⟩
  let eB : B.ExtraDegeneracy := ⟨𝟙 X, fun _ => 𝟙 X, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  let W := (SimplicialObject.Augmented.whiskering _ _).obj (lin R)
  have h1 : QuasiIso (AlternatingFaceMapComplex.ε.app (W.obj A)) := ((extraDegeneracy L).map (lin R)).homotopyEquiv.quasiIso_hom
  have h2 : QuasiIso (AlternatingFaceMapComplex.ε.app (W.obj B)) := (eB.map (lin R)).homotopyEquiv.quasiIso_hom
  have h3 : IsIso ((SimplicialObject.Augmented.point ⋙ ChainComplex.single₀ _).map (W.map u)) :=
    (inferInstance : IsIso ((ChainComplex.single₀ _).map ((lin R).map (𝟙 X))))
  refine (quasiIso_iff_comp_right ((SimplicialObject.Augmented.drop ⋙ alternatingFaceMapComplex _).map (W.map u))
    (AlternatingFaceMapComplex.ε.app (W.obj B))).1 ?_
  rw [AlternatingFaceMapComplex.ε.naturality]
  infer_instance

end ArtinAllFields.GammaSpaceModel.Cross
