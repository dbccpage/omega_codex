import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.StageFunctionals
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (C : Ctx F W) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)

theorem stMu_change [NeZero n] {𝔯' 𝔯 : Rings p W} (φ : 𝔯'.Hom 𝔯) {y : Datum n (StageRingProduct 𝔯'.R) C.S} (G : Set StageIndex₂) {h : ℕ} {j : ℤ}
    (s : (stageComplex C 𝔯' 𝔫 y.δ).X j →ₗ[StageRingProduct 𝔯'.R] (Fin h → StageRingProduct 𝔯'.R)) (t : (Fin h → StageRingProduct 𝔯'.R) →ₗ[StageRingProduct 𝔯'.R] (stageComplex C 𝔯' 𝔫 y.δ).X j)
    (s' : (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).X j →ₗ[StageRingProduct 𝔯.R] (Fin h → StageRingProduct 𝔯.R))
    (t' : (Fin h → StageRingProduct 𝔯.R) →ₗ[StageRingProduct 𝔯.R] (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).X j)
    (T : F.Lev) (u w : Fin h) (i : StageIndex₂) (hi : i ∈ G)
    (β : (stageComplex₂ C 𝔫 𝔯' y.δ i).X j →ₛₗ[(φ.φ i).toRingHom] (stageComplex₂ C 𝔫 𝔯 (y.map φ.sq).δ i).X j)
    (hK : ∀ la : ∀ i : StageIndex₂, (Af C.D.K)ˣ → 𝔯'.R i.1, IsClassFn (C.D.lev T i.2) (la i) → ∀ v,
      β (((stKatz C 𝔫 𝔯' y.δ T la i).f j).hom v) = ((stKatz C 𝔫 𝔯 (y.map φ.sq).δ T (fun i' => φ.φ i' ∘ la i') i).f j).hom (β v))
    (hs : ∀ (v : (stageComplex C 𝔯' 𝔫 y.δ).X j) (v' : (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).X j), v' i = β (v i) → ∀ u, s' v' u i = φ.φ i (s v u i))
    (ht : ∀ (x : Fin h → StageRingProduct 𝔯'.R) (x' : Fin h → StageRingProduct 𝔯.R), (∀ u, x' u i = φ.φ i (x u i)) → t' x' i = β (t x i)) :
    ∀ a : (Af C.D.K)ˣ → 𝔯'.R i.1, IsClassFn (C.D.lev T i.2) a →
      stMu C 𝔫 𝔯 (y.map φ.sq).δ G s' t' T u w i (φ.φ i ∘ a) = φ.φ i (stMu C 𝔫 𝔯' y.δ G s t T u w i a) := by
  classical
  intro a ha
  have hx : ∀ u' : Fin h, (Pi.single w (1 : StageRingProduct 𝔯.R) : Fin h → StageRingProduct 𝔯.R) u' i =
      φ.φ i ((Pi.single w (1 : StageRingProduct 𝔯'.R) : Fin h → StageRingProduct 𝔯'.R) u' i) := by
    intro u'
    by_cases hu : u' = w
    · subst hu; simp
    · simp [hu]
  have ht1 := ht _ _ hx
  have hon' : onSt C 𝔯' i a i = a := by simp [onSt]
  have hon : onSt C 𝔯 i (φ.φ i ∘ a) i = (fun i' => φ.φ i' ∘ onSt C 𝔯' i a i') i := by
    simp [onSt]
  have hcl : IsClassFn (C.D.lev T i.2) (onSt C 𝔯' i a i) := by rw [hon']; exact ha
  have hKi : stKatz C 𝔫 𝔯 (y.map φ.sq).δ T (onSt C 𝔯 i (φ.φ i ∘ a)) i =
      stKatz C 𝔫 𝔯 (y.map φ.sq).δ T (fun i' => φ.φ i' ∘ onSt C 𝔯' i a i') i := by
    unfold stKatz Num.katz; rw [hon]
  unfold stMu
  simp only [if_pos hi]
  refine hs _ _ ?_ u
  change ((stKatz C 𝔫 𝔯 (y.map φ.sq).δ T (onSt C 𝔯 i (φ.φ i ∘ a)) i).f j).hom (t' (Pi.single w 1) i) =
    β (((stKatz C 𝔫 𝔯' y.δ T (onSt C 𝔯' i a) i).f j).hom (t (Pi.single w 1) i))
  rw [hKi, ht1]
  exact (hK _ hcl _).symm

end ArtinAllFieldsProofs.StageRingChange
