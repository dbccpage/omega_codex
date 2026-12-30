import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.Ladders.Links
import Gln.ArtinConjecture.AllFields.GammaSpaces.IntegralLifts.ChainData
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat.PatchedLadders
open Ch GammaSpaceModel
attribute [local irreducible] GammaSpaceModel.H
variable {p : ℕ} [Fact p.Prime]

section
open GammaSpaceModel.Lim
attribute [local irreducible] IsTateEquivalence
variable {B C I J K G S κ : Type} [SmallCategory B] [Preorder C] [SmallCategory I] [SmallCategory J] [SmallCategory K] [SmallCategory G] [Field κ] {n : ℕ}

omit [Fact p.Prime] in
lemma linked_comap (f : B ⥤ C) (u : G ⥤ I) (v : I ⥤ J) (w : I ⥤ K) (X Y)
    (h : Linked p (fun c : C => u ⋙ Prod.sectR c I) ((scalarDiagramRestriction κ ((𝟭 C).prod v)).obj X) ((scalarDiagramRestriction κ ((𝟭 C).prod w)).obj Y)) :
    Linked p (fun c : B => u ⋙ Prod.sectR c I) ((scalarDiagramRestriction κ ((𝟭 B).prod v)).obj ((scalarDiagramRestriction κ (f.prod (𝟭 J))).obj X))
      ((scalarDiagramRestriction κ ((𝟭 B).prod w)).obj ((scalarDiagramRestriction κ (f.prod (𝟭 K))).obj Y)) := by
  have := link_map (v := fun c : B => u ⋙ Prod.sectR c I) (scalarDiagramRestriction κ (f.prod (𝟭 I))) (fun _ => isMod_restriction _) (fun _ _ _ _ _ t c => by
    have := t (f.obj c)
    rw [tateEqv_def] at this ⊢
    exact this) h
  exact this

def LadderDiagram.comap (X : LadderDiagram p n C S κ) (f : B ⥤ C) : LadderDiagram p n B S κ where
  X k := (scalarDiagramRestriction κ (f.prod (𝟭 _))).obj (X.X k)
  isMod k h := isMod_restriction _ (X.isMod k h)
  linked k h := linked_comap f _ _ _ _ _ (X.linked k h)
end

theorem ladderLaw (t w) (_ : @Stable p (dataOf t w)) (D : @ChainData p (dataOf t w))
    (hD : ∀ {J : Type} [SmallCategory J] {X : Cx p J} {j : ℕ} (a : GammaLift X) (E : Cx (p ^ j) J) N r f, D.1 a.cls E N r f → GammaIntegralModel a E N r f) :
    letI := dataOf t w; LadderLaw p := by
  letI := dataOf t w
  have key {C S κ : Type} [SmallCategory C] [Field κ] {n} (L : LiftLadder C S p κ n) : ∃ X : LadderDiagram p n C S κ, ∀ k h (j : ℕ) (E : Cx (p ^ j) _),
      L.HasChains k h E → ∀ i : ℕ, IsHomologyDiagram E i ((ix κˣ (LayerCategory.lat C S p k) ⋙ X.X k) ⋙ GammaSpaceModel.H (ZMod (p ^ j)) i) := by
    have (k : ℕ) (h) : ∃ a : GammaLift (L.T k h), a.cls = L.lift k h := Quot.exists_rep _
    choose a ha using this
    have (k : ℕ) : ∃ X : KSp κ (LayerCategory C S p k), ∀ h, X = (a k h).sp :=
      if h : k ≤ n then ⟨(a k h).sp, fun _ => rfl⟩ else ⟨ix κˣ (sc C 1) ⋙ (a n le_rfl).sp, fun l => (h l).elim⟩
    choose X hX using this
    refine ⟨⟨X, fun k h => hX k h ▸ isModule_lift_space (L.isMod k h) _, fun k h => ?_⟩, fun k h j E ⟨N, r, f, _, int, q⟩ i => ?_⟩
    · have := L.tied k h
      rw [← ha, ← ha] at this
      obtain ⟨W, ⟨w⟩, hW, ⟨F, ⟨t⟩, π, f, s, q, e, b⟩, F', ⟨t'⟩, π', f', s', q', e', b'⟩ := this
      rw [hX k h.le, hX _ h]
      exact GammaSpaceModel.Lim.link_trans (linked_of_borel (t := t) (w := w) (Mid.orderOf_c p k) (LinkCategory.down C S p k) (L.isMod k h.le) hW s q e b)
        (GammaSpaceModel.Lim.link_symm (linked_of_borel (t := t') (w := w) (Mid.orderOf_c p k) (LinkCategory.up C S p k) (L.isMod _ h) hW s' q' e' b'))
    · let b := (a k h).comap (ix κˣ (LayerCategory.lat C S p k))
      rw [← ha, StableData.Lift.comap_eq (p := p) (Y := L.T k h) (u := ix κˣ (LayerCategory.lat C S p k)) (w := b.cls) (b := (a k h).cls) (sph_id (p := p) b.cls)] at int
      dsimp only
      rw [hX k h]
      exact isHomologyDiagram_of_integral (hD b _ _ _ _ int) q i
  refine ⟨fun L => ?_, fun L => ?_, fun u _ _ L => ?_⟩ <;> obtain ⟨X, hX⟩ := key L
  · exact ⟨⟨X.X, X.isMod, X.linked⟩, fun k h j E c => hasHomology _ (hX k h j E c)⟩
  · exact ⟨X.colim, fun k h j E _ c => X.hasHomology (hX k h j E c)⟩
  · exact ⟨(X.comap u).colim, fun k h j E _ c => (X.comap u).hasHomology fun i => (hX k h j E c i).comap (ix _ (u.prod (𝟭 _)))⟩

instance [h : Stable p] : LadderLaw p := ladderLaw _ _ h _ fun _ _ _ _ _ h => h

end ArtinAllFields.SphereSpectrum.Pat.PatchedLadders
