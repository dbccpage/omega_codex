import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.Ladders.SequentialColimits
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.Ladders.BorelHomology
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.Comparison
import Gln.ArtinConjecture.AllFields.GammaSpaces.IntegralLifts.QuasiIsomorphism
import Gln.ArtinConjecture.AllFields.GammaSpaces.LadderLimits.Colimit
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open CategoryTheory Limits
namespace ArtinAllFields.SphereSpectrum.Pat.PatchedLadders
open Ch GammaSpaceModel GammaSpaceModel.Lim
variable {p m n : ℕ} [Fact p.Prime] {I J C S κ α : Type} [SmallCategory I] [SmallCategory J] [SmallCategory C] [Field κ]

lemma tateEquivalence_of_induces {X Y : Cx p I} {a : GammaLift X} {b : GammaLift Y} {φ} {f : X ⟶ Y} (h : a.Induces b φ f) (t : DerivedConeFiniteProjDim ((cxD p I).map f)) :
    IsTateEquivalence p φ := (finPd_iff_D _).2 ((derivedConeFiniteProjDim_congr a.iso b.iso h).1 t)

lemma isHomologyDiagram_of_integral {j : ℕ} {X N : Cx p I} {E : Cx (p ^ j) I} {a : GammaLift X} {r f} (h : GammaIntegralModel a E N r f) (q : ∀ i, IsQuasiIsomorphism (f i)) (i : ℕ) :
    IsHomologyDiagram E i (a.sp ⋙ GammaSpaceModel.H (ZMod (p ^ j)) i) := by
  obtain ⟨A, ε, g, w, q⟩ := h.exists_weakEquiv_isDiagramQuasiIso q
  exact ((isHomologyDiagram_iff_of_quasiIso q _ _).1 (isHomologyDiagram_lift (.self _ A) i)).map (Functor.whiskerRight ε _) fun c => isEqv_iff_isIso.1 (w c) i

attribute [local irreducible] GammaSpaceModel.H IsTateEquivalence

lemma linked_of_spherical {X Y : Cx p (I × SingleObj κˣ)} {a : GammaLift X} {b : GammaLift Y} {f : X ⟶ Y} (h : GSph a b 0 f.fn) (ha : GammaSpaceModel.IsMod p a.sp)
    (hb : GammaSpaceModel.IsMod p b.sp) (u : α → J ⥤ I)
    (t : ∀ x, DerivedConeFiniteProjDim ((cxD p J).map ((comapF p (u x ⋙ Prod.sectL I (SingleObj.star κˣ))).map f))) : Linked p u a.sp b.sp := by
  obtain ⟨c, φ, s, w, i, -⟩ := h.exists_roof_of_gammaSpherical
  have hc := (IsHomologyShift.of_eqv s w).isMod_iff.1 hb
  exact link_trans (link ha hc φ fun x => (tateEqv_def _ _).2 (tateEquivalence_of_induces (i.comap _) (t x)))
    (link_symm (link hb hc s fun x => (tateEqv_def _ _).2 (.of_weakEquiv fun _ => w _)))

theorem linked_of_borel {Γ : Type} [Group Γ] {g : Γ} (hg : orderOf g = p) (u : C × SingleObj Γ ⥤ J) {X : Cx p (J × SingleObj κˣ)}
    {F W : Cx p ((C × SingleObj Γ) × SingleObj κˣ)} (hX : Pat.IsMod X) (hW : Pat.IsMod W) {a : GammaLift X} {t : GammaLift F} {w : GammaLift W} {π f}
    (sπ : GSph t (a.comap (ix κˣ u)) 0 π) (q : ∀ i, IsQuasiIsomorphism (π i)) (sf : GSph t w 0 f)
    (b : ∀ i, ∃ N : ℤ, ∀ n ≥ N, BorelIso p (F.map (i := i) (j := i) ((𝟙 _, g), 𝟙 _)) (W.map (i := i) (j := i) ((𝟙 _, g), 𝟙 _)) n (f i)) :
    Linked p (fun c : C => GammaSpaceModel.cyc g ⋙ Prod.sectR c _) ((scalarDiagramRestriction κ u).obj a.sp) w.sp := by
  have cq : IsDiagramQuasiIso _ _ π := ⟨sπ.isMap, q⟩
  have hX' : Pat.IsMod (X.comap (ix κˣ u)) := ⟨fun j => by
    have := hX.add (u.obj j.1, j.2)
    simp only [Pat.act, ← u.map_id] at this
    exact this, hX.bounded.imp fun _ h n l _ => h n l _⟩
  have ht : GammaSpaceModel.IsMod p t.sp := isModule_lift_space hX' (t.push cq)
  refine link_trans (link_symm (linked_of_spherical (f := complexHomMk sπ.isMap) sπ ht (isModule_lift_space hX' _) _ fun c => ?_))
    (linked_of_spherical (f := complexHomMk sf.isMap) sf ht (isModule_lift_space hW w) _ fun c => ?_)
  · exact @derivedConeFiniteProjDim_of_isIso _ _ _ _ _ _ _ ((isIso_complexToDerived_map_iff _).2 fun _ => q _)
  · obtain ⟨N, hN⟩ := b ((c, .star _), .star _)
    obtain ⟨x, hx⟩ := hX'.bounded
    obtain ⟨y, hy⟩ := hW.bounded
    exact derivedConeFiniteProjDim_of_borel ⟨g, Subgroup.mem_zpowers g⟩ (by simpa using hg) (fun ⟨_, z, e⟩ => ⟨z, Subtype.ext e⟩) _ (x + y + N.toNat)
      fun n l => ⟨exactAt_of_isDiagramQuasiIso cq (hx n (by omega) _), hy n (by omega) _, hN n (by omega)⟩

variable (C S p κ n) in
structure LadderDiagram where
  X (k : ℕ) : KSp κ (LayerCategory C S p k)
  isMod : ∀ k ≤ n, GammaSpaceModel.IsMod p (X k)
  linked : ∀ k < n, Linked p (fun c : C => GammaSpaceModel.cyc (Mid.c S (step p k)) ⋙ Prod.sectR c _)
    ((scalarDiagramRestriction κ (LinkCategory.down C S p k)).obj (X k)) ((scalarDiagramRestriction κ (LinkCategory.up C S p k)).obj (X (k + 1)))

lemma hasHomology (L : Ladders S p κ n) {k} {E : Cx m _} (h : ∀ i : ℕ, IsHomologyDiagram E i ((ix κˣ (LayerCategory.lat ℕ S p k) ⋙ L.X k) ⋙ GammaSpaceModel.H (ZMod m) i)) :
    HasHomology L k E := fun i =>
  let ⟨e, e1, e2, e3⟩ := h i
  ⟨fun c => e ((c, .star _), .star _), fun _ => e1 _, fun _ => e2 _, fun c c' h t a x _ hx =>
    (e3 ((c, .star _), .star _) ((c', .star _), .star _) ((homOfLE h, t), a) x).trans (congrArg (e _) (Subtype.ext hx))⟩

lemma isHomologyDiagram_colimit (v : J ⥤ I) (A : I × ℕ ⥤ GSp) {E : Cx m (J × ℕ)} {E'} (c : IsColim E E') {i : ℕ}
    (h : IsHomologyDiagram E i (v.prod (𝟭 ℕ) ⋙ A ⋙ GammaSpaceModel.H (ZMod m) i)) : IsHomologyDiagram E' i ((v ⋙ Functor.curry.obj A ⋙ Limits.colim) ⋙ GammaSpaceModel.H (ZMod m) i) := by
  refine h.colim c (fun x l => (GammaSpaceModel.H (ZMod m) i).map (colimit.ι ((Functor.curry.obj A).obj (v.obj x)) l)) (fun x y l l' φ h => ?_) fun x => ?_
  · have := congrArg (GammaSpaceModel.H (ZMod m) i).map (map_colim A (v.map φ) (homOfLE h))
    rwa [Functor.map_comp, Functor.map_comp] at this
  · refine (H_colim (ZMod m) i ((Functor.curry.obj A).obj (v.obj x))).imp_right fun h l y z => (h l y z).imp fun l' ⟨h, z⟩ => ⟨h, ?_⟩
    show (GammaSpaceModel.H (ZMod m) i).map (A.map (X := (v.obj x, l)) (Y := (v.obj x, l')) (v.map (𝟙 x), homOfLE h)) y = 0
    rw [v.map_id]; exact z

lemma linked_colim {Γ : Type} [Group Γ] (hC : Nat.card Γ = p) (u : SingleObj Γ ⥤ I) {X Y : KSp κ ((ℕ × ℕ) × I)}
    (h : Linked p (fun c : ℕ × ℕ => u ⋙ Prod.sectR c I) X Y) : Linked p (fun c : ℕ => u ⋙ Prod.sectR c I)
      (sequentialColimit.obj ((scalarDiagramRestriction κ (prod.inverseAssociator ℕ ℕ I)).obj X)) (sequentialColimit.obj ((scalarDiagramRestriction κ (prod.inverseAssociator ℕ ℕ I)).obj Y)) := by
  refine link_map (scalarDiagramRestriction κ (prod.inverseAssociator ℕ ℕ I) ⋙ sequentialColimit) (fun _ h => isMod_sequentialColimit (isMod_restriction _ h)) ?_ h
  rintro X Y f ⟨-, d, hd⟩ ⟨-, d', hd'⟩ t c
  exact (tateEqv_def _ _).2 <| IsTateEquivalence.colim hC (Functor.whiskerLeft ((u ⋙ Prod.sectR c I) ⋙ Prod.sectL _ (SingleObj.star κˣ))
    (GammaSpaceModel.Lim.tower.map ((scalarDiagramRestriction κ (prod.inverseAssociator ℕ ℕ I)).map f))) (d + d')
    (fun i _ _ => hd i (by omega) _) (fun i _ _ => hd' i (by omega) _) fun l => (tateEqv_def _ _).1 (t (l, c))

def LadderDiagram.colim (L : LadderDiagram p n (ℕ × ℕ) S κ) : Ladders S p κ n where
  X k := sequentialColimit.obj ((scalarDiagramRestriction κ (prod.inverseAssociator ℕ ℕ _)).obj (L.X k))
  isMod k h := isMod_sequentialColimit (isMod_restriction _ (L.isMod k h))
  linked k h := link_trans (link_symm (link_of_iso (isMod_sequentialColimit (isMod_restriction _ (isMod_restriction _ (L.isMod k h.le)))) (sequentialColimitRestrict _ _))) <|
    link_trans (by exact linked_colim (card_gal S p k) _ (L.linked k h))
      (link_of_iso (isMod_sequentialColimit (isMod_restriction _ (isMod_restriction _ (L.isMod _ h)))) (sequentialColimitRestrict _ _))

theorem LadderDiagram.hasHomology (L : LadderDiagram p n (ℕ × ℕ) S κ) {k} {E : Cx m _} {E'}
    (h : ∀ i : ℕ, IsHomologyDiagram E i ((ix κˣ (LayerCategory.lat (ℕ × ℕ) S p k) ⋙ L.X k) ⋙ GammaSpaceModel.H (ZMod m) i)) (c : IsColim (E.comap byLevel) E') :
    HasHomology L.colim k E' := PatchedLadders.hasHomology _ fun i =>
  isHomologyDiagram_colimit (ix κˣ (LayerCategory.lat ℕ S p k)) (GammaSpaceModel.Lim.shuffle κ _ ⋙ (scalarDiagramRestriction κ (prod.inverseAssociator ℕ ℕ _)).obj (L.X k)) c ((h i).comap byLevel)

end ArtinAllFields.SphereSpectrum.Pat.PatchedLadders
