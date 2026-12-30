import Gln.ArtinConjecture.AllFields.GammaSpaces.Straightening.ComplexSuspension
import Gln.ArtinConjecture.AllFields.GammaSpaces.Straightening.TwistedChains
import Gln.ArtinConjecture.AllFields.GammaSpaces.LadderLimits.Basic
import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.ShiftsAndRoofs
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.Existence
import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopyCategory.EilenbergMacLane
open CategoryTheory Limits Pretriangulated
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.SphereStraightening
open Lim

variable {p : ℕ} [Fact p.Prime] {I : Type} [SmallCategory I]

lemma susp_induction (M : ℕ → (I ⥤ GSp) → Prop) (X : I ⥤ GSp) (zero : M 0 X) (eqv : ∀ N {Y Z} (f : Y ⟶ Z), stableHomologyEquivalences p I f → (M N Y ↔ M N Z))
    (succ : ∀ N {Y C E} {c : Y ⟶ C} [Mono c] {u v : C ⟶ E}, IsPushout c c u v → (∀ (R : Type) [CommRing R] i, Acyclic R (C.obj i)) →
      M N Y → M (N + 1) E) (N : ℕ) : M N (X ⋙ susp N) := by
  obtain ⟨S⟩ := nonempty_stab p I
  obtain ⟨_⟩ := nonempty_preadditive (p := p) (I := I)
  have k (N : ℕ) : ∃ Y, M N Y ∧ Nonempty ((toHo p I ⋙ S.ι).obj Y ≅ ((toHo p I ⋙ S.ι).obj X)⟦(N : ℤ)⟧) := by
    induction N with
    | zero => exact ⟨X, zero, ⟨(shiftZero ℤ _).symm⟩⟩
    | succ N ih =>
      obtain ⟨Y, m, ⟨e⟩⟩ := ih
      obtain ⟨C, c, _, z⟩ := exists_cone Y
      obtain ⟨E, u, v, s⟩ : ∃ (E : _) (u v : C ⟶ E), IsPushout c c u v := ⟨_, _, _, .of_hasPushout c c⟩
      obtain ⟨δ, t⟩ := S.triangle s (z _)
      have : IsIso δ := (Triangle.isZero₂_iff_isIso₃ _ t).1 (S.ι.map_isZero ((isZero_toHo_iff C).2 (z _)))
      exact ⟨E, succ N s z m, ⟨asIso δ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e ≪≫ (shiftAdd _ (N : ℤ) 1).symm⟩⟩
  obtain ⟨Y, m, ⟨e⟩⟩ := k N
  have i : (toHo p I).obj Y ≅ (toHo p I).obj (X ⋙ susp N) := S.ι.preimageIso (e ≪≫ ((S.suspIso N).app X).symm)
  obtain ⟨Z, f, s, -, hs, e⟩ := exists_roof i.hom
  have : IsIso ((toHo p I).map s) := (stableHomologyEquivalences p I).Q_inverts s hs
  have : IsIso ((toHo p I).map f) := by rw [← e]; infer_instance
  have := (NatIso.isIso_map_iff (homotopyChainsFac p I) f).1 ((homotopyChains p I).map_isIso ((toHo p I).map f))
  exact (eqv N s hs).2 ((eqv N f ((isIso_complexToDerived_iff _ _ _).1 this)).1 m)

variable (p I) in
lemma nonempty_suspIso (N : ℕ) : Nonempty (each I (susp N) ⋙ each I (ch (ZMod p)) ⋙ complexToDerived _ I ≅
    (each I (ch (ZMod p)) ⋙ complexToDerived _ I) ⋙ shiftFunctor _ (N : ℤ)) := by
  obtain ⟨S⟩ := nonempty_stab p I
  have a := S.suspIso N
  have k (F : GSp ⥤ _) : each I F ⋙ toD (ZMod p) I ≅ each I (F ⋙ AlgebraicTopology.alternatingFaceMapComplex _) ⋙ complexToDerived _ I := .refl _
  have b : _ ≅ each I (ch (ZMod p)) ⋙ complexToDerived _ I := (toHo p I).isoWhiskerLeft S.chIso ≪≫ homotopyChainsFac p I ≪≫ k _
  generalize toHo p I = L at a b
  generalize each I (susp N) = F at a ⊢
  generalize each I (ch (ZMod p)) ⋙ complexToDerived _ I = K at b ⊢
  exact ⟨F.isoWhiskerLeft b.symm ≪≫ Functor.isoWhiskerRight a S.ch ≪≫ (L ⋙ S.ι).isoWhiskerLeft (S.ch.commShiftIso _) ≪≫
    Functor.isoWhiskerRight b _⟩

lemma of_shiftIso {𝒞 : Type*} [Category* 𝒞] {R : Type} [CommRing R] {F : 𝒞 ⥤ 𝒞} {K : 𝒞 ⥤ I ⥤ ChainComplex (ModuleCat.{0} R) ℕ} {n : ℤ}
    (e : F ⋙ K ⋙ complexToDerived R I ≅ (K ⋙ complexToDerived R I) ⋙ shiftFunctor _ n) {X Y : 𝒞} (f : X ⟶ Y) :
    (ConeFiniteProjDim (K.map f) → ConeFiniteProjDim (K.map (F.map f))) ∧ ((∀ i, QuasiIso ((K.map f).app i)) → ∀ i, QuasiIso ((K.map (F.map f)).app i)) := by
  simp only [← isIso_complexToDerived_iff, finPd_iff_D]
  generalize complexToDerived R I = L at e ⊢
  exact ⟨fun h => (derivedConeFiniteProjDim_congr (e.app X) (e.app Y) (e.hom.naturality f)).2 ((derivedConeFiniteProjDim_shift _ n).2 h),
    fun _ => (NatIso.isIso_map_iff e f).2 ((shiftFunctor _ n).map_isIso (L.map (K.map f)))⟩

attribute [local irreducible] ch diagramTwistedChains susp

variable (p) in
theorem sh_susp (X : I ⥤ GSp) (N : ℕ) : IsHomologyShift p N X (X ⋙ susp N) := by
  refine susp_induction (p := p) (IsHomologyShift p · X) X (.of_iso (.refl _))
    (fun N _ _ f h => ⟨fun a => a.trans (.of_eqv f h), fun a => a.trans (IsHomologyShift.of_eqv f h).symm⟩) (fun N _ _ _ _ _ _ _ s z a => a.trans ?_) N
  have k (R : Type) [CommRing R] := (up_of_pushout (s.map (each I (ch R))) inferInstance (z R) (z R)).shifted
  exact ⟨fun i hi x => ((k _).1 i hi).obj x, fun R _ _ i _ e => e ▸ ((k R).2 i).map Iso.symm⟩

theorem isShift_susp {κ : Type} [Field κ] [CharP κ p] [PerfectRing κ p] (N : ℕ) : IsShift p κ N ((Functor.const I).obj (susp N)) where
  eqv k _ _ f h := (of_shiftIso (nonempty_suspIso p I N).some ((Functor.const I).map f)).2 (fun _ => h) k
  linked q c X Y _ h := by
    rw [kap_const, kap_const]
    exact link_map (each _ (susp N)) (fun X => (sh_susp p X N).isMod_iff.1)
      (fun _ _ f _ _ t a => ((of_shiftIso (nonempty_suspIso p _ N).some _).1 (t a) :)) h
  hmg {J _} _ _ q X χ hχ := by
    rw [kap_const]
    refine susp_induction (p := p) (fun N Y => Shifted N (homologyDiagram ((diagramTwistedChains χ J).obj X)) (homologyDiagram ((diagramTwistedChains χ J).obj Y))) X ⟨nofun, fun _ => ⟨.refl _⟩⟩
      (fun N Y Z f h => ?_) (fun N _ _ _ _ _ _ _ s z a => a.trans
        (up_of_pushout (s.map (diagramTwistedChains χ J)) inferInstance (isZero_homology_twistedChainDiagram hχ (z _)) (isZero_homology_twistedChainDiagram hχ (z _))).shifted) N
    have e (i) : homologyDiagram ((diagramTwistedChains χ J).obj Y) i ≅ homologyDiagram ((diagramTwistedChains χ J).obj Z) i :=
      @asIso _ _ _ _ (Functor.whiskerRight ((diagramTwistedChains χ J).map f) _) ((NatTrans.isIso_iff_isIso_app _).2 fun c => isIso_homologyMap_twistedChainDiagram hχ h c i)
    exact ⟨fun a => a.of_iso fun i => ⟨(e i).symm⟩, fun a => a.of_iso fun i => ⟨e i⟩⟩

end ArtinAllFields.GammaSpaceModel.SphereStraightening
