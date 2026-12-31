import Gln.ArtinConjecture.AllFields.GammaSpaces.TateEquivalence.TwistedChains
import Gln.ArtinConjecture.AllFields.GammaSpaces.FiniteProjectiveDimension.Cones
import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopyCategory.EilenbergMacLane
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

section
variable {C C' : Type*} [Category* C] [Category* C'] {E E' E'' : ℕ → C} {N M : ℕ}

theorem Shifted.trans (h : Shifted N E E') (h' : Shifted M E' E'') : Shifted (N + M) E E'' := by
  refine ⟨fun i hi => ?_, fun i => ?_⟩
  · rcases lt_or_ge i M with h1 | h1
    · exact h'.1 i h1
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
      exact (h.1 j (by omega)).of_iso (h'.2 j).some
  · rw [← add_assoc]
    exact ⟨(h'.2 _).some ≪≫ (h.2 i).some⟩

theorem Shifted.of_iso (h : Shifted N E E') (e : ∀ i, Nonempty (E'' i ≅ E' i)) : Shifted N E E'' :=
  ⟨fun i hi => (h.1 i hi).of_iso (e i).some, fun i => ⟨(e _).some ≪≫ (h.2 i).some⟩⟩

theorem Shifted.res {I J R : Type} [SmallCategory I] [SmallCategory J] [CommRing R] {E E' : ℕ → I ⥤ ModuleCat.{0} R}
    (h : Shifted N E E') (u : J ⥤ I) : Shifted N (fun i => u ⋙ E i) fun i => u ⋙ E' i :=
  ⟨fun i hi => Functor.isZero _ fun _ => (h.1 i hi).obj _, fun i => ⟨Functor.isoWhiskerLeft u (h.2 i).some⟩⟩

variable {I : Type} [SmallCategory I]

theorem apply_andThen (Φ Ψ : I ⥤ C ⥤ C) (X : I ⥤ C) : (apply (andThen Φ Ψ)).obj X = (apply Ψ).obj ((apply Φ).obj X) :=
  Functor.hext (fun _ => rfl) fun i j f => heq_of_eq (by simp [apply, andThen]; simp [← Functor.map_comp])

theorem apply_const (F : C ⥤ C) (X : I ⥤ C) : (apply ((Functor.const I).obj F)).obj X = X ⋙ F :=
  Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Category.comp_id _)
end

section
variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {N M : ℕ} {Φ Ψ : K ⥤ GSp ⥤ GSp}

theorem kap_andThen (q : I ⥤ K) (X : KSp κ I) :
    (kap κ (q ⋙ andThen Φ Ψ)).obj X = (kap κ (q ⋙ Ψ)).obj ((kap κ (q ⋙ Φ)).obj X) :=
  apply_andThen (CategoryTheory.Prod.fst _ _ ⋙ q ⋙ Φ) (CategoryTheory.Prod.fst _ _ ⋙ q ⋙ Ψ) X

theorem IsShift.comap (h : IsShift p κ N Φ) (u : I ⥤ K) : IsShift p κ N (u ⋙ Φ) where
  eqv k := h.eqv (u.obj k)
  linked q := h.linked (q ⋙ u)
  hmg q := h.hmg (q ⋙ u)

theorem IsShift.andThen (h : IsShift p κ N Φ) (h' : IsShift p κ M Ψ) : IsShift p κ (N + M) (andThen Φ Ψ) where
  eqv k _ _ f hf := h'.eqv k _ (h.eqv k f hf)
  linked q c X Y hc l := by
    rw [kap_andThen, kap_andThen]
    exact h'.linked q c _ _ hc (h.linked q c _ _ hc l)
  hmg q X χ hχ := by
    rw [kap_andThen]
    exact (h.hmg q X χ hχ).trans (h'.hmg q _ χ hχ)

def twistedChainsRestrictIso {R : Type} [CommRing R] (χ : κˣ →* R) (u : J ⥤ I) :
    scalarDiagramRestriction κ u ⋙ diagramTwistedChains χ J ≅ diagramTwistedChains χ I ⋙ (Functor.whiskeringLeft _ _ _).obj u :=
  have e {C D A : Type _} [Category C] [Category D] [Category A] (F : (A ⥤ C) ⥤ D) :
      (Functor.whiskeringLeft _ _ _).obj (u.prod (𝟭 A)) ⋙ Functor.curry ⋙ each J F ≅
        (Functor.curry ⋙ each I F) ⋙ (Functor.whiskeringLeft _ _ _).obj u :=
    Functor.isoWhiskerRight (G := (Functor.whiskeringLeft _ _ _).obj (u.prod (𝟭 A)) ⋙ Functor.curry)
      (H := Functor.curry ⋙ (Functor.whiskeringLeft _ _ _).obj u)
      (NatIso.ofComponents fun X => NatIso.ofComponents fun j => NatIso.ofComponents fun a => Iso.refl (X.obj (u.obj j, a))) (each J F)
  e (tch χ)

theorem Models.res {Y : UnitsActionSSetDiagram κ I} {X : KSp κ I} (h : Models p Y X) (u : J ⥤ I) :
    Models p ((scalarDiagramRestriction κ u).obj Y) ((scalarDiagramRestriction κ u).obj X) := by
  obtain ⟨Z, f, s, hs, hf⟩ := h
  have aux (F : KSp κ I ⥤ I ⥤ ChainComplex (ModuleCat.{0} κ) ℕ) (G : KSp κ J ⥤ J ⥤ ChainComplex (ModuleCat.{0} κ) ℕ)
      (e : scalarDiagramRestriction κ u ⋙ G ≅ F ⋙ (Functor.whiskeringLeft _ _ _).obj u) {A B : KSp κ I} (f : A ⟶ B) (j)
      (h : QuasiIso ((F.map f).app (u.obj j))) : QuasiIso ((G.map ((scalarDiagramRestriction κ u).map f)).app j) :=
    (quasiIso_iff_of_arrow_mk_iso _ ((F.map f).app (u.obj j))
      (Arrow.isoMk ((e.app A).app j) ((e.app B).app j) (congr_app (e.hom.naturality f) j).symm)).2 h
  have key {A B : KSp κ I} (f : A ⟶ B) (j) (h : QuasiIso (((diagramTwistedChains (Units.coeHom κ) I).map f).app (u.obj j))) :
      QuasiIso (((diagramTwistedChains (Units.coeHom κ) J).map ((scalarDiagramRestriction κ u).map f)).app j) := by
    exact aux _ _ (twistedChainsRestrictIso (Units.coeHom κ) u) f j h
  exact ⟨(scalarDiagramRestriction κ u).obj Z, (scalarDiagramRestriction κ u).map f, (scalarDiagramRestriction κ u).map s, fun i => hs _, fun j => key f j (hf _)⟩

theorem Models.approx {Y : UnitsActionSSetDiagram κ I} {X : KSp κ I} (h : Models p Y X) (u : J ⥤ I) : Approx p u Y X := by
  obtain ⟨Z, f, s, hs, hf⟩ := h
  refine ⟨Z, f, s, hs, ?_⟩
  exact finPd_of_quasiIso fun i => hf (u.obj i)

variable [CharP κ p] [PerfectRing κ p]

theorem Approx.approx_of_roof {u : J ⥤ I} {Y : UnitsActionSSetDiagram κ I} {X X' Z' : KSp κ I} (h : Approx p u Y X) (g : X ⟶ Z') (t : X' ⟶ Z')
    (ht : stableHomologyEquivalences p _ t) (hg : ConeFiniteProjDim (Functor.whiskerLeft u ((diagramTwistedChains (Units.coeHom κ) I).map g))) : Approx p u Y X' := by
  obtain ⟨Z, f, s, hs, hf⟩ := h
  obtain ⟨C, i, j, r, hm, hi, hj, hr⟩ := exists_cylinder s
  have : Mono i := by
    have : Mono (coprod.inl : X ⟶ X ⨿ Z) := inferInstance
    rw [← coprod.inl_desc i j]; infer_instance
  have wr : stableHomologyEquivalences p _ r := fun a => (hr a).of_algebra ℤ _
  have wi : stableHomologyEquivalences p _ i := (stableHomologyEquivalences p _).of_postcomp i r wr (hi ▸ hs)
  have wj : stableHomologyEquivalences p _ j := (stableHomologyEquivalences p _).of_postcomp j r wr (hj ▸ (stableHomologyEquivalences p _).id_mem _)
  have wv : stableHomologyEquivalences p _ (pushout.inr i g) := fun a =>
    (isEqv_pushout _ ((IsPushout.of_hasPushout i g).map ((evaluation _ _).obj a))).1.1 (wi a)
  refine ⟨pushout i g, f ≫ j ≫ pushout.inl i g, t ≫ pushout.inr i g, (stableHomologyEquivalences p _).comp_mem _ _ ht wv, ?_⟩
  have q {A B : KSp κ I} {f : A ⟶ B} (h : stableHomologyEquivalences p _ f) := quasiIso_twistedChainDiagram_map h
  generalize diagramTwistedChains (Units.coeHom κ) I = F at *
  have w {A B : KSp κ I} {f : A ⟶ B} (h : stableHomologyEquivalences p _ f) : ConeFiniteProjDim (Functor.whiskerLeft u (F.map f)) := finPd_of_quasiIso fun _ => q h _
  simp only [Functor.map_comp, Functor.whiskerLeft_comp]
  rw [hf.comp_iff_right, (w wj).comp_iff_right, ← (w wi).comp_iff_right, ← Functor.whiskerLeft_comp, ← F.map_comp, pushout.condition,
    F.map_comp, Functor.whiskerLeft_comp, hg.comp_iff_right]
  exact w wv
end

section
variable {p : ℕ} {κ : Type} [Field κ] {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K] {Γ : Type} [Group Γ]

theorem kap_const (q : I ⥤ K) (F : GSp ⥤ GSp) (X : KSp κ I) : (kap κ (q ⋙ (Functor.const K).obj F)).obj X = X ⋙ F := apply_const F X

theorem restriction_kap {Ψ : J ⥤ GSp ⥤ GSp} (u : J ⥤ I) (Φ : I ⥤ GSp ⥤ GSp) (X : KSp κ I) (h : u ⋙ Φ = Ψ) :
    (scalarDiagramRestriction κ u).obj ((kap κ Φ).obj X) = (kap κ Ψ).obj ((scalarDiagramRestriction κ u).obj X) := h ▸ rfl

theorem IsMod.isMod_restrict {X : KSp κ I} (h : IsMod p X) (u : J ⥤ I) : IsMod p ((scalarDiagramRestriction κ u).obj X) where
  add j n a b c e := by
    have (a : κˣ) : scal ((GammaSpaceModel.scalarDiagramRestriction κ u).obj X) j a = scal X (u.obj j) a := congrArg X.map (Prod.ext (u.map_id j) rfl)
    rw [this, this, this]
    exact h.add _ n a b c e
  bounded := h.bounded.imp fun _ h n hn _ => h n hn _

def twistedHomologyRestrictIso {R : Type} [CommRing R] (χ : κˣ →* R) (u : J ⥤ I) (X : KSp κ I) (i : ℕ) :
    homologyDiagram ((diagramTwistedChains χ J).obj ((scalarDiagramRestriction κ u).obj X)) i ≅ u ⋙ homologyDiagram ((diagramTwistedChains χ I).obj X) i := by
  have e := twistedChainsRestrictIso χ u
  generalize diagramTwistedChains χ I = F at *
  generalize diagramTwistedChains χ J = G at *
  exact Functor.isoWhiskerRight (e.app X) _

theorem spaces_res (u : J ⥤ I) (Y : UnitsActionSSetDiagram κ I) : (spaces J).obj ((scalarDiagramRestriction κ u).obj Y) = u ⋙ (spaces I).obj Y := by
  have h {A : Type} [SmallCategory A] {C : Type 1} [Category.{0} C] (Y : I × A ⥤ C) :
      Functor.curry.obj (u.prod (𝟭 A) ⋙ Y) = u ⋙ Functor.curry.obj Y := by
    apply Functor.uncurry_obj_injective
    rw [Functor.uncurry_obj_curry_obj]
    exact congrArg (u.prod (𝟭 A) ⋙ ·) (Functor.uncurry_obj_curry_obj Y).symm
  exact congrArg (· ⋙ Action.FunctorCategoryEquivalence.inverse) (h Y)

theorem fixDiag_res {Δ Λ : Type} [Group Δ] [CommGroup Λ] (u : Δ →* Γ) (Y : UnitsActionSSetDiagram κ (SingleObj Γ)) (g : Δ) (ρ : Λ →* Δ) :
    fixDiag (act ((scalarDiagramRestriction κ u.toFunctor).obj Y) g) ((act ((scalarDiagramRestriction κ u.toFunctor).obj Y)).comp ρ) =
      fixDiag (act Y (u g)) ((act Y).comp (u.comp ρ)) := by
  refine (congrArg (fun F => fixDiag (autOf F g) ((autOf F).comp ρ)) (spaces_res u.toFunctor Y)).trans ?_
  exact congrArg₂ (fixDiag (X := space Y)) (Iso.ext rfl) (MonoidHom.ext fun _ => Iso.ext rfl)

variable (κ I) in
def emptySet : UnitsActionSSetDiagram κ I := (Functor.const _).obj ((Functor.const _).obj Empty)

theorem finDim_emptySet : Tr.FinDim (space (emptySet κ (SingleObj Γ))) := ⟨0, ⟨fun _ _ => Set.ext fun x => Empty.elim x⟩⟩

variable [Fact p.Prime]

theorem isShift_id : IsShift p κ 0 ((Functor.const K).obj (𝟭 GSp)) where
  eqv _ _ _ _ h := h
  linked q c X Y _ h := by rwa [kap_const, kap_const, Functor.comp_id, Functor.comp_id]
  hmg q X χ _ := by
    rw [kap_const, Functor.comp_id]
    exact ⟨fun i hi => absurd hi i.not_lt_zero, fun i => ⟨Iso.refl _⟩⟩

theorem approx_emptySet [CharP κ p] [PerfectRing κ p] {X : KSp κ (SingleObj Γ)} (h : IsMod p X) :
    Approx p (cyc (1 : Γ)) (emptySet κ _) X := by
  have z (i n) : IsZero ((H (ZMod p) n).obj ((emptySet κ (SingleObj Γ) ⋙ free).obj i)) := by
    refine (IsInitial.isInitialObj (H (ZMod p) n) _ (IsInitial.ofUniqueHom (fun Y => ?_) ?_)).isZero
    · exact { app _ := { app _ := ↾fun x => Empty.elim x.1, naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x => Empty.elim x.1 }
              naturality _ _ _ := GammaSet₂.hom_ext fun _ x => Empty.elim x.1 }
    · exact fun _ _ => GSp.hom_ext fun _ _ x => Empty.elim x.1
  have f : emptySet κ _ ⋙ free ⟶ X :=
    { app _ :=
        { app _ := { app _ := ↾fun x => Empty.elim x.1, naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x => Empty.elim x.1 }
          naturality _ _ _ := GammaSet₂.hom_ext fun _ x => Empty.elim x.1 }
      naturality _ _ _ := GSp.hom_ext fun _ _ x => Empty.elim x.1 }
  have h' : IsMod p (emptySet κ (SingleObj Γ) ⋙ free) := ⟨fun _ _ _ _ _ _ => (z _ _).eq_of_src _ _, 0, fun _ _ _ => z _ _⟩
  obtain ⟨d, hd⟩ := h.exactAt
  obtain ⟨d', hd'⟩ := h'.exactAt
  refine ⟨X, f, 𝟙 X, (stableHomologyEquivalences p _).id_mem _, ?_⟩
  have : Subsingleton (Subgroup.zpowers (1 : Γ)) := by rw [Subgroup.zpowers_one_eq_bot]; infer_instance
  generalize diagramTwistedChains (Units.coeHom κ) (SingleObj Γ) = F at *
  exact finPd_of_subsingleton _ ⟨d + d', fun n hn => (quasiIsoAt_iff_exactAt _ n (hd' n (by omega) _)).2 (hd n (by omega) _)⟩
end

end ArtinAllFields.GammaSpaceModel
