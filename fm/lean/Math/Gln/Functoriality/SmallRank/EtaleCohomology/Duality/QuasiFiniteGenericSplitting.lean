import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ConstructibleSheavesPerfectPairings
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.GlobalSections
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.SectionsOverField
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.Basic
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.AbelianGroupSystems
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.CofilteredLimits
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.CorrespondenceSpecialisation
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Specialization
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianBounds
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Hypothesis
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.VanishingOffSmallClosed
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.SkyscraperSheaves
import Gln.Functoriality.SmallRank.Valuations.Places.EtalePointInPlace
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace PointLifting

theorem pt_lift {R : Type} [Field R] {U : SmallScheme₂} (z : Sp R ⟶ U) (J : U.Opens) (hJ : IsAffineOpen J)
    (h : z (IsLocalRing.closedPoint R) ∈ J) :
    ∃ ψ : Γ(U, J) →+* R, z = Spec.map (CommRingCat.ofHom ψ) ≫ hJ.fromSpec := by
  have hr : Set.range z ⊆ Set.range hJ.fromSpec := by
    rw [hJ.range_fromSpec]
    rintro _ ⟨c, rfl⟩
    have e : c = IsLocalRing.closedPoint R := (inferInstance : Subsingleton (PrimeSpectrum R)).elim _ _
    rw [e]
    exact h
  have e := IsOpenImmersion.lift_fac hJ.fromSpec z hr
  refine ⟨(Spec.preimage (IsOpenImmersion.lift hJ.fromSpec z hr)).hom, ?_⟩
  exact e.symm.trans (congrArg (· ≫ hJ.fromSpec) (Spec.map_preimage _).symm)
end PointLifting

theorem split : StSplit := by
  intro U X _ _ u _ _ _ x
  obtain ⟨X₀, hX₀, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  have : IsNoetherianRing Γ(X, X₀) := IsLocallyNoetherian.component_noetherian ⟨X₀, hX₀⟩
  have hc : IsCompact ((u ⁻¹ᵁ X₀ : U.Opens) : Set U) :=
    QuasiCompact.isCompact_preimage _ X₀.2 hX₀.isCompact
  obtain ⟨Us, hUs, hfin, hsup⟩ := U.isBasis_affineOpens.exists_finite_of_isCompact hc
  have : Finite Us := hfin
  let C (j : Us) : Type := Γ(U, j.1)
  have hle (j : Us) : j.1 ≤ u ⁻¹ᵁ X₀ := hsup ▸ le_sSup j.2
  let f (j : Us) : Γ(X, X₀) →+* C j := (u.appLE X₀ j.1 (hle j)).hom
  have hj (j : Us) : IsAffineOpen j.1 := hUs j.2
  obtain ⟨p, hp⟩ : ∃ p : PrimeSpectrum Γ(X, X₀), hX₀.fromSpec p = x := by
    have : x ∈ Set.range hX₀.fromSpec := by rw [hX₀.range_fromSpec]; exact hx
    exact this
  let κ := p.asIdeal.ResidueField
  let Ω := AlgebraicClosure κ
  let a : Γ(X, X₀) →+* Ω := (algebraMap κ Ω).comp (algebraMap Γ(X, X₀) κ)
  obtain ⟨B, _, _, _, β, e, s, hfp, hea, hinj, hs, hcov⟩ := FiniteAlgebraPoints.ring_split C f
    (fun j => LocallyOfFiniteType.finiteType_appLE u hX₀ (hj j) (hle j))
    (fun j => LocallyQuasiFinite.quasiFinite_appLE hX₀ (hj j) (hle j)) a
  let q : Sp B ⟶ Spec Γ(X, X₀) := Spec.map (CommRingCat.ofHom β)
  let g : Sp B ⟶ X := q ≫ hX₀.fromSpec
  have hgen : q (genericPoint (Sp B)) = p := by
    rw [genericPoint_eq_bot_of_affine (CommRingCat.of B)]
    change PrimeSpectrum.comap β (⊥ : PrimeSpectrum B) = p
    apply PrimeSpectrum.ext
    ext r
    change β r ∈ (⊥ : Ideal B) ↔ r ∈ p.asIdeal
    rw [Ideal.mem_bot]
    rw [← Ideal.algebraMap_residueField_eq_zero, ← map_eq_zero_iff e hinj,
      ← map_eq_zero_iff (algebraMap κ Ω) (algebraMap κ Ω).injective]
    exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun hea r))
  let I := Σ j : Us, {τ // τ ∈ s j}
  have : Finite I := inferInstance
  obtain ⟨n, ⟨eq⟩⟩ := Finite.exists_equiv_fin I
  let σ' (i : I) : Sp B ⟶ U := Spec.map (CommRingCat.ofHom i.2.1) ≫ (hj i.1).fromSpec
  have hσ' (i : I) : σ' i ≫ u = g := by
    have e1 : (u.appLE X₀ i.1.1 (hle i.1)) ≫ CommRingCat.ofHom i.2.1 = CommRingCat.ofHom β := by
      rw [← hs i.1 i.2.1 i.2.2]
      rfl
    simp only [σ', g, q, Category.assoc]
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec u hX₀ (hj i.1) (hle i.1), ← Category.assoc, ← Spec.map_comp, e1]
  refine ⟨Sp B, inferInstance, inferInstance, inferInstance, g, n, fun k => σ' (eq.symm k), ?_, fun k => hσ' _, ?_, ?_⟩
  · change hX₀.fromSpec (q (genericPoint (Sp B))) = x
    rw [hgen, hp]
  · intro y z hz
    have hmem : z (IsLocalRing.closedPoint y.Ω) ∈ u ⁻¹ᵁ X₀ := by
      have e1 : u (z (IsLocalRing.closedPoint y.Ω)) = g (y.x (IsLocalRing.closedPoint y.Ω)) := by
        exact congrArg (fun t : Sp y.Ω ⟶ X => t (IsLocalRing.closedPoint y.Ω)) hz
      change u (z (IsLocalRing.closedPoint y.Ω)) ∈ X₀
      rw [e1]
      change hX₀.fromSpec _ ∈ X₀
      have : hX₀.fromSpec (q (y.x (IsLocalRing.closedPoint y.Ω))) ∈ Set.range hX₀.fromSpec := ⟨_, rfl⟩
      rw [hX₀.range_fromSpec] at this
      exact this
    rw [hsup] at hmem
    obtain ⟨J, hJ, hzJ⟩ := TopologicalSpace.Opens.mem_sSup.1 hmem
    let j : Us := ⟨J, hJ⟩
    obtain ⟨ψ, hψ⟩ := PointLifting.pt_lift z J (hj j) hzJ
    obtain ⟨y', hy'⟩ : ∃ y' : B →+* y.Ω, y.x = Spec.map (CommRingCat.ofHom y') :=
      ⟨(Spec.preimage y.x).hom, (Spec.map_preimage y.x).symm⟩
    have hcomp : ψ.comp (f j) = y'.comp β := by
      have h1 : Spec.map (CommRingCat.ofHom (ψ.comp (f j))) ≫ hX₀.fromSpec =
          Spec.map (CommRingCat.ofHom (y'.comp β)) ≫ hX₀.fromSpec := by
        have e1 : CommRingCat.ofHom (ψ.comp (f j)) = (u.appLE X₀ J (hle j)) ≫ CommRingCat.ofHom ψ := rfl
        have e2 : CommRingCat.ofHom (y'.comp β) = CommRingCat.ofHom β ≫ CommRingCat.ofHom y' := rfl
        rw [e1, e2, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
          IsAffineOpen.SpecMap_appLE_fromSpec u hX₀ (hj j) (hle j), ← Category.assoc, ← hψ, hz, hy']
      have h3 := Spec.map_injective ((cancel_mono _).1 h1)
      exact congrArg CommRingCat.Hom.hom h3
    obtain ⟨τ, hτ, et⟩ := hcov y.Ω y' j ψ hcomp
    refine ⟨eq ⟨j, τ, hτ⟩, ?_⟩
    change z = y.x ≫ σ' (eq.symm (eq ⟨j, τ, hτ⟩))
    rw [Equiv.symm_apply_apply, hψ, hy', et]
    change _ = _ ≫ Spec.map (CommRingCat.ofHom τ) ≫ (hj j).fromSpec
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  · intro V' hV'
    let T : Set (PrimeSpectrum B) := (V' : Set (Sp B))
    have hV'c : Topology.IsConstructible T :=
      (TopologicalSpace.NoetherianSpace.isCompact T).isConstructible V'.2
    have hq := PrimeSpectrum.isConstructible_comap_image hfp hV'c
    obtain ⟨W₀, hW₀, hpW, hsub⟩ := FiniteAlgebraPoints.cons_nhd hq p ⟨genericPoint (Sp B), hV', hgen⟩
    have hop : IsOpen (hX₀.fromSpec '' W₀) := hX₀.fromSpec.isOpenEmbedding.isOpenMap _ hW₀
    refine ⟨⟨_, hop⟩, ⟨p, hpW, hp⟩, ?_⟩
    rintro _ ⟨⟨w, hw, rfl⟩, hcl⟩
    have hcl' : w ∈ closure {p} := by
      have emb := hX₀.fromSpec.isOpenEmbedding.isEmbedding
      have key : ∀ p' : Spec Γ(X, X₀), hX₀.fromSpec p' = x → w ∈ closure ({p'} : Set (Spec Γ(X, X₀))) := by
        intro p' h
        rw [emb.closure_eq_preimage_closure_image, Set.image_singleton, h]
        exact hcl
      exact key p hp
    obtain ⟨v, hv, rfl⟩ := hsub ⟨hw, hcl'⟩
    exact ⟨v, hv, rfl⟩
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
variable {Λ : Type} [Field Λ]
theorem gen_split {X V : SmallScheme₂} (F : Sh Λ X) (U : X.Etale) (s : F.obj.obj (op U))
    (hs : ∀ (G : Sh Λ X) (a : F ⟶ G), a.hom.app (op U) s = 0 → a = 0)
    (g : V ⟶ X) (n : ℕ) (σ : Fin n → (V ⟶ U.left)) (hσ : ∀ i, σ i ≫ eh U = g)
    (hc : ∀ (y : GPt V) (z : Sp y.Ω ⟶ U.left), z ≫ eh U = y.x ≫ g → ∃ i, z = y.x ≫ σ i) :
    ∃ t : Fin n → (one Λ V ⟶ (pb Λ g).obj F), ∀ (G : Sh Λ V) (a : (pb Λ g).obj F ⟶ G), (∀ i, t i ≫ a = 0) → a = 0 := by
  let P := (pb Λ g).obj F
  let u₀ := (etalePullbackPushAdj Λ g).unit.app F
  let W := (bcE g).obj U
  let τ : ∀ i, top V ⟶ W := fun i => etaleHomMk (pullback.lift (σ i) (𝟙 V) ((hσ i).trans (Category.id_comp g).symm)) (pullback.lift_snd _ _ _)
  let b : P.obj.obj (op W) := u₀.hom.app (op U) s
  choose t ht using fun i => StalkVanishing.exists_one (Λ := Λ) (G := P) (P.obj.map (τ i).op b)
  refine ⟨t, fun G a h => ?_⟩
  have hv : a.hom.app (op W) b = 0 := by
    have hcov : Sieve.ofArrows (fun _ : Fin n => top V) τ ∈ V.smallEtaleTopology W := by
      rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      ext w
      simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨y, rfl, -⟩ := exists_small w
      obtain ⟨i, hi⟩ := hc (y.map (eh W)) (y.x ≫ pullback.fst (eh U) g) ((Category.assoc _ _ _).trans ((y.x ≫= pullback.condition).trans (Category.assoc _ _ _).symm))
      have hy : y.x = (y.map (eh W)).x ≫ (τ i).left := by
        have l1 : (τ i).left ≫ pullback.fst (eh U) g = σ i := pullback.lift_fst _ _ _
        have l2 : (τ i).left ≫ pullback.snd (eh U) g = 𝟙 V := pullback.lift_snd _ _ _
        refine pullback.hom_ext (hi.trans ?_) ?_
        · exact ((y.map (eh W)).x ≫= l1).symm.trans (Category.assoc _ _ _).symm
        · exact (Category.comp_id _).symm.trans (((y.map (eh W)).x ≫= l2).symm.trans (Category.assoc _ _ _).symm)
      exact ⟨i, (y.map (eh W)).x (IsLocalRing.closedPoint y.Ω), (Scheme.Hom.comp_apply _ _ _).symm.trans
        (congrArg (fun m : Sp y.Ω ⟶ W.left => m (IsLocalRing.closedPoint y.Ω)) hy.symm)⟩
    refine Presieve.IsSeparatedFor.ext (t₁ := a.hom.app (op W) b) (t₂ := 0) ((isSheaf_forget_etaleSheaf G) _ hcov).isSeparatedFor ?_
    rintro Y f ⟨Z, h', g', ⟨i⟩, rfl⟩
    have hi : G.obj.map (τ i).op (a.hom.app (op W) b) = 0 := by
      have h1 := congrArg (fun c => c.hom b) (a.hom.naturality (τ i).op)
      refine (Eq.symm h1).trans ?_
      show a.hom.app (op (top V)) (P.obj.map (τ i).op b) = 0
      rw [← ht i]
      have h2 := congrArg (fun c => c.hom.app (op (top V)) (StalkVanishing.e1 Λ V)) (h i)
      exact h2
    show G.obj.map (h' ≫ τ i).op (a.hom.app (op W) b) = G.obj.map (h' ≫ τ i).op 0
    rw [map_zero, op_comp, Functor.map_comp]
    show (G.obj.map h'.op) (G.obj.map (τ i).op (a.hom.app (op W) b)) = 0
    rw [hi, map_zero]
  have hA : (etalePullbackPushAdj Λ g).homEquiv _ _ a = 0 := hs _ _ (by
    rw [Adjunction.homEquiv_unit]
    exact hv)
  apply ((etalePullbackPushAdj Λ g).homEquiv _ _).injective
  rw [hA, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_zero, comp_zero]
namespace NoetherianConstructible
theorem exists_cover (X : SmallScheme₂) [IsNoetherian X] (Pg : ∀ V : SmallScheme₂, (V ⟶ X) → Prop)
    (h : ∀ x : X, ∃ (V : SmallScheme₂) (g : V ⟶ X), Pg V g ∧ ∃ W : X.Opens, x ∈ W ∧ (W : Set X) ∩ closure {x} ⊆ Set.range g) :
    ∃ L : List (Σ V : SmallScheme₂, V ⟶ X), (∀ p ∈ L, Pg p.1 p.2) ∧ ∀ x, ∃ p ∈ L, x ∈ Set.range p.2 := by
  have key : ∀ T : TopologicalSpace.Closeds X, ∃ L : List (Σ V : SmallScheme₂, V ⟶ X), (∀ p ∈ L, Pg p.1 p.2) ∧
      ∀ x ∈ T, ∃ p ∈ L, x ∈ Set.range p.2 := by
    intro T
    induction T using WellFoundedLT.induction with
    | ind T ih =>
    by_cases hne : (T : Set X).Nonempty
    swap
    · exact ⟨[], by simp, fun x hx => (hne ⟨x, hx⟩).elim⟩
    by_cases hirr : IsPreirreducible (T : Set X)
    · have hI : IsIrreducible (T : Set X) := ⟨hne, hirr⟩
      obtain ⟨x, hx⟩ : ∃ x : X, closure {x} = (T : Set X) := ⟨hI.genericPoint, by
        have := hI.isGenericPoint_genericPoint_closure.def
        rwa [T.isClosed.closure_eq] at this⟩
      obtain ⟨V, g, hP, W, hxW, hW⟩ := h x
      have hxT : x ∈ (T : Set X) := by rw [← hx]; exact subset_closure (Set.mem_singleton x)
      let T' : TopologicalSpace.Closeds X := ⟨(T : Set X) ∩ (W : Set X)ᶜ, T.isClosed.inter W.isOpen.isClosed_compl⟩
      have hlt : T' < T := by
        refine lt_of_le_of_ne (fun y hy => hy.1) (fun e => ?_)
        have : x ∈ T' := by rw [e]; exact hxT
        exact this.2 hxW
      obtain ⟨L, hL, hc⟩ := ih T' hlt
      refine ⟨⟨V, g⟩ :: L, ?_, fun y hy => ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hP
        · exact hL p hp
      · by_cases hyW : y ∈ (W : Set X)
        · exact ⟨⟨V, g⟩, List.mem_cons_self, hW ⟨hyW, by rw [hx]; exact hy⟩⟩
        · obtain ⟨p, hp, hy'⟩ := hc y ⟨hy, hyW⟩
          exact ⟨p, List.mem_cons_of_mem _ hp, hy'⟩
    · rw [isPreirreducible_iff_isClosed_union_isClosed] at hirr
      push Not at hirr
      obtain ⟨z₁, z₂, h₁, h₂, hu, n₁, n₂⟩ := hirr
      let T₁ : TopologicalSpace.Closeds X := ⟨(T : Set X) ∩ z₁, T.isClosed.inter h₁⟩
      let T₂ : TopologicalSpace.Closeds X := ⟨(T : Set X) ∩ z₂, T.isClosed.inter h₂⟩
      have l₁ : T₁ < T := lt_of_le_of_ne (fun y hy => hy.1) (fun e => n₁ (fun y hy => by
        have : y ∈ T₁ := e ▸ hy
        exact this.2))
      have l₂ : T₂ < T := lt_of_le_of_ne (fun y hy => hy.1) (fun e => n₂ (fun y hy => by
        have : y ∈ T₂ := e ▸ hy
        exact this.2))
      obtain ⟨L₁, a₁, b₁⟩ := ih T₁ l₁
      obtain ⟨L₂, a₂, b₂⟩ := ih T₂ l₂
      refine ⟨L₁ ++ L₂, fun p hp => ?_, fun y hy => ?_⟩
      · rcases List.mem_append.1 hp with hp | hp
        · exact a₁ p hp
        · exact a₂ p hp
      · rcases hu hy with h | h
        · obtain ⟨p, hp, hy'⟩ := b₁ y ⟨hy, h⟩
          exact ⟨p, List.mem_append_left _ hp, hy'⟩
        · obtain ⟨p, hp, hy'⟩ := b₂ y ⟨hy, h⟩
          exact ⟨p, List.mem_append_right _ hp, hy'⟩
  obtain ⟨L, hL, hc⟩ := key ⊤
  exact ⟨L, hL, fun x => hc x trivial⟩
theorem isNoetherianObject_of_local_cover {X : SmallScheme₂} [IsNoetherian X] (F : Sh Λ X)
    (h : ∀ x : X, ∃ (V : SmallScheme₂) (g : V ⟶ X), IsNoetherianObject ((pb Λ g).obj F) ∧
      ∃ W : X.Opens, x ∈ W ∧ (W : Set X) ∩ closure {x} ⊆ Set.range g) : IsNoetherianObject F := by
  obtain ⟨L, hL, hc⟩ := exists_cover X (fun V g => IsNoetherianObject ((pb Λ g).obj F)) h
  refine StalkVanishing.isNoetherianObject_of_finite_cover F (Fin L.length) (fun i => (L.get i).1) (fun i => (L.get i).2) (fun x => ?_)
    (fun i => hL _ (List.get_mem _ _))
  obtain ⟨p, hp, hx⟩ := hc x
  obtain ⟨i, rfl⟩ := List.get_of_mem hp
  exact ⟨i, hx⟩
theorem constructible_of_isNoetherianObject {X : SmallScheme₂} (hB : StBasic Λ) (hU : StUnion Λ) (F : Sh Λ X) [IsNoetherianObject F] : Cons F := by
  obtain ⟨J, _, _, E, ι, ⟨hc⟩, hE⟩ := hU F
  let m : J → Subobject F := fun j => have := (hE j).2; Subobject.mk (ι.app j)
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (wellFounded_gt (α := Subobject F)).has_min (Set.range m)
    ⟨_, ⟨IsFiltered.nonempty.some, rfl⟩⟩
  let ι' : ∀ j, E.obj j ⟶ F := ι.app
  have hw : ∀ {a b : J} (f : a ⟶ b), E.map f ≫ ι' b = ι' a := fun {a b} f => by
    simp [ι']
  have : Epi (ι' j) := ⟨fun {G} a b h => hc.hom_ext fun k => by
    have := (hE j).2
    have := (hE (IsFiltered.max j k)).2
    let mm := IsFiltered.max j k
    have hle : m j ≤ m mm := Subobject.mk_le_mk_of_comm (E.map (IsFiltered.leftToMax j k)) (hw _)
    have hge : m mm ≤ m j := by
      by_contra hn
      exact hj _ ⟨mm, rfl⟩ (lt_of_le_not_ge hle hn)
    let t := Subobject.ofMkLEMk _ _ hge
    have ht : t ≫ ι' j = ι' mm := Subobject.ofMkLEMk_comp hge
    have hk : ι' k = (E.map (IsFiltered.rightToMax j k) ≫ t) ≫ ι' j := by
      rw [Category.assoc, ht, hw]
    show ι' k ≫ a = ι' k ≫ b
    rw [hk]
    simp only [Category.assoc]
    rw [h]⟩
  exact hB.1 (ι' j) (hE j).1
end NoetherianConstructible
theorem constructible_iff_noetherian_of_split (hS : StSplit) (hF : StFam Λ) (hB : StBasic Λ) (hU : StUnion Λ) : ConstructibleIffNoetherian Λ := by
  intro X _ _ F
  refine ⟨fun hC => ?_, fun hN => NoetherianConstructible.constructible_of_isNoetherianObject hB hU F⟩
  obtain ⟨U, hUa, s, hs⟩ := hF.2 F hC
  have : QuasiCompact (eh U) := inferInstance
  have : LocallyOfFiniteType (eh U) := inferInstance
  have : LocallyQuasiFinite (eh U) := inferInstance
  refine NoetherianConstructible.isNoetherianObject_of_local_cover F (fun x => ?_)
  obtain ⟨V, _, _, _, g, n, σ, hg, hσ, hcov, hop⟩ := hS (eh U) x
  obtain ⟨W, hxW, hW⟩ := hop ⊤ trivial
  obtain ⟨t, ht⟩ := gen_split F U s hs g n σ hσ hcov
  have := StalkVanishing.isNoetherianObject_one (Λ := Λ) V
  exact ⟨V, g, NoetherianSheaves.isNoetherianObject_of_generators n t ht, W, hxW, fun y hy => by
    obtain ⟨v, -, rfl⟩ := hW hy
    exact ⟨v, rfl⟩⟩
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace SheafHomFibreComparison
variable {Λ : Type} [Field Λ] {X Y T T' : SmallScheme₂}
def cm (ν : X ⟶ Y) (F : Sh Λ X) (w : T ⟶ X) (v : T ⟶ Y) (h : w ≫ ν = v) :
    (pb Λ v).obj ((push Λ ν).obj F) ⟶ (pb Λ w).obj F :=
  (pbComp Λ w ν v h).inv.app _ ≫ (pb Λ w).map ((etalePullbackPushAdj Λ ν).counit.app F)
theorem ofSh_cm (ν : X ⟶ Y) (F : Sh Λ X) (w : T ⟶ X) (v : T ⟶ Y) (h : w ≫ ν = v) :
    DerivedArrowOver.ofSh (cm ν F w v h) = (DerivedArrowOver.ofSh (𝟙 ((pb Λ w).obj F))).comp (DerivedArrowOver.ofSh ((etalePullbackPushAdj Λ ν).counit.app F)) v 0 h := by
  rw [DerivedArrowOver.ofSh_comp]; simp [cm]
theorem ofDerived_comp_ofSheaf_id_eq_ofSheaf (v : T ⟶ Y) (H : Sh Λ Y) {G : Sh Λ T} (b : (pb Λ v).obj H ⟶ G) :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ T).map b)).comp (DerivedArrowOver.ofSh (𝟙 ((pb Λ v).obj H))) v 0 (Category.id_comp v) = DerivedArrowOver.ofSh b := by
  rw [DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofSh_comp, pbComp_id_left_inv_app]
  congr 1
  simp
theorem fib_bij (ν : X ⟶ Y) [IsFinite ν] (F : Sh Λ X) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ Y) :
    Finite {x : Sp Ω ⟶ X // x ≫ ν = y} ∧
    Function.Bijective (fun (e : (Γ' Λ (Sp Ω)).obj ((pb Λ y).obj ((push Λ ν).obj F)))
      (x : {x : Sp Ω ⟶ X // x ≫ ν = y}) => (Γ' Λ (Sp Ω)).map (cm ν F x.1 y x.2) e) := by
  let H := (push Λ ν).obj F
  let q := pullback.fst ν y
  let p := pullback.snd ν y
  have sq : IsPullback q p ν y := IsPullback.of_hasPullback _ _
  let φ : DerivedArrowOver ν 0 ((singleTerm₂ Λ X).obj F) ((singleTerm₂ Λ Y).obj H) := DerivedArrowOver.ofSh ((etalePullbackPushAdj Λ ν).counit.app F)
  let K' := (singleTerm₂ Λ (pullback ν y)).obj ((pb Λ q).obj F)
  let L' := (singleTerm₂ Λ (Sp Ω)).obj ((pb Λ y).obj H)
  let ψ : DerivedArrowOver q 0 K' ((singleTerm₂ Λ X).obj F) := DerivedArrowOver.ofSh (𝟙 _)
  let χ : DerivedArrowOver y 0 L' ((singleTerm₂ Λ Y).obj H) := DerivedArrowOver.ofSh (𝟙 _)
  have hψ : ψ.IsCartesianOfDegree := (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance
  have hχ : χ.IsCartesianOfDegree := (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance
  obtain ⟨φ', hbc⟩ := exists_isBC sq φ ψ χ hψ hχ
  have hp : φ'.IsPush := baseChangeAlong_integral ν y φ' φ ψ χ hbc (bounded_single₂ F) (counit_isPush_of_isIntegralHom ν F)
  have hac := hp.acyc 0 0 (by simp)
  obtain ⟨hfin, hbij⟩ := HH_finite_scheme_bijective_points p K' 0
  have L : ∀ (t : Sp Ω ⟶ pullback ν y) (x : Sp Ω ⟶ X) (hq : t ≫ q = x) (hp' : t ≫ p = 𝟙 _) (hν : x ≫ ν = y),
      ∃ ι : DerivedArrowOver (𝟙 (Sp Ω)) 0 ((singleTerm₂ Λ _).obj ((pb Λ x).obj F)) ((derivedEtalePullback Λ t).obj K'), ι.Acyc ∧ ∀ c : EtaleHypercohomology L' 0,
        (Γ' Λ _).map (cm ν F x y hν) (h0Equiv _ c) = h0Equiv _ (ι.act ((DerivedArrowOver.cartesianArrow t K').act (φ'.act c 0) 0) 0) := by
    intro t x hq hp' hν
    let A : DerivedArrowOver t 0 ((singleTerm₂ Λ _).obj ((pb Λ x).obj F)) K' := DerivedArrowOver.ofSh ((pbComp Λ t q x hq).hom.app F)
    have hA : A.IsCartesianOfDegree := (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance
    obtain ⟨ι, hι⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree t K').bij (𝟙 _) t (Category.id_comp t) 0 0 (by simp) _).2 A
    have hι' : ι.comp (DerivedArrowOver.cartesianArrow t K') t 0 = A := hι
    have hιc : ι.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp t) (by simp) (hι' ▸ hA) (DerivedArrowOver.cart_isCartesianOfDegree t K')
    refine ⟨ι, (DerivedArrowOver.isCartesianOfDegree_iff_acyc ι).1 hιc, fun c => ?_⟩
    let β : DerivedArrowOver (𝟙 (Sp Ω)) 0 ((singleTerm₂ Λ _).obj ((pb Λ x).obj F)) L' := A.comp φ' (𝟙 _) 0 hp'
    have e1 : A.comp ψ x 0 hq = DerivedArrowOver.ofSh (𝟙 _) := by
      rw [DerivedArrowOver.ofSh_comp]; congr 1; simp
    have e2 : β.comp χ y 0 (Category.id_comp y) = DerivedArrowOver.ofSh (cm ν F x y hν) := by
      rw [ofSh_cm]
      show (A.comp φ' (𝟙 _) 0 hp').comp χ y 0 (Category.id_comp y) = _
      rw [DerivedArrowOver.comp_assoc A φ' χ (a := 0) (b := 0) (c := 0) hp' sq.w.symm (Category.id_comp y) (by simp) (by simp) (by simp), hbc.w,
        ← DerivedArrowOver.comp_assoc A ψ φ (a := 0) (b := 0) (c := 0) hq rfl hν (by simp) (by simp) (by simp), e1]
    have e3 : β = DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (cm ν F x y hν)) :=
      (hχ.bij (𝟙 _) y (Category.id_comp y) 0 0 (by simp) _).1 (e2.trans (ofDerived_comp_ofSheaf_id_eq_ofSheaf y H _).symm)
    have e4 : ι.act ((DerivedArrowOver.cartesianArrow t K').act (φ'.act c 0) 0) 0 = β.act c 0 := by
      rw [DerivedArrowOver.act_act (DerivedArrowOver.cartesianArrow t K') φ' c (a := 0) (b := 0) (d := 0) hp' (by simp) (by simp) (by simp),
        DerivedArrowOver.act_act ι _ c (a := 0) (b := 0) (d := 0) (Category.id_comp _) (by simp) (by simp) (by simp)]
      show DerivedArrowOver.act (ι.comp ((DerivedArrowOver.cartesianArrow t K').comp φ' (𝟙 _) 0 hp') (𝟙 _) 0 (Category.id_comp _)) c 0 = DerivedArrowOver.act (A.comp φ' (𝟙 _) 0 hp') c 0
      rw [← hι', DerivedArrowOver.comp_assoc ι (DerivedArrowOver.cartesianArrow t K') φ' (a := 0) (b := 0) (c := 0) (Category.id_comp t) hp' hp' (by simp) (by simp) (by simp)]
    rw [e4, e3, h0Equiv_map]
  have hνf : ∀ t : {t : Sp Ω ⟶ pullback ν y // t ≫ p = 𝟙 _}, (t.1 ≫ q) ≫ ν = y := fun t => by
    rw [Category.assoc, sq.w, ← Category.assoc, t.2, Category.id_comp]
  have hl : ∀ x : {x : Sp Ω ⟶ X // x ≫ ν = y}, ∃ t : Sp Ω ⟶ pullback ν y, t ≫ q = x.1 ∧ t ≫ p = 𝟙 _ := fun x =>
    ⟨sq.lift x.1 (𝟙 _) (by rw [x.2, Category.id_comp]), sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  refine ⟨?_, ?_, ?_⟩
  · choose l h₁ h₂ using hl
    refine Finite.of_injective (fun x => (⟨l x, h₂ x⟩ : {t : Sp Ω ⟶ pullback ν y // t ≫ p = 𝟙 _})) (fun a b h => ?_)
    apply Subtype.ext
    rw [← h₁ a, ← h₁ b]
    exact congrArg (fun t => t.1 ≫ q) h
  · intro e e' h
    obtain ⟨c, rfl⟩ := (h0Equiv _).surjective e
    obtain ⟨c', rfl⟩ := (h0Equiv _).surjective e'
    suffices c = c' by rw [this]
    apply hac.1
    apply hbij.1
    funext t
    obtain ⟨ι, hιa, hE⟩ := L t.1 (t.1 ≫ q) rfl t.2 (hνf t)
    have := congrFun h ⟨t.1 ≫ q, hνf t⟩
    simp only [] at this
    rw [hE, hE] at this
    exact (hιa 0 0 (by simp)).1 ((h0Equiv _).injective this)
  · intro d
    have hs : ∀ t : {t : Sp Ω ⟶ pullback ν y // t ≫ p = 𝟙 _}, ∃ r : EtaleHypercohomology ((derivedEtalePullback Λ t.1).obj K') 0, ∀ c : EtaleHypercohomology L' 0,
        (DerivedArrowOver.cartesianArrow t.1 K').act (φ'.act c 0) 0 = r →
          (Γ' Λ _).map (cm ν F (t.1 ≫ q) y (hνf t)) (h0Equiv _ c) = d ⟨t.1 ≫ q, hνf t⟩ := fun t => by
      obtain ⟨ι, hιa, hE⟩ := L t.1 (t.1 ≫ q) rfl t.2 (hνf t)
      obtain ⟨r, hr⟩ := (hιa 0 0 (by simp)).2 ((h0Equiv _).symm (d ⟨t.1 ≫ q, hνf t⟩))
      refine ⟨r, fun c hc => ?_⟩
      rw [hE, hc]
      simp only [] at hr
      rw [hr, LinearEquiv.apply_symm_apply]
    choose r hr using hs
    obtain ⟨c', hc'⟩ := hbij.2 r
    obtain ⟨c, hc⟩ := hac.2 c'
    refine ⟨h0Equiv _ c, ?_⟩
    funext ⟨x, hx⟩
    obtain ⟨t, hq, ht⟩ := hl ⟨x, hx⟩
    dsimp only at hq
    subst hq
    refine hr ⟨t, ht⟩ c ?_
    simp only [] at hc
    rw [hc]
    exact congrFun hc' ⟨t, ht⟩
end SheafHomFibreComparison
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace SheafGenerators
open SheafHomFibreComparison
variable {Λ : Type} [Field Λ] {X Y T T' V : SmallScheme₂}
theorem epi_of_surj {Ω : Type} [Field Ω] [IsSepClosed Ω] {G G' : Sh Λ (Sp Ω)} (a : G ⟶ G')
    (h : Function.Surjective ((Γ' Λ _).map a)) : Epi a := by
  have h₁ := cst_counit_isIso_3a (Λ := Λ) (Ω := Ω) G
  have h₂ := cst_counit_isIso_3a (Λ := Λ) (Ω := Ω) G'
  have hE : Epi ((Γ' Λ _).map a) := (ModuleCat.epi_iff_surjective _).2 h
  have e := (cstAdj Λ (Sp Ω)).counit.naturality a
  simp only [Functor.comp_map, Functor.id_map] at e
  have : Epi ((cstAdj Λ (Sp Ω)).counit.app G ≫ a) := by
    have := (cstAdj Λ (Sp Ω)).isLeftAdjoint
    rw [← e]; exact epi_comp' ((cst Λ (Sp Ω)).map_epi _) (@IsIso.epi_of_iso _ _ _ _ _ h₂)
  exact epi_of_epi ((cstAdj Λ (Sp Ω)).counit.app G) a
theorem zero_of_Γ {Ω : Type} [Field Ω] [IsSepClosed Ω] {G G' : Sh Λ (Sp Ω)} (a : G ⟶ G')
    (h : ∀ e, (Γ' Λ _).map a e = 0) : a = 0 := by
  have h₁ := cst_counit_isIso_3a (Λ := Λ) (Ω := Ω) G
  have : (cst Λ (Sp Ω)).Additive := (cstAdj Λ (Sp Ω)).left_adjoint_additive
  have e := (cstAdj Λ (Sp Ω)).counit.naturality a
  simp only [Functor.comp_map, Functor.id_map] at e
  have h0 : (Γ' Λ _).map a = 0 := by ext x; exact h x
  rw [h0, CategoryTheory.Functor.map_zero, zero_comp] at e
  exact (cancel_epi ((cstAdj Λ (Sp Ω)).counit.app G)).1 (by rw [← e, comp_zero])
theorem cm_epi (ν : X ⟶ Y) [IsFinite ν] (F : Sh Λ X) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ Y)
    (x : Sp Ω ⟶ X) (h : x ≫ ν = y) : Epi (cm ν F x y h) := by
  classical
  refine epi_of_surj _ (fun d => ?_)
  obtain ⟨-, hb⟩ := fib_bij (Λ := Λ) ν F y
  let z : ∀ x' : {x : Sp Ω ⟶ X // x ≫ ν = y}, (Γ' Λ (Sp Ω)).obj ((pb Λ x'.1).obj F) := fun _ => 0
  obtain ⟨e, he⟩ := hb.2 (Function.update z ⟨x, h⟩ d)
  refine ⟨e, ?_⟩
  have := congrFun he ⟨x, h⟩
  rwa [Function.update_self] at this
theorem stalk_pushforward_jointly_mono (ν : X ⟶ Y) [IsFinite ν] (F : Sh Λ X) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ Y)
    {A : Sh Λ (Sp Ω)} (a : A ⟶ (pb Λ y).obj ((push Λ ν).obj F))
    (h : ∀ (x : Sp Ω ⟶ X) (hx : x ≫ ν = y), a ≫ cm ν F x y hx = 0) : a = 0 := by
  refine zero_of_Γ a (fun e => ?_)
  obtain ⟨-, hb⟩ := fib_bij (Λ := Λ) ν F y
  refine hb.1 (funext fun x => ?_)
  have h1 : (Γ' Λ _).map (a ≫ cm ν F x.1 y x.2) e = 0 := by rw [h x.1 x.2]; rfl
  rw [Functor.map_comp] at h1
  simp only [map_zero]
  exact h1
theorem iso_swap {C : Type*} [Category* C] {A B P D : C} (f : A ≅ B) (g : B ⟶ D) (h : A ⟶ P) (k : P ≅ D)
    (w : f.hom ≫ g = h ≫ k.hom) : f.inv ≫ h = g ≫ k.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, w]; simp
theorem cm_comp (ν : X ⟶ Y) (F : Sh Λ X) (w : T ⟶ X) (v : T ⟶ Y) (h : w ≫ ν = v) (e : T' ⟶ T) (ew : T' ⟶ X)
    (ev : T' ⟶ Y) (hw : e ≫ w = ew) (hv : e ≫ v = ev) (h' : ew ≫ ν = ev) :
    (pb Λ e).map (cm ν F w v h) ≫ (pbComp Λ e w ew hw).hom.app F =
      (pbComp Λ e v ev hv).hom.app _ ≫ cm ν F ew ev h' := by
  have a := pbComp_assoc_app (Λ := Λ) e w ν ew v ev h hv hw h' ((push Λ ν).obj F)
  have n : (pb Λ e).map ((pb Λ w).map ((etalePullbackPushAdj Λ ν).counit.app F)) ≫ (pbComp Λ e w ew hw).hom.app F =
      (pbComp Λ e w ew hw).hom.app ((pb Λ ν).obj ((push Λ ν).obj F)) ≫ (pb Λ ew).map ((etalePullbackPushAdj Λ ν).counit.app F) :=
    (pbComp Λ e w ew hw).hom.naturality ((etalePullbackPushAdj Λ ν).counit.app F)
  have k : (pb Λ e).map ((pbComp Λ w ν v h).inv.app _) ≫ (pbComp Λ e w ew hw).hom.app _ =
      (pbComp Λ e v ev hv).hom.app _ ≫ (pbComp Λ ew ν ev h').inv.app _ :=
    iso_swap ((pb Λ e).mapIso ((pbComp Λ w ν v h).app ((push Λ ν).obj F))) _ _ ((pbComp Λ ew ν ev h').app _) a
  simp only [cm, Functor.map_comp, Category.assoc]
  rw [n, ← Category.assoc, k, Category.assoc]
theorem counit_epi (ν : X ⟶ Y) [IsFinite ν] (F : Sh Λ X) : Epi ((etalePullbackPushAdj Λ ν).counit.app F) := by
  refine epi_of_small _ (fun x _ => ?_)
  have := cm_epi (Λ := Λ) ν F (x.x ≫ ν) x.x rfl
  have e : (pb Λ x.x).map ((etalePullbackPushAdj Λ ν).counit.app F) =
      (pbComp Λ x.x ν _ rfl).hom.app _ ≫ cm ν F x.x (x.x ≫ ν) rfl := by simp [cm]
  rw [e]
  exact epi_comp' inferInstance this
theorem pullback_pushforward_jointly_mono_of_sections (ν : X ⟶ Y) [IsFinite ν] (F : Sh Λ X) (g : V ⟶ Y) (n : ℕ) (σ : Fin n → (V ⟶ X))
    (hσ : ∀ i, σ i ≫ ν = g) (hc : ∀ (y : GPt V) (z : Sp y.Ω ⟶ X), z ≫ ν = y.x ≫ g → ∃ i, z = y.x ≫ σ i)
    (A : Sh Λ V) (a : A ⟶ (pb Λ g).obj ((push Λ ν).obj F)) (h : ∀ i, a ≫ cm ν F (σ i) g (hσ i) = 0) : a = 0 := by
  refine sh_ext_small _ _ (fun y _ => ?_)
  have hb : (pb Λ y.x).map a ≫ (pbComp Λ y.x g _ rfl).hom.app _ = 0 := by
    refine stalk_pushforward_jointly_mono ν F (y.x ≫ g) _ (fun x hx => ?_)
    obtain ⟨i, rfl⟩ := hc y x hx
    have e := cm_comp ν F (σ i) g (hσ i) y.x _ _ rfl rfl hx
    rw [Category.assoc, ← e, ← Category.assoc, ← Functor.map_comp, h i, CategoryTheory.Functor.map_zero, zero_comp]
  rw [CategoryTheory.Functor.map_zero]
  exact (Iso.cancel_iso_hom_right _ _ ((pbComp Λ y.x g _ rfl).app ((push Λ ν).obj F))).1 (by rw [zero_comp]; exact hb)
end SheafGenerators
variable {Λ : Type} [Field Λ]
theorem pushFin_sh (hS : StSplit) (hB : StBasic Λ) (hN : ConstructibleIffNoetherian Λ) : ∀ ⦃X Y : SmallScheme₂⦄ [IsQuasiCompactSeparated Y] [IsNoetherian Y]
    (ν : X ⟶ Y) [IsFinite ν] (F : Sh Λ X), Cons F ↔ Cons ((push Λ ν).obj F) := by
  intro X Y _ _ ν _ F
  constructor
  · intro hC
    refine (hN _).2 (NoetherianConstructible.isNoetherianObject_of_local_cover _ (fun y => ?_))
    obtain ⟨V, _, _, _, g, n, σ, hg, hσ, hcov, hop⟩ := hS ν y
    obtain ⟨W, hxW, hW⟩ := hop ⊤ trivial
    have : IsQuasiCompactSeparated V := ⟨inferInstance, inferInstance⟩
    have hA : ∀ i, IsNoetherianObject ((pb Λ (σ i)).obj F) := fun i => by
      have : QuasiCompact (σ i ≫ ν) := by rw [hσ i]; infer_instance
      have : QuasiCompact (σ i) := QuasiCompact.of_comp (σ i) ν
      exact (hN _).1 (hB.2.2.1 (σ i) F hC)
    refine ⟨V, g, NoetherianSheaves.isNoetherianObject_of_jointly_mono n _ hA (fun i => SheafHomFibreComparison.cm ν F (σ i) g (hσ i))
      (fun G a h => SheafGenerators.pullback_pushforward_jointly_mono_of_sections ν F g n σ hσ hcov G a h), W, hxW, fun y' hy' => ?_⟩
    obtain ⟨v, -, rfl⟩ := hW hy'
    exact ⟨v, rfl⟩
  · intro hC
    have := SheafGenerators.counit_epi (Λ := Λ) ν F
    exact hB.1 ((etalePullbackPushAdj Λ ν).counit.app F) (hB.2.2.1 ν _ hC)
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ConstructiblePullback
open FiniteEtaleCoverSections
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

theorem constructible_pullback_of_quasiCompact (f : X ⟶ Y) [QuasiCompact f] (G : Sh Λ Y) (hG : Cons G) : Cons ((pb Λ f).obj G) := by
  obtain ⟨U, hU, s, hs⟩ := hG
  have hc : CompactSpace ((bcE f).obj U).left := by
    have : QuasiCompact (etaleBaseChangeFst f U) := inferInstanceAs (QuasiCompact (pullback.fst (eh U) f))
    exact QuasiCompact.compactSpace_of_compactSpace (etaleBaseChangeFst f U)
  refine ⟨(bcE f).obj U, hc, ((etalePullbackPushAdj Λ f).unit.app G).hom.app (op U) s, fun H a ha => ?_⟩
  have h1 : (etalePullbackPushAdj Λ f).homEquiv _ _ a = 0 := hs _ _ (by
    rw [Adjunction.homEquiv_unit]
    exact ha)
  apply ((etalePullbackPushAdj Λ f).homEquiv _ _).injective
  rw [h1, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]

theorem cons_cst (X : SmallScheme₂) [CompactSpace X] (M : ModuleCat.{0} Λ) [Module.Finite Λ M] : Cons ((cst Λ X).obj M) := by
  obtain ⟨S, hS⟩ := (inferInstance : Module.Finite Λ M).fg_top
  have hX : CompactSpace (top X).left := inferInstanceAs (CompactSpace X)
  refine cons_of_fam (fun _ : S => top X) _ (fun _ => hX)
    (fun m => ((cstAdj Λ X).unit.app M).hom (m : M)) fun G a ha => ?_
  have h1 : (cstAdj Λ X).homEquiv _ _ a = 0 := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext_on hS fun m hm => ?_
    rw [Adjunction.homEquiv_unit]
    exact ha ⟨m, hm⟩
  apply ((cstAdj Λ X).homEquiv _ _).injective
  rw [h1, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]

lemma isZero_of_fac {C : Type*} [Category* C] [Abelian C] {A I B : C} (e : A ⟶ I) (m : I ⟶ B) [Epi e] [Mono m]
    (h : e ≫ m = 0) : IsZero I :=
  IsZero.of_epi_eq_zero e ((cancel_mono m).1 (h.trans zero_comp.symm))

lemma exists_fac {C : Type*} [Category* C] [Abelian C] {A B : C} (a : A ⟶ B) :
    ∃ (I : C) (e : A ⟶ I) (m : I ⟶ B), Epi e ∧ Mono m ∧ e ≫ m = a :=
  ⟨image a, factorThruImage a, image.ι a, inferInstance, inferInstance, image.fac a⟩

theorem pullback_map_eq_zero_at_point_of_mem_range (g : Y ⟶ X) {F H : Sh Λ X} (a : F ⟶ H) (h : (pb Λ g).map a = 0) (x : GPt X)
    (hx : x.pt ∈ Set.range g) : (pb Λ x.x).map a = 0 := by
  obtain ⟨y0, hy0⟩ := hx
  obtain ⟨y, hy, -⟩ := exists_small y0
  obtain ⟨I, e, m, he, hm, rfl⟩ := exists_fac a
  have he' : Epi ((pb Λ g).map e) := (pb Λ g).map_epi _
  have hm' : Mono ((pb Λ g).map m) := (pb Λ g).map_mono _
  have hI : IsZero ((pb Λ g).obj I) :=
    isZero_of_fac ((pb Λ g).map e) ((pb Λ g).map m) (by rw [← Functor.map_comp, h])
  have h2 : IsZero ((pb Λ (y.x ≫ g)).obj I) :=
    ((pb Λ y.x).map_isZero hI).of_iso ((pbComp Λ y.x g _ rfl).app _).symm
  have h3 : IsZero ((derivedEtalePullback Λ (y.x ≫ g)).obj ((singleTerm₂ Λ X).obj I)) :=
    isZero_dpb_of_isCartesianOfDegree ((DerivedArrowOver.ofSh_isCartesianOfDegree (𝟙 _)).2 inferInstance) ((singleTerm₂ Λ _).map_isZero h2)
  have h4 := isZero_of_pt_eq _ (y.map g) x (by
    rw [← hy0, ← hy]; exact Scheme.Hom.comp_apply _ _ _) h3
  have h5 := isZero_pullback_of_isZero_derivedPullback_single x.x h4
  rw [Functor.map_comp, h5.eq_of_src ((pb Λ x.x).map m) 0, comp_zero]

theorem cons_loc (F : Sh Λ X) (ι : Type) [Finite ι] (V : ι → SmallScheme₂) (g : ∀ i, V i ⟶ X) [∀ i, Etale (g i)]
    (h : ∀ i, Cons ((pb Λ (g i)).obj F)) (hv : VanOn ((singleTerm₂ Λ X).obj F) (⋃ i, Set.range (g i))ᶜ) : Cons F := by
  choose W hW s hs using h
  refine cons_of_fam (fun i => (etMap (g i)).obj (W i)) F (fun i => hW i)
    (fun i => ((etalePullbackIsoRestrict (g i) Λ).hom.app F).hom.app (op (W i)) (s i)) fun G a ha => ?_
  have h0 : ∀ i, (pb Λ (g i)).map a = 0 := fun i => hs i _ _ (by
    have hn := congrArg (fun φ => (φ.hom.app (op (W i))).hom (s i)) ((etalePullbackIsoRestrict (g i) Λ).hom.naturality a)
    have hn' : ((etalePullbackIsoRestrict (g i) Λ).hom.app G).hom.app (op (W i)) (((pb Λ (g i)).map a).hom.app (op (W i)) (s i)) = 0 :=
      hn.trans (ha i)
    have hi := congrArg (((etalePullbackIsoRestrict (g i) Λ).inv.app G).hom.app (op (W i))) hn'
    rw [map_zero] at hi
    refine Eq.trans ?_ hi
    have hid := congrArg (fun φ => (φ.hom.app (op (W i))).hom (((pb Λ (g i)).map a).hom.app (op (W i)) (s i)))
      ((etalePullbackIsoRestrict (g i) Λ).app G).hom_inv_id
    exact hid.symm)
  refine sh_ext_small _ _ fun x _ => ?_
  by_cases hx : x.pt ∈ ⋃ i, Set.range (g i)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    rw [Functor.map_zero]
    exact pullback_map_eq_zero_at_point_of_mem_range (g i) a (h0 i) x hi
  · exact (isZero_pullback_of_isZero_derivedPullback_single x.x (hv x hx)).eq_of_src _ _
end ConstructiblePullback
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace DirectedSubsheafUnion
open FiniteEtaleCoverSections ConstructiblePullback ZeroObject
universe u v
section abstract
variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{0} C]

set_option backward.isDefEq.respectTransparency false in
theorem union_of_dir {J : Type} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J] (F : C) (φ : J →o Subobject F)
    (hall : ∀ (G : C) (b : F ⟶ G), (∀ j, (φ j).arrow ≫ b = 0) → b = 0) :
    ∃ ι : (φ.monotone.functor ⋙ Subobject.representative ⋙ MonoOver.forget F ⋙ Over.forget F) ⟶ (Functor.const J).obj F,
      (∀ j, ι.app j = (φ j).arrow) ∧ Nonempty (IsColimit (Cocone.mk F ι)) := by
  let F' : J ⥤ MonoOver F := φ.monotone.functor ⋙ Subobject.representative
  let E := F' ⋙ MonoOver.forget F ⋙ Over.forget F
  let ι : E ⟶ (Functor.const J).obj F :=
    { app := fun j => (φ j).arrow
      naturality := fun j k h => (MonoOver.w (Subobject.representative.map (φ.monotone.functor.map h))).trans (Category.comp_id _).symm }
  let f : colimit E ⟶ F := colimit.desc E (Cocone.mk F ι)
  have hf : ∀ j, colimit.ι E j ≫ f = (F'.obj j).obj.hom := fun j => colimit.ι_desc _ j
  have hm : Mono f := IsGrothendieckAbelian.mono_of_isColimit_monoOver F' (colimit.isColimit E) f hf
  have he : Epi f := Preadditive.epi_of_cancel_zero f fun {G} b hb => hall G b fun j => by
    have h2 : colimit.ι E j ≫ f ≫ b = 0 := by rw [hb, comp_zero]
    rw [← Category.assoc, hf] at h2
    exact h2
  have : IsIso f := isIso_of_mono_of_epi f
  exact ⟨ι, fun _ => rfl, ⟨(colimit.isColimit E).ofIsoColimit (Cocone.ext (asIso f) fun j => hf j)⟩⟩

theorem filt_union (F : C) (Pr : C → Prop) (hiso : ∀ {A B : C}, (A ≅ B) → Pr A → Pr B)
    (hne : ∃ (A : C) (m : A ⟶ F), Mono m ∧ Pr A)
    (hsup : ∀ {A B : C} (a : A ⟶ F) (b : B ⟶ F), Mono a → Mono b → Pr A → Pr B →
      ∃ (T : C) (m : T ⟶ F) (u : A ⟶ T) (v : B ⟶ T), Mono m ∧ Pr T ∧ u ≫ m = a ∧ v ≫ m = b)
    (hall : ∀ (G : C) (b : F ⟶ G), (∀ (A : C) (m : A ⟶ F), Mono m → Pr A → m ≫ b = 0) → b = 0) :
    ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (E : J ⥤ C) (ι : E ⟶ (Functor.const J).obj F),
      Nonempty (IsColimit (Cocone.mk F ι)) ∧ ∀ j, Pr (E.obj j) ∧ Mono (ι.app j) := by
  let P := {S : Subobject F // Pr (S : C)}
  let e := equivShrink.{0} P
  let _ : Preorder (Shrink.{0} P) := Preorder.lift e.symm
  let φ : Shrink.{0} P →o Subobject F := ⟨fun j => (e.symm j).1, fun a b h => h⟩
  have mkP : ∀ {A : C} (m : A ⟶ F) [Mono m], Pr A → Pr ((Subobject.mk m : Subobject F) : C) :=
    fun m _ h => hiso (Subobject.underlyingIso m).symm h
  have : IsDirected (Shrink.{0} P) (· ≤ ·) := ⟨fun j k => by
    obtain ⟨T, m, u, v, hm, hT, hu, hv⟩ := hsup (e.symm j).1.arrow (e.symm k).1.arrow inferInstance inferInstance
      (e.symm j).2 (e.symm k).2
    refine ⟨e ⟨Subobject.mk m, mkP m hT⟩, ?_, ?_⟩
    · show e.symm j ≤ e.symm (e _)
      rw [Equiv.symm_apply_apply]
      exact Subobject.le_mk_of_comm u hu
    · show e.symm k ≤ e.symm (e _)
      rw [Equiv.symm_apply_apply]
      exact Subobject.le_mk_of_comm v hv⟩
  have : Nonempty (Shrink.{0} P) := by
    obtain ⟨A, m, hm, hA⟩ := hne
    exact ⟨e ⟨Subobject.mk m, mkP m hA⟩⟩
  obtain ⟨ι, hι, hc⟩ := union_of_dir F φ fun G b hb => hall G b fun A m hm hA => by
    obtain ⟨j, hj⟩ := e.symm.surjective ⟨Subobject.mk m, mkP m hA⟩
    have h1 := hb j
    have h2 : φ j = Subobject.mk m := congrArg Subtype.val hj
    rw [h2] at h1
    rw [← Subobject.underlyingIso_arrow m, Category.assoc, h1, comp_zero]
  refine ⟨Shrink.{0} P, inferInstance, inferInstance, _, ι, hc, fun j => ⟨(e.symm j).2, ?_⟩⟩
  rw [hι]
  exact (Subobject.representative.obj (φ j)).property
end abstract

section free
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

def ev (U : X.Etale) : Sh Λ X ⥤ ModuleCat.{0} Λ := sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)
instance (U : X.Etale) : PreservesLimitsOfSize.{0,0} (ev (Λ := Λ) U) := by unfold ev; infer_instance
instance (U : X.Etale) : (ev (Λ := Λ) U).IsRightAdjoint := special_adjoint_functor_theorem_grothendieckAbelian _

theorem exists_free (U : X.Etale) : ∃ (P : Sh Λ X) (e : P.obj.obj (op U)), ∀ (F : Sh Λ X) (s : F.obj.obj (op U)),
    ∃ σ : P ⟶ F, σ.hom.app (op U) e = s ∧ ∀ τ : P ⟶ F, τ.hom.app (op U) e = s → τ = σ := by
  let adj := Adjunction.ofIsRightAdjoint (ev (Λ := Λ) U)
  have key : ∀ (F : Sh Λ X) (τ : (ev U).leftAdjoint.obj (ModuleCat.of Λ Λ) ⟶ F),
      (adj.homEquiv _ _ τ).hom (1 : Λ) = τ.hom.app (op U) ((adj.unit.app (ModuleCat.of Λ Λ)).hom (1 : Λ)) := by
    intro F τ
    rw [Adjunction.homEquiv_unit]
    rfl
  refine ⟨(ev U).leftAdjoint.obj (ModuleCat.of Λ Λ), (adj.unit.app (ModuleCat.of Λ Λ)).hom (1 : Λ), fun F s => ?_⟩
  let l : ModuleCat.of Λ Λ ⟶ (ev U).obj F := ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ s)
  have hl : l.hom (1 : Λ) = s := one_smul Λ s
  refine ⟨(adj.homEquiv _ _).symm l, ?_, fun τ hτ => ?_⟩
  · rw [← key, Equiv.apply_symm_apply, hl]
  · apply (adj.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    rw [key, hτ, hl]

theorem sub_of_sec (F : Sh Λ X) (U : X.Etale) [hU : CompactSpace U.left] (s : F.obj.obj (op U)) :
    ∃ (A : Sh Λ X) (m : A ⟶ F) (t : A.obj.obj (op U)), Mono m ∧ Cons A ∧ m.hom.app (op U) t = s := by
  obtain ⟨P, e, hP⟩ := exists_free (Λ := Λ) U
  obtain ⟨σ, hσ, -⟩ := hP F s
  have hPc : Cons P := ⟨U, hU, e, fun G a ha => by
    obtain ⟨z, -, hz⟩ := hP G 0
    rw [hz a ha, hz 0 rfl]⟩
  obtain ⟨I, q, m, hq, hm, rfl⟩ := exists_fac σ
  exact ⟨I, m, q.hom.app (op U) e, hm, cons_quot q hPc, hσ⟩

lemma aff_cov (V : X.Etale) : ∃ (W : V.left → X.Etale) (c : ∀ p, W p ⟶ V), (∀ p, IsAffine (W p).left) ∧
    ∀ p, p ∈ Set.range (c p).left := by
  have h : ∀ p : V.left, ∃ (W : X.Etale) (c : W ⟶ V), IsAffine W.left ∧ p ∈ Set.range c.left := by
    intro p
    obtain ⟨R, f, hf, ⟨z, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (x := p) (U := ⊤) trivial
    exact ⟨Scheme.Etale.mk (f ≫ eh V), etaleHomMk f rfl, inferInstanceAs (IsAffine (Spec R)), z, rfl⟩
  choose W c hW hc using h
  exact ⟨W, c, hW, hc⟩

lemma hom_zero {F G : Sh Λ X} (b : F ⟶ G) (h : ∀ (V : X.Etale) (x : F.obj.obj (op V)), b.hom.app (op V) x = 0) : b = 0 :=
  Sheaf.hom_ext (NatTrans.ext (funext fun V => ModuleCat.hom_ext (LinearMap.ext fun x => h V.unop x)))

lemma cons_two (F : Sh Λ X) (U V : X.Etale) (hU : CompactSpace U.left) (hV : CompactSpace V.left)
    (s : F.obj.obj (op U)) (t : F.obj.obj (op V))
    (h : ∀ (G : Sh Λ X) (a : F ⟶ G), a.hom.app (op U) s = 0 → a.hom.app (op V) t = 0 → a = 0) : Cons F := by
  let T : Option Unit → X.Etale := fun o => o.elim U fun _ => V
  refine cons_of_fam T F (fun o => ?_) (fun o => match o with | none => s | some _ => t) fun G a ha => h G a (ha none) (ha (some ()))
  cases o <;> first | exact hU | exact hV

theorem union (F : Sh Λ X) : ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (E : J ⥤ Sh Λ X)
    (ι : E ⟶ (Functor.const J).obj F), Nonempty (IsColimit (Cocone.mk F ι)) ∧ ∀ j, Cons (E.obj j) ∧ Mono (ι.app j) := by
  refine filt_union F Cons (fun e h => cons_quot e.hom h) ⟨0, 0, ⟨fun g h _ => (isZero_zero _).eq_of_tgt g h⟩, ?_⟩ ?_ ?_
  · exact cons_of_fam (fun e : Empty => e.elim) _ (fun e => e.elim) (fun e => e.elim) fun G a _ => (isZero_zero _).eq_of_src _ _
  · rintro A B a b ha hb ⟨U, hU, s, hs⟩ ⟨V, hV, t, ht⟩
    obtain ⟨I, q, m, hq, hm, hqm⟩ := exists_fac (coprod.desc a b)
    have hc : Cons (A ⨿ B) := cons_two _ U V hU hV ((coprod.inl : A ⟶ A ⨿ B).hom.app (op U) s)
      ((coprod.inr : B ⟶ A ⨿ B).hom.app (op V) t) fun G c h1 h2 => by
        have e1 : (coprod.inl : A ⟶ A ⨿ B) ≫ c = 0 := hs G _ h1
        have e2 : (coprod.inr : B ⟶ A ⨿ B) ≫ c = 0 := ht G _ h2
        exact coprod.hom_ext (e1.trans comp_zero.symm) (e2.trans comp_zero.symm)
    exact ⟨I, m, coprod.inl ≫ q, coprod.inr ≫ q, hm, cons_quot q hc, by rw [Category.assoc, hqm, coprod.inl_desc],
      by rw [Category.assoc, hqm, coprod.inr_desc]⟩
  · intro G b hb
    refine hom_zero b fun V x => ?_
    obtain ⟨W, c, hW, hc⟩ := aff_cov V
    refine ext_cov G c (fun p => ⟨p, hc p⟩) fun p => ?_
    rw [map_zero, ← nat_app]
    obtain ⟨A, m, t, hm, hA, ht⟩ := sub_of_sec F (W p) (F.obj.map (c p).op x)
    rw [← ht]
    exact congrArg (fun z : A ⟶ G => z.hom.app (op (W p)) t) (hb A m hm hA) |>.trans (by rfl)
end free
end DirectedSubsheafUnion
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace SectionsColimit
open FiniteEtaleCoverSections ConstructiblePullback DirectedSubsheafUnion
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

theorem sec_colim {V : SmallScheme₂} {J : Type} [SmallCategory J] [IsFiltered J] (K : J ⥤ Sh Λ V) (c : Cocone K) (hc : IsColimit c)
    (W : V.Etale) [IsQuasiCompactSeparated W.left] (t : c.pt.obj.obj (op W)) :
    ∃ (j : J) (y : (K.obj j).obj.obj (op W)), (c.ι.app j).hom.app (op W) y = t := by
  have := (etalePullbackPushAdj Λ (eh W)).leftAdjoint_preservesColimits.{0,0}
  have hc' : IsColimit ((pb Λ (eh W)).mapCocone c) := isColimitOfPreserves _ hc
  obtain ⟨j, y, hy⟩ := colim_surj (K ⋙ pb Λ (eh W)) ((pb Λ (eh W)).mapCocone c) hc' 0
    ((h0Equiv _).symm (sigEquiv3b Λ c.pt W t))
  refine ⟨j, (sigEquiv3b Λ (K.obj j) W).symm (h0Equiv _ y), ?_⟩
  apply (sigEquiv3b Λ c.pt W).injective
  have hy' : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ W.left).map ((pb Λ (eh W)).map (c.ι.app j)))).act
      (show EtaleHypercohomology ((singleTerm₂ Λ W.left).obj ((pb Λ (eh W)).obj (K.obj j))) 0 from y) 0 =
      (h0Equiv ((pb Λ (eh W)).obj c.pt)).symm (sigEquiv3b Λ c.pt W t) := hy
  have h1 := congrArg (h0Equiv ((pb Λ (eh W)).obj c.pt)) hy'
  rw [h0Equiv_map, LinearEquiv.apply_symm_apply] at h1
  rw [← h1, sigEquiv3b_apply]
  have h2 := ConcreteCategory.congr_hom (sectionsToPullbackGlobal_naturality (c.ι.app j) W) ((sigEquiv3b Λ (K.obj j) W).symm (h0Equiv _ y))
  refine h2.trans ?_
  have h3 : (sectionsToPullbackGlobal Λ (K.obj j) W).hom ((sigEquiv3b Λ (K.obj j) W).symm (h0Equiv _ y)) = h0Equiv _ y := by
    rw [← sigEquiv3b_apply, LinearEquiv.apply_symm_apply]
    rfl
  exact congrArg _ h3

theorem cover (E : Sh Λ X) (ι : Type) [Finite ι] (P : ι → SmallScheme₂) (g : ∀ i, P i ⟶ X) (h : ∀ i, Cons ((pb Λ (g i)).obj E)) :
    ∃ (G : Sh Λ X) (m : G ⟶ E), Cons G ∧ Mono m ∧ ∀ i, IsIso ((pb Λ (g i)).map m) := by
  classical
  obtain ⟨J, _, _, K, α, ⟨hc⟩, hK⟩ := DirectedSubsheafUnion.union E
  have key : ∀ i, ∃ (W : (P i).Etale) (t : ((pb Λ (g i)).obj E).obj.obj (op W)) (j : J)
      (y : ((pb Λ (g i)).obj (K.obj j)).obj.obj (op W)),
      (∀ (G : Sh Λ (P i)) (a : (pb Λ (g i)).obj E ⟶ G), a.hom.app (op W) t = 0 → a = 0) ∧
      ((pb Λ (g i)).map (α.app j)).hom.app (op W) y = t := by
    intro i
    obtain ⟨W, hW, t, ht⟩ := affine_of_cons _ (h i)
    have := (etalePullbackPushAdj Λ (g i)).leftAdjoint_preservesColimits.{0,0}
    have hq : IsQuasiCompactSeparated W.left := IsQuasiCompactSeparated.of_isAffine
    obtain ⟨j, y, hy⟩ := sec_colim (K ⋙ pb Λ (g i)) ((pb Λ (g i)).mapCocone (Cocone.mk E α)) (isColimitOfPreserves _ hc) W t
    exact ⟨W, t, j, y, ht, hy⟩
  choose W t j y gen hy using key
  cases nonempty_fintype ι
  let O : Finset J := Finset.univ.image j
  let k := IsFiltered.sup O ∅
  let u : ∀ i, j i ⟶ k := fun i => IsFiltered.toSup O ∅ (by simp [O])
  refine ⟨K.obj k, α.app k, (hK k).1, (hK k).2, fun i => ?_⟩
  have hm := (hK k).2
  have hmono : Mono ((pb Λ (g i)).map (α.app k)) := (pb Λ (g i)).map_mono _
  have hN : α.app (j i) = K.map (u i) ≫ α.app k := by simp
  have hepi : Epi ((pb Λ (g i)).map (α.app k)) := Preadditive.epi_of_cancel_zero _ fun {H} b hb => gen i H b (by
    rw [← hy i, hN, Functor.map_comp]
    exact congrArg (fun z => z.hom.app (op (W i)) (((pb Λ (g i)).map (K.map (u i))).hom.app (op (W i)) (y i))) hb)
  exact isIso_of_mono_of_epi _
end SectionsColimit
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace A2
open FiniteEtaleCoverSections ConstructiblePullback DirectedSubsheafUnion SectionsColimit
section
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

lemma alpha_nat {T : SmallScheme₂} (u : T ⟶ X) {F G : Sh Λ X} (b : F ⟶ G) :
    (hpMap ((singleTerm₂ Λ X).map b) u).comp (alpha3b Λ u F) (𝟙 T) 0 =
      (alpha3b Λ u G).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ T).map ((pb Λ u).map b))) (𝟙 T) 0 := by
  apply (((DerivedArrowOver.ofSh_isCartesianOfDegree (𝟙 ((pb Λ u).obj F))).2 inferInstance).bij (𝟙 T) u (Category.id_comp u) 0 0 rfl _).1
  simp only
  rw [DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (hpMap ((singleTerm₂ Λ X).map b) u) (alpha3b Λ u F) (DerivedArrowOver.ofSh _)
      (Category.comp_id _) (Category.id_comp u) (Category.id_comp u) (by omega) (by omega) (by omega), alpha3b_spec, hpMap_comp_cart,
    DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (alpha3b Λ u G) (DerivedArrowOver.ofD₀ _) (DerivedArrowOver.ofSh _)
      (Category.comp_id _) (Category.id_comp u) (Category.id_comp u) (by omega) (by omega) (by omega), ofSh_id_comp_naturality,
    ← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (alpha3b Λ u G) (DerivedArrowOver.ofSh _) (DerivedArrowOver.ofD₀ _)
      (Category.id_comp u) (Category.comp_id u) (Category.comp_id u) (by omega) (by omega) (by omega), alpha3b_spec]

lemma etSec_nat {F G : Sh Λ X} (b : F ⟶ G) (U : X.Etale) (c : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj F) (eh U) 0) :
    etSec G U ((hpMap ((singleTerm₂ Λ X).map b) (eh U)).act c 0) = b.hom.app (op U) (etSec F U c) := by
  obtain ⟨d, rfl⟩ := etSec_surj3b F U c
  rw [DerivedArrowOver.act_act (a := 0) (b := 0) (d := 0) _ (alpha3b Λ (eh U) F) d (Category.comp_id _) (by omega) (by omega) (by omega),
    alpha_nat,
    ← DerivedArrowOver.act_act (a := 0) (b := 0) (d := 0) (alpha3b Λ (eh U) G) _ d (Category.comp_id _) (by omega) (by omega) (by omega),
    etSec_act, etSec_act, h0Equiv_map]
  apply (sigEquiv3b Λ G U).injective
  rw [LinearEquiv.apply_symm_apply]
  obtain ⟨g, hg⟩ := (sigEquiv3b Λ F U).surjective (h0Equiv _ d)
  rw [← hg, LinearEquiv.symm_apply_apply, sigEquiv3b_apply, sigEquiv3b_apply]
  exact (ConcreteCategory.congr_hom (sectionsToPullbackGlobal_naturality b U) g).symm

lemma isEtaleShriek_bijective {h : Y ⟶ X} {B : D Λ Y} {L : D Λ X} {η : B ⟶ (derivedEtalePullback Λ h).obj L} (hη : IsEtaleShriek η) (M : D Λ X) :
    Function.Bijective fun a : L ⟶ M => η ≫ (derivedEtalePullback Λ h).map a := by
  have h0 := hη 0 M
  have e : ((ShiftedHom.homEquiv (0 : ℤ) rfl).symm ∘ fun a : ShiftedHom L M 0 =>
      (ShiftedHom.mk₀ 0 rfl η).comp (a.map (derivedEtalePullback Λ h)) (add_zero 0)) ∘ (ShiftedHom.homEquiv (0 : ℤ) rfl) =
      fun a : L ⟶ M => η ≫ (derivedEtalePullback Λ h).map a := by
    funext a
    apply (ShiftedHom.homEquiv (0 : ℤ) rfl).injective
    simp only [Function.comp, Equiv.apply_symm_apply]
    show (ShiftedHom.mk₀ 0 rfl η).comp ((ShiftedHom.mk₀ (0 : ℤ) rfl a).map (derivedEtalePullback Λ h)) (add_zero 0) =
      ShiftedHom.mk₀ (0 : ℤ) rfl (η ≫ (derivedEtalePullback Λ h).map a)
    rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀ _ _ _ rfl rfl]
  rw [← e]
  exact (((ShiftedHom.homEquiv (0 : ℤ) rfl).symm.bijective.comp h0).comp (ShiftedHom.homEquiv (0 : ℤ) rfl).bijective)

lemma ofD₀_bij {K L : D Λ X} : Function.Bijective (DerivedArrowOver.ofD₀ : (L ⟶ K) → DerivedArrowOver (𝟙 X) 0 K L) :=
  (DerivedArrowOver.ofDEquiv K L 0).bijective.comp (ShiftedHom.homEquiv (0 : ℤ) rfl).bijective

lemma act_ofD₀ {K R : D Λ X} (q : K ⟶ R) {T : SmallScheme₂} (a : T ⟶ X) (x : done Λ T ⟶ (derivedEtalePullback Λ a).obj K) :
    (hpMap q a).act (DerivedArrowOver.ofD₀ x) 0 = DerivedArrowOver.ofD₀ (x ≫ (derivedEtalePullback Λ a).map q) := by
  rw [DerivedArrowOver.act_id_map _ _ (by simp)]
  exact DerivedArrowOver.ofD₀_comp _ _

theorem etaleShriek_existsUnique_hom_of_section (V : X.Etale) {L : Sh Λ X} {η : done Λ V.left ⟶ (derivedEtalePullback Λ (eh V)).obj ((singleTerm₂ Λ X).obj L)} (hη : IsEtaleShriek η)
    (G : Sh Λ X) (z : G.obj.obj (op V)) :
    ∃ q : L ⟶ G, q.hom.app (op V) (etSec L V (DerivedArrowOver.ofD₀ η)) = z ∧
      ∀ q' : L ⟶ G, q'.hom.app (op V) (etSec L V (DerivedArrowOver.ofD₀ η)) = z → q' = q := by
  have e1 : ∀ q : L ⟶ G, q.hom.app (op V) (etSec L V (DerivedArrowOver.ofD₀ η)) =
      etSec G V (DerivedArrowOver.ofD₀ (η ≫ (derivedEtalePullback Λ (eh V)).map ((singleTerm₂ Λ X).map q))) := fun q => by
    rw [← etSec_nat, act_ofD₀]
  obtain ⟨x, hx⟩ := ofD₀_bij.2 ((etSec G V).symm z)
  obtain ⟨a, ha⟩ := (isEtaleShriek_bijective hη _).2 x
  obtain ⟨q, rfl⟩ := (singleTerm₂ Λ X).map_surjective a
  simp only at ha
  refine ⟨q, ?_, fun q' hq' => ?_⟩
  · rw [e1, ha, hx, LinearEquiv.apply_symm_apply]
  · apply (singleTerm₂ Λ X).map_injective
    apply (isEtaleShriek_bijective hη _).1
    apply ofD₀_bij.1
    apply (etSec G V).injective
    simp only
    rw [← e1, hq', ha, hx, LinearEquiv.apply_symm_apply]

theorem gen (F : Sh Λ X) (hF : Cons F) : ∃ (U : SmallScheme₂) (_ : IsAffine U) (u : U ⟶ X) (_ : Etale u) (L : Sh Λ X)
    (η : done Λ U ⟶ (derivedEtalePullback Λ u).obj ((singleTerm₂ Λ X).obj L)) (q : L ⟶ F), IsEtaleShriek η ∧ Cons L ∧ Epi q := by
  obtain ⟨V, hV, s, hs⟩ := affine_of_cons F hF
  obtain ⟨L', η', hη', hge, hle⟩ := exists_isEtaleShriek_of_etale (eh V) (done Λ V.left)
  have : L'.IsGE 0 := hge 0 inferInstance
  have : L'.IsLE 0 := hle 0 inferInstance
  obtain ⟨L, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE L' 0
  let η : done Λ V.left ⟶ (derivedEtalePullback Λ (eh V)).obj ((singleTerm₂ Λ X).obj L) := η' ≫ (derivedEtalePullback Λ (eh V)).map e.hom
  have hη : IsEtaleShriek η := isEtaleShriek_of_c3 hη' η (ShiftedHom.mk₀ 0 rfl e.hom)
    (by rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀ _ _ _ rfl rfl]) ((DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance)
  obtain ⟨q, hq, -⟩ := etaleShriek_existsUnique_hom_of_section V hη F s
  have hc : CompactSpace V.left := inferInstance
  refine ⟨V.left, hV, eh V, inferInstance, L, η, q, hη, ⟨V, hc, etSec L V (DerivedArrowOver.ofD₀ η), fun G a ha => ?_⟩,
    Preadditive.epi_of_cancel_zero _ fun {G} b hb => hs G b ?_⟩
  · obtain ⟨z, -, hz⟩ := etaleShriek_existsUnique_hom_of_section V hη G 0
    rw [hz a ha, hz 0 rfl]
  · rw [← hq]
    exact congrArg (fun z : L ⟶ G => z.hom.app (op V) (etSec L V (DerivedArrowOver.ofD₀ η))) hb
end
end A2
variable (Λ : Type) [Field Λ]
theorem fam : StFam Λ := ⟨fun _ F _ _ U hU s h => FiniteEtaleCoverSections.cons_of_fam U F hU s h, fun _ F hF => FiniteEtaleCoverSections.affine_of_cons F hF⟩
theorem basic : StBasic Λ := ⟨fun _ _ _ a _ h => FiniteEtaleCoverSections.cons_quot a h, fun _ S h1 h2 h3 h4 => FiniteEtaleCoverSections.cons_ext S h1 h2 h3 h4,
  fun _ _ f _ G h => ConstructiblePullback.constructible_pullback_of_quasiCompact f G h, fun X _ M _ => ConstructiblePullback.cons_cst X M,
  fun _ F ι _ V g _ h hv => ConstructiblePullback.cons_loc F ι V g h hv⟩
theorem union : StUnion Λ := fun _ F => DirectedSubsheafUnion.union F
theorem cover : StCover Λ := fun _ E ι _ P g h => SectionsColimit.cover E ι P g h
theorem gen : StGen Λ := fun _ F h => A2.gen F h
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace InverseSystemComplexes
variable {Λ : Type} [Field Λ]
structure IsCofilteredSystemWithCone {I : Type} [SmallCategory I] {X : SmallScheme₂} {W : I → SmallScheme₂} {P : SmallScheme₂} (g : ∀ i, W i ⟶ X) (gP : P ⟶ X)
    (K : ∀ i, D Λ (W i)) (KP : D Λ P) (f : ∀ l k : I, (l ⟶ k) → (W l ⟶ W k)) (π : ∀ i, P ⟶ W i)
    (t : ∀ (l k : I) (a : l ⟶ k), DerivedArrowOver (f l k a) 0 (K l) (K k)) (τ : ∀ i, DerivedArrowOver (π i) 0 KP (K i)) (lo : ℤ) : Prop where
  hf : ∀ {l k : I} (a : l ⟶ k), f l k a ≫ g k = g l
  hπ : ∀ i, π i ≫ g i = gP
  ff : ∀ {m l k : I} (b : m ⟶ l) (a : l ⟶ k), f m l b ≫ f l k a = f m k (b ≫ a)
  πf : ∀ {l k : I} (a : l ⟶ k), π l ≫ f l k a = π k
  tt : ∀ {m l k : I} (b : m ⟶ l) (a : l ⟶ k), (t m l b).comp (t l k a) (f m k (b ≫ a)) 0 (ff b a) (zero_add 0) = t m k (b ≫ a)
  τt : ∀ {l k : I} (a : l ⟶ k), (τ l).comp (t l k a) (π k) 0 (πf a) (zero_add 0) = τ k
  ge : ∀ i, (K i).IsGE lo
  geP : KP.IsGE lo
namespace IsCofilteredSystemWithCone
variable {I : Type} [SmallCategory I] {X : SmallScheme₂} {W : I → SmallScheme₂} {P : SmallScheme₂} {g : ∀ i, W i ⟶ X} {gP : P ⟶ X}
  {K : ∀ i, D Λ (W i)} {KP : D Λ P} {f : ∀ l k : I, (l ⟶ k) → (W l ⟶ W k)} {π : ∀ i, P ⟶ W i}
  {t : ∀ (l k : I) (a : l ⟶ k), DerivedArrowOver (f l k a) 0 (K l) (K k)} {τ : ∀ i, DerivedArrowOver (π i) 0 KP (K i)} {lo : ℤ}
  (A : IsCofilteredSystemWithCone g gP K KP f π t τ lo)
def H (B : D Λ X) (n : ℤ) : AbelianSystemCocone I where
  obj i := DerivedArrowOver (g i) n (K i) B
  pt := DerivedArrowOver gP n KP B
  map {l k} a := AddMonoidHom.mk' (fun y => (t _ _ a).comp y (g l) n (A.hf a) (zero_add n))
    (fun x y => DerivedArrowOver.comp_add _ _ _ _ _)
  ι k := AddMonoidHom.mk' (fun y => (τ k).comp y gP n (A.hπ k) (zero_add n))
    (fun x y => DerivedArrowOver.comp_add _ _ _ _ _)
  map_map {m l k} b a y := by
    show (t _ _ b).comp ((t _ _ a).comp y (g l) n (A.hf a) (zero_add n)) (g m) n (A.hf b) (zero_add n) =
      (t _ _ (b ≫ a)).comp y (g m) n (A.hf _) (zero_add n)
    rw [← A.tt b a, DerivedArrowOver.comp_assoc (t _ _ b) (t _ _ a) y (A.ff b a) (A.hf a) (A.hf _) (zero_add 0) (zero_add n) (zero_add n)]
  ι_map {l k} a y := by
    show (τ l).comp ((t _ _ a).comp y (g l) n (A.hf a) (zero_add n)) gP n (A.hπ l) (zero_add n) =
      (τ k).comp y gP n (A.hπ k) (zero_add n)
    rw [← A.τt a, DerivedArrowOver.comp_assoc (τ l) (t _ _ a) y (A.πf a) (A.hf a) (A.hπ k) (zero_add 0) (zero_add n) (zero_add n)]
def hm {B₁ B₂ : D Λ X} {m n k : ℤ} (φ : DerivedArrowOver (𝟙 X) m B₁ B₂) (h : n + m = k) : AbelianSystemCocone.Hom (A.H B₁ n) (A.H B₂ k) where
  f i := AddMonoidHom.mk' (fun y : DerivedArrowOver (g i) n (K i) B₁ => y.comp φ (g i) k (Category.comp_id _) h)
    (fun x y => DerivedArrowOver.add_comp _ _ _ _ _)
  p := AddMonoidHom.mk' (fun y : DerivedArrowOver gP n KP B₁ => y.comp φ gP k (Category.comp_id _) h)
    (fun x y => DerivedArrowOver.add_comp _ _ _ _ _)
  nat {l k'} a y := DerivedArrowOver.comp_assoc (t _ _ a) y φ (A.hf a) (Category.comp_id _) (Category.comp_id _)
    (zero_add n) h h |>.symm
  natι k' y := DerivedArrowOver.comp_assoc (τ k') y φ (A.hπ k') (Category.comp_id _) (Category.comp_id _)
    (zero_add n) h h |>.symm
theorem ex {B₁ B₂ B₃ : D Λ X} {m m' n k l : ℤ} (φ : DerivedArrowOver (𝟙 X) m B₁ B₂) (ψ : DerivedArrowOver (𝟙 X) m' B₂ B₃) (h₁ : n + m = k)
    (h₂ : k + m' = l) (hz : φ.comp ψ (𝟙 X) (m + m') (Category.comp_id _) rfl = 0)
    (hx : ∀ {W : SmallScheme₂} (e : W ⟶ X) (J : D Λ W) (x : DerivedArrowOver e k J B₂), x.comp ψ e l (Category.comp_id _) h₂ = 0 →
      ∃ y : DerivedArrowOver e n J B₁, y.comp φ e k (Category.comp_id _) h₁ = x) : AbelianSystemCocone.SystemExact (A.hm φ h₁) (A.hm ψ h₂) := by
  have key : ∀ {W : SmallScheme₂} (e : W ⟶ X) (J : D Λ W) (x : DerivedArrowOver e n J B₁),
      (x.comp φ e k (Category.comp_id _) h₁).comp ψ e l (Category.comp_id _) h₂ = 0 := by
    intro W e J x
    rw [DerivedArrowOver.comp_assoc x φ ψ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) h₁ rfl (by omega), hz,
      DerivedArrowOver.comp_zero]
  refine ⟨fun i y => ⟨fun h => hx _ _ y h, ?_⟩, fun y => ⟨fun h => hx _ _ y h, ?_⟩⟩
  · rintro ⟨x, rfl⟩; exact key _ _ x
  · rintro ⟨x, rfl⟩; exact key _ _ x
theorem surj_iff_and_inj_iff_of_isCartesianOfDegree {B₁ B₂ : D Λ X} {m n k : ℤ} (φ : DerivedArrowOver (𝟙 X) m B₁ B₂) (hφ : φ.IsCartesianOfDegree) (h : n + m = k) :
    ((A.H B₁ n).Surj ↔ (A.H B₂ k).Surj) ∧ ((A.H B₁ n).Inj ↔ (A.H B₂ k).Inj) :=
  AbelianSystemCocone.Hom.iff (A.hm φ h) (fun i => hφ.bij _ _ (Category.comp_id _) n k h _) (hφ.bij _ _ (Category.comp_id _) n k h _)
section tri
variable {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃)
include T
theorem triangle_hom_exact_middle (n : ℤ) : AbelianSystemCocone.SystemExact (A.hm T.b (add_zero n)) (A.hm T.a (add_zero n)) :=
  A.ex _ _ _ _ (by simpa using T.b_a) (fun e J x h => T.hom_pullback_exact_two e n J x h)
theorem ex_ac (n : ℤ) : AbelianSystemCocone.SystemExact (A.hm T.a (add_zero n)) (A.hm T.c (rfl : n + 1 = n + 1)) :=
  A.ex _ _ _ _ (by simpa using T.a_c) (fun e J x h => T.hom_pullback_exact_one e n _ rfl J x h)
theorem triangle_hom_exact_third (n : ℤ) : AbelianSystemCocone.SystemExact (A.hm T.c (rfl : n + 1 = n + 1)) (A.hm T.b (add_zero (n + 1))) :=
  A.ex _ _ _ _ (by simpa using T.c_b) (fun e J x h => T.triangle_coexact_third e n _ rfl J x h)
variable [IsCofiltered I]
theorem tri_inj₂ (n : ℤ) (s : (A.H K₁ n).Surj) (i₁ : (A.H K₃ (n + 1)).Inj) (i₂ : (A.H K₁ (n + 1)).Inj) :
    (A.H K₂ (n + 1)).Inj := AbelianSystemCocone.four_inj (A.triangle_hom_exact_third T n) (A.triangle_hom_exact_middle T (n + 1)) s i₁ i₂
theorem tri_surj₂ (n : ℤ) (s₁ : (A.H K₃ n).Surj) (s₂ : (A.H K₁ n).Surj) (i : (A.H K₃ (n + 1)).Inj) :
    (A.H K₂ n).Surj := AbelianSystemCocone.four_surj (A.triangle_hom_exact_middle T n) (A.ex_ac T n) s₁ s₂ i
theorem tri_inj₃ (n : ℤ) (s : (A.H K₂ n).Surj) (i₁ : (A.H K₁ n).Inj) (i₂ : (A.H K₂ (n + 1)).Inj) :
    (A.H K₃ (n + 1)).Inj := AbelianSystemCocone.four_inj (A.ex_ac T n) (A.triangle_hom_exact_third T n) s i₁ i₂
theorem tri_surj₃ (n : ℤ) (s₁ : (A.H K₁ n).Surj) (s₂ : (A.H K₂ (n + 1)).Surj) (i : (A.H K₁ (n + 1)).Inj) :
    (A.H K₃ (n + 1)).Surj := AbelianSystemCocone.four_surj (A.triangle_hom_exact_third T n) (A.triangle_hom_exact_middle T (n + 1)) s₁ s₂ i
theorem tri_inj₁ (n : ℤ) (s : (A.H K₃ n).Surj) (i₁ : (A.H K₂ n).Inj) (i₂ : (A.H K₃ (n + 1)).Inj) :
    (A.H K₁ n).Inj := AbelianSystemCocone.four_inj (A.triangle_hom_exact_middle T n) (A.ex_ac T n) s i₁ i₂
theorem tri_surj₁ (n : ℤ) (s₁ : (A.H K₂ n).Surj) (s₂ : (A.H K₃ (n + 1)).Surj) (i : (A.H K₂ (n + 1)).Inj) :
    (A.H K₁ n).Surj := AbelianSystemCocone.four_surj (A.ex_ac T n) (A.triangle_hom_exact_third T n) s₁ s₂ i
end tri
def G (B : D Λ X) : Prop := ∀ n, (A.H B n).Surj ∧ (A.H B n).Inj
section main
variable [IsCofiltered I]
theorem low (F : Sh Λ X) (n : ℤ) (h : n < lo) :
    (A.H ((singleTerm₂ Λ X).obj F) n).Surj ∧ (A.H ((singleTerm₂ Λ X).obj F) n).Inj := by
  have := A.ge
  have := A.geP
  have s₁ : Subsingleton (A.H ((singleTerm₂ Λ X).obj F) n).pt :=
    ⟨fun x y => (DerivedArrowOver.eq_zero_of_le (K := KP) x lo 0 (by omega)).trans (DerivedArrowOver.eq_zero_of_le y lo 0 (by omega)).symm⟩
  have s₂ : ∀ i, Subsingleton ((A.H ((singleTerm₂ Λ X).obj F) n).obj i) := fun i =>
    ⟨fun x y => (DerivedArrowOver.eq_zero_of_le (K := K i) x lo 0 (by omega)).trans (DerivedArrowOver.eq_zero_of_le y lo 0 (by omega)).symm⟩
  exact ⟨AbelianSystemCocone.surj_of_subsingleton, AbelianSystemCocone.inj_of_subsingleton⟩
variable [IsQuasiCompactSeparated X] [IsNoetherian X]
def Gen : Prop := ∀ (U : SmallScheme₂) [IsAffine U] (u : U ⟶ X) [Etale u] (L : Sh Λ X)
  (η : done Λ U ⟶ (derivedEtalePullback Λ u).obj ((singleTerm₂ Λ X).obj L)), IsEtaleShriek η → A.G ((singleTerm₂ Λ X).obj L)
theorem pres (hG : StGen Λ) (hN : ConstructibleIffNoetherian Λ) (gen : A.Gen) (F : Sh Λ X) (hF : Cons F) :
    ∃ (N L : Sh Λ X) (_ : Tri ((singleTerm₂ Λ X).obj N) ((singleTerm₂ Λ X).obj L) ((singleTerm₂ Λ X).obj F)), Cons N ∧ A.G ((singleTerm₂ Λ X).obj L) := by
  obtain ⟨U, _, u, _, L, η, q, hη, hL, _⟩ := hG F hF
  have hS : (ShortComplex.mk (kernel.ι q) q (kernel.condition q)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel q) }
  have := (hN L).1 hL
  have : IsNoetherianObject (kernel q) := isNoetherianObject_of_mono (kernel.ι q)
  exact ⟨kernel q, L, Tri.ofSES hS, (hN _).2 this, gen U u L η hη⟩
theorem sheaf_case (hG : StGen Λ) (hN : ConstructibleIffNoetherian Λ) (gen : A.Gen) (d : ℕ) : ∀ n : ℤ, n < lo + d → ∀ F : Sh Λ X, Cons F →
    (A.H ((singleTerm₂ Λ X).obj F) n).Surj ∧ (A.H ((singleTerm₂ Λ X).obj F) n).Inj := by
  induction d with
  | zero => intro n h F _; exact A.low F n (by simpa using h)
  | succ d ih =>
    intro n h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : m < lo + d := by push_cast at h; omega
    have hI : ∀ F : Sh Λ X, Cons F → (A.H ((singleTerm₂ Λ X).obj F) (m + 1)).Inj := by
      intro F hF
      obtain ⟨N, L, T, hNc, hL⟩ := A.pres hG hN gen F hF
      exact A.tri_inj₃ T m (hL m).1 (ih m hm N hNc).2 (hL _).2
    intro F hF
    refine ⟨?_, hI F hF⟩
    obtain ⟨N, L, T, hNc, hL⟩ := A.pres hG hN gen F hF
    exact A.tri_surj₃ T m (ih m hm N hNc).1 (hL _).1 (hI N hNc)
theorem main (hG : StGen Λ) (hN : ConstructibleIffNoetherian Λ) (hC : ConstructibleComplexCalculus Λ) (gen : A.Gen) (B : D Λ X) (hB : IsConstructibleComplex B) : A.G B := by
  refine hC.dev A.G (fun K L n a ha => ⟨fun h k => ?_, fun h k => ?_⟩) (fun _ _ _ T _ _ P₁ P₃ n => ⟨?_, ?_⟩) (fun F hF n => ?_) B hB
  · have e := A.surj_iff_and_inj_iff_of_isCartesianOfDegree a ha (show (k - n) + n = k by omega)
    exact ⟨e.1.1 (h _).1, e.2.1 (h _).2⟩
  · have e := A.surj_iff_and_inj_iff_of_isCartesianOfDegree a ha (rfl : k + n = k + n)
    exact ⟨e.1.2 (h _).1, e.2.2 (h _).2⟩
  · exact A.tri_surj₂ T n (P₃ n).1 (P₁ n).1 (P₃ _).2
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact A.tri_inj₂ T m (P₁ m).1 (P₃ _).2 (P₁ _).2
  · exact A.sheaf_case hG hN gen (n - lo + 1).toNat n (by omega) F hF
end main
end IsCofilteredSystemWithCone
end InverseSystemComplexes
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
open InverseSystemComplexes
variable {Λ : Type} [Field Λ]
namespace SystemCartesianMaps
section
variable {X U W W₁ W₂ V₁ V₂ : SmallScheme₂}
def compCartesianAddHom (u : U ⟶ X) (L : D Λ X) {q : W ⟶ U} {h : W ⟶ X} (e : q ≫ u = h) (K : D Λ W) (n : ℤ) :
    DerivedArrowOver q n K ((derivedEtalePullback Λ u).obj L) →+ DerivedArrowOver h n K L :=
  AddMonoidHom.mk' (fun y => y.comp (DerivedArrowOver.cartesianArrow u L) h n e (add_zero n)) (fun _ _ => DerivedArrowOver.add_comp _ _ _ _ _)
theorem compCartesianAddHom_bij (u : U ⟶ X) (L : D Λ X) {q : W ⟶ U} {h : W ⟶ X} (e : q ≫ u = h) (K : D Λ W) (n : ℤ) :
    Function.Bijective (compCartesianAddHom u L e K n) := (DerivedArrowOver.cart_isCartesianOfDegree u L).bij q h e n n (add_zero n) K
def split (u : U ⟶ X) (L : D Λ X) {q : W ⟶ U} {h : W ⟶ X} (e : q ≫ u = h) (K : D Λ W) (n : ℤ) :
    DerivedArrowOver h n K L ≃+ DerivedArrowOver q n K ((derivedEtalePullback Λ u).obj L) :=
  (AddEquiv.ofBijective _ (compCartesianAddHom_bij u L e K n)).symm
theorem split_comp (u : U ⟶ X) (L : D Λ X) {q : W ⟶ U} {h : W ⟶ X} (e : q ≫ u = h) (K : D Λ W) (n : ℤ) (z : DerivedArrowOver h n K L) :
    (split u L e K n z).comp (DerivedArrowOver.cartesianArrow u L) h n e (add_zero n) = z :=
  (AddEquiv.ofBijective _ (compCartesianAddHom_bij u L e K n)).apply_symm_apply z
theorem split_eq (u : U ⟶ X) (L : D Λ X) {q : W ⟶ U} {h : W ⟶ X} (e : q ≫ u = h) (K : D Λ W) (n : ℤ) (z : DerivedArrowOver h n K L)
    (y : DerivedArrowOver q n K ((derivedEtalePullback Λ u).obj L)) (hy : y.comp (DerivedArrowOver.cartesianArrow u L) h n e (add_zero n) = z) : split u L e K n z = y :=
  (compCartesianAddHom_bij u L e K n).1 ((split_comp u L e K n z).trans hy.symm)
def R {g : W ⟶ X} {q : W₁ ⟶ U} {p : W₁ ⟶ W} {K : D Λ W} {K' : D Λ W₁} {L : D Λ X} (u : U ⟶ X)
    (w : q ≫ u = p ≫ g) (ψ : DerivedArrowOver p 0 K' K) (η : done Λ U ⟶ (derivedEtalePullback Λ u).obj L) (n : ℤ) :
    DerivedArrowOver g n K L →+ DerivedArrowOver q n K' (done Λ U) :=
  AddMonoidHom.mk' (fun y => (split u L w K' n (ψ.comp y (p ≫ g) n rfl (zero_add n))).comp (DerivedArrowOver.ofD₀ η) q n
    (Category.comp_id _) (add_zero n)) (fun x y => by
      simp only [DerivedArrowOver.comp_add, map_add, DerivedArrowOver.add_comp])
theorem R_nat {g₁ : W₁ ⟶ X} {g₂ : W₂ ⟶ X} {q₁ : V₁ ⟶ U} {q₂ : V₂ ⟶ U} {p₁ : V₁ ⟶ W₁} {p₂ : V₂ ⟶ W₂}
    {K₁ : D Λ W₁} {K₂ : D Λ W₂} {K₁' : D Λ V₁} {K₂' : D Λ V₂} {L : D Λ X} {f : W₁ ⟶ W₂} {f' : V₁ ⟶ V₂} (u : U ⟶ X)
    (w₁ : q₁ ≫ u = p₁ ≫ g₁) (w₂ : q₂ ≫ u = p₂ ≫ g₂) (ψ₁ : DerivedArrowOver p₁ 0 K₁' K₁) (ψ₂ : DerivedArrowOver p₂ 0 K₂' K₂)
    (hf : f ≫ g₂ = g₁) (hf' : f' ≫ q₂ = q₁) (e : p₁ ≫ f = f' ≫ p₂) (t : DerivedArrowOver f 0 K₁ K₂) (t' : DerivedArrowOver f' 0 K₁' K₂')
    (hn : t'.comp ψ₂ (f' ≫ p₂) 0 rfl (zero_add 0) = ψ₁.comp t (f' ≫ p₂) 0 e (zero_add 0))
    (η : done Λ U ⟶ (derivedEtalePullback Λ u).obj L) (n : ℤ) (y : DerivedArrowOver g₂ n K₂ L) :
    t'.comp (R u w₂ ψ₂ η n y) q₁ n hf' (zero_add n) = R u w₁ ψ₁ η n (t.comp y g₁ n hf (zero_add n)) := by
  have E : f' ≫ p₂ ≫ g₂ = p₁ ≫ g₁ := by rw [← Category.assoc, ← e, Category.assoc, hf]
  have e₁ : t'.comp (split u L w₂ K₂' n (ψ₂.comp y (p₂ ≫ g₂) n rfl (zero_add n))) q₁ n hf' (zero_add n) =
      split u L w₁ K₁' n (ψ₁.comp (t.comp y g₁ n hf (zero_add n)) (p₁ ≫ g₁) n rfl (zero_add n)) := by
    symm
    apply split_eq
    rw [DerivedArrowOver.comp_assoc t' _ (DerivedArrowOver.cartesianArrow u L) hf' w₂ w₁ (zero_add n) (add_zero n) (add_zero n), split_comp,
      ← DerivedArrowOver.comp_assoc t' ψ₂ y rfl rfl (by rw [Category.assoc, E]) (zero_add 0) (zero_add n) (zero_add n), hn,
      DerivedArrowOver.comp_assoc ψ₁ t y e hf (by rw [Category.assoc, E]) (zero_add 0) (zero_add n) (zero_add n)]
  show t'.comp ((split u L w₂ K₂' n (ψ₂.comp y (p₂ ≫ g₂) n rfl (zero_add n))).comp (DerivedArrowOver.ofD₀ η) q₂ n
    (Category.comp_id _) (add_zero n)) q₁ n hf' (zero_add n) = (split u L w₁ K₁' n (ψ₁.comp (t.comp y g₁ n hf (zero_add n)) (p₁ ≫ g₁) n rfl (zero_add n))).comp (DerivedArrowOver.ofD₀ η) q₁ n (Category.comp_id _) (add_zero n)
  rw [← e₁, DerivedArrowOver.comp_assoc t' _ (DerivedArrowOver.ofD₀ η) hf' (Category.comp_id _) (Category.comp_id _) (zero_add n) (add_zero n) (add_zero n)]
theorem R_bij {g : W ⟶ X} {q : W₁ ⟶ U} {p : W₁ ⟶ W} {K : D Λ W} {K' : D Λ W₁} {L : D Λ X} (u : U ⟶ X) [Etale u]
    (sq : IsPullback p q g u) (hK : Bdd K) (ψ : DerivedArrowOver p 0 K' K) (hψ : ψ.IsCartesianOfDegree) (η : done Λ U ⟶ (derivedEtalePullback Λ u).obj L)
    (hη : IsEtaleShriek η) (n : ℤ) : Function.Bijective (R u sq.w.symm ψ η n) := by
  obtain ⟨a, ha⟩ := id hK
  have := ha
  obtain ⟨M, φ, -, hφ⟩ := DerivedArrowOver.exists_push g K a
  obtain ⟨φ', hBC⟩ := exists_isBC sq φ ψ (DerivedArrowOver.cartesianArrow u M) hψ (DerivedArrowOver.cart_isCartesianOfDegree u M)
  have hφ' : φ'.IsPush := baseChangeAlong_etale g u φ' φ ψ _ hBC hK hφ
  have e₁ := hφ.bij (𝟙 X) g (Category.comp_id _) n n (zero_add n) L
  have e₂ := bijective_viaEta_comp hη (DerivedArrowOver.cart_isCartesianOfDegree u M) n
  have e₃ := hφ'.bij (𝟙 U) q (Category.comp_id _) n n (zero_add n) (done Λ U)
  have key : ∀ a : DerivedArrowOver (𝟙 X) n M L, R u sq.w.symm ψ η n (φ.comp a g n (Category.comp_id _) (zero_add n)) =
      φ'.comp (DerivedArrowOver.viaEta η ((DerivedArrowOver.cartesianArrow u M).comp a u n (Category.comp_id _) (zero_add n))) q n (Category.comp_id _) (zero_add n) := by
    intro a
    set w := (DerivedArrowOver.cartesianArrow u M).comp a u n (Category.comp_id _) (zero_add n) with hw
    have s₁ : ψ.comp (φ.comp a g n (Category.comp_id _) (zero_add n)) (p ≫ g) n rfl (zero_add n) =
        φ'.comp w (p ≫ g) n sq.w.symm (zero_add n) := by
      rw [← DerivedArrowOver.comp_assoc ψ φ a rfl (Category.comp_id _) (Category.comp_id _) (zero_add 0) (zero_add n) (zero_add n),
        ← hBC.w, hw, DerivedArrowOver.comp_assoc φ' (DerivedArrowOver.cartesianArrow u M) a sq.w.symm (Category.comp_id _) (Category.comp_id _) (zero_add 0) (zero_add n) (zero_add n)]
    have s₂ : split u L sq.w.symm K' n (φ'.comp w (p ≫ g) n sq.w.symm (zero_add n)) =
        φ'.comp (DerivedArrowOver.ofD w.hom) q n (Category.comp_id _) (zero_add n) := by
      apply split_eq
      rw [DerivedArrowOver.comp_assoc φ' (DerivedArrowOver.ofD w.hom) (DerivedArrowOver.cartesianArrow u L) (Category.comp_id _) (Category.id_comp _) sq.w.symm (zero_add n) (add_zero n) (add_zero n),
        ofD_hom_comp_cart]
    show (split u L sq.w.symm K' n (ψ.comp (φ.comp a g n (Category.comp_id _) (zero_add n)) (p ≫ g) n rfl (zero_add n))).comp (DerivedArrowOver.ofD₀ η) q n (Category.comp_id _) (add_zero n) = _
    rw [s₁, s₂, tr_viaEta_eq, DerivedArrowOver.comp_assoc φ' (DerivedArrowOver.ofD w.hom) (DerivedArrowOver.ofD₀ η) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (zero_add n) (add_zero n) (add_zero n)]
  refine (Function.Bijective.of_comp_iff _ e₁).1 ?_
  have : (R u sq.w.symm ψ η n) ∘ (fun a : DerivedArrowOver (𝟙 X) n M L => φ.comp a g n (Category.comp_id _) (zero_add n)) =
      (fun c : DerivedArrowOver (𝟙 U) n ((derivedEtalePullback Λ u).obj M) (done Λ U) => φ'.comp c q n (Category.comp_id _) (zero_add n)) ∘
      (fun a : DerivedArrowOver (𝟙 X) n M L => DerivedArrowOver.viaEta η ((DerivedArrowOver.cartesianArrow u M).comp a u n (Category.comp_id _) (zero_add n))) :=
    funext key
  rw [this]
  exact e₃.comp e₂
end
variable {I : Type} [SmallCategory I] {X U : SmallScheme₂}
variable {W : I → SmallScheme₂} {P : SmallScheme₂} {g : ∀ i, W i ⟶ X} {gP : P ⟶ X}
  {K : ∀ i, D Λ (W i)} {KP : D Λ P} {f : ∀ l k : I, (l ⟶ k) → (W l ⟶ W k)} {π : ∀ i, P ⟶ W i}
  {t : ∀ (l k : I) (a : l ⟶ k), DerivedArrowOver (f l k a) 0 (K l) (K k)} {τ : ∀ i, DerivedArrowOver (π i) 0 KP (K i)} {lo : ℤ}
  {W' : I → SmallScheme₂} {P' : SmallScheme₂} {g' : ∀ i, W' i ⟶ U} {gP' : P' ⟶ U}
  {K' : ∀ i, D Λ (W' i)} {KP' : D Λ P'} {f' : ∀ l k : I, (l ⟶ k) → (W' l ⟶ W' k)} {π' : ∀ i, P' ⟶ W' i}
  {t' : ∀ (l k : I) (a : l ⟶ k), DerivedArrowOver (f' l k a) 0 (K' l) (K' k)} {τ' : ∀ i, DerivedArrowOver (π' i) 0 KP' (K' i)} {lo' : ℤ}
structure Br (A : IsCofilteredSystemWithCone g gP K KP f π t τ lo) (S : IsCofilteredSystemWithCone g' gP' K' KP' f' π' t' τ' lo') (u : U ⟶ X) where
  p : ∀ i, W' i ⟶ W i
  pP : P' ⟶ P
  sq : ∀ i, IsPullback (p i) (g' i) (g i) u
  sqP : IsPullback pP gP' gP u
  ψ : ∀ i, DerivedArrowOver (p i) 0 (K' i) (K i)
  ψP : DerivedArrowOver pP 0 KP' KP
  c : ∀ i, (ψ i).IsCartesianOfDegree
  cartesianOfDegree : ψP.IsCartesianOfDegree
  pf : ∀ {l k : I} (a : l ⟶ k), p l ≫ f l k a = f' l k a ≫ p k
  pπ : ∀ i, pP ≫ π i = π' i ≫ p i
  nat : ∀ {l k : I} (a : l ⟶ k), (t' l k a).comp (ψ k) (f' l k a ≫ p k) 0 rfl (zero_add 0) =
    (ψ l).comp (t l k a) (f' l k a ≫ p k) 0 (pf a) (zero_add 0)
  natP : ∀ i, (τ' i).comp (ψ i) (π' i ≫ p i) 0 rfl (zero_add 0) = ψP.comp (τ i) (π' i ≫ p i) 0 (pπ i) (zero_add 0)
namespace Br
variable {A : IsCofilteredSystemWithCone g gP K KP f π t τ lo} {S : IsCofilteredSystemWithCone g' gP' K' KP' f' π' t' τ' lo'} {u : U ⟶ X} (b : Br A S u) {L : D Λ X} (η : done Λ U ⟶ (derivedEtalePullback Λ u).obj L) (n : ℤ)
def hom : AbelianSystemCocone.Hom (A.H L n) (S.H (done Λ U) n) where
  f i := R u (b.sq i).w.symm (b.ψ i) η n
  p := R u b.sqP.w.symm b.ψP η n
  nat {l k} a y := R_nat u (b.sq l).w.symm (b.sq k).w.symm (b.ψ l) (b.ψ k) (A.hf a) (S.hf a) (b.pf a) (t _ _ a) (t' _ _ a)
    (b.nat a) η n y
  natι k y := R_nat u b.sqP.w.symm (b.sq k).w.symm b.ψP (b.ψ k) (A.hπ k) (S.hπ k) (b.pπ k) (τ k) (τ' k)
    (b.natP k) η n y
include b in
theorem iff [Etale u] (hη : IsEtaleShriek η) : ((A.H L n).Surj ↔ (S.H (done Λ U) n).Surj) ∧ ((A.H L n).Inj ↔ (S.H (done Λ U) n).Inj) :=
  AbelianSystemCocone.Hom.iff (b.hom η n) (fun i => R_bij u (b.sq i) ⟨lo, A.ge i⟩ _ (b.c i) η hη n)
    (R_bij u b.sqP ⟨lo, A.geP⟩ _ b.cartesianOfDegree η hη n)
end Br
namespace SystemAction
theorem act_u {W₁ W₂ : SmallScheme₂} {f : W₁ ⟶ W₂} {q₁ : W₁ ⟶ U} {q₂ : W₂ ⟶ U} {K₁ : D Λ W₁} {K₂ : D Λ W₂}
    (hf : f ≫ q₂ = q₁) (t : DerivedArrowOver f 0 K₁ K₂) (n : ℤ) (c : EtaleHypercohomology K₂ n) :
    (t.act c n).comp (DerivedArrowOver.u q₁) q₁ n (Category.id_comp _) (add_zero n) =
      t.comp (c.comp (DerivedArrowOver.u q₂) q₂ n (Category.id_comp _) (add_zero n)) q₁ n hf (zero_add n) := by
  have e : (DerivedArrowOver.u q₁ : DerivedArrowOver q₁ 0 (done Λ W₁) (done Λ U)) = (DerivedArrowOver.u f).comp (DerivedArrowOver.u q₂) q₁ 0 hf (zero_add 0) := (DerivedArrowOver.cst_comp _ hf).symm
  rw [e, ← DerivedArrowOver.comp_assoc (t.act c n) (DerivedArrowOver.u f) (DerivedArrowOver.u q₂) (Category.id_comp _) hf (Category.id_comp _ |>.trans hf) (add_zero n) (zero_add 0) (add_zero n),
    DerivedArrowOver.act_comp_u t c (zero_add n), DerivedArrowOver.comp_assoc t c (DerivedArrowOver.u q₂) (Category.comp_id _) (Category.id_comp _) hf (zero_add n) (add_zero n) (add_zero n)]
theorem H_done [IsCofiltered I] (S : IsCofilteredSystemWithCone g' gP' K' KP' f' π' t' τ' lo') (n : ℤ)
    (hs : ∀ x : EtaleHypercohomology KP' n, ∃ (i : I) (y : EtaleHypercohomology (K' i) n), (τ' i).act y n = x)
    (hi : ∀ (i : I) (y : EtaleHypercohomology (K' i) n), (τ' i).act y n = 0 → ∃ (l : I) (a : l ⟶ i), (t' _ _ a).act y n = 0) :
    (S.H (done Λ U) n).Surj ∧ (S.H (done Λ U) n).Inj := by
  have bi : ∀ {W : SmallScheme₂} (q : W ⟶ U) (K : D Λ W), Function.Bijective fun c : EtaleHypercohomology K n =>
      c.comp (DerivedArrowOver.u q) q n (Category.id_comp _) (add_zero n) := fun q K =>
    (DerivedArrowOver.cst_isCartesianOfDegree (f := q) _).bij (𝟙 _) q (Category.id_comp _) n n (add_zero n) K
  constructor
  · intro x
    obtain ⟨c, rfl⟩ := (bi gP' KP').2 x
    obtain ⟨i, y, rfl⟩ := hs c
    exact ⟨i, y.comp (DerivedArrowOver.u (g' i)) (g' i) n (Category.id_comp _) (add_zero n), (act_u (S.hπ i) (τ' i) n y).symm⟩
  · intro i y hy
    obtain ⟨c, rfl⟩ := (bi (g' i) (K' i)).2 y
    have h₀ : (τ' i).act c n = 0 := (bi gP' KP').1 (by
      refine ((act_u (S.hπ i) (τ' i) n c).trans hy).trans ?_
      exact (DerivedArrowOver.zero_comp _ _ _).symm)
    obtain ⟨l, a, h⟩ := hi i c h₀
    refine ⟨l, a, ?_⟩
    refine (act_u (S.hf a) (t' _ _ a) n c).symm.trans ?_
    rw [h]
    exact DerivedArrowOver.zero_comp _ _ _
end SystemAction
end SystemCartesianMaps
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
open InverseSystemComplexes SystemCartesianMaps
variable {Λ : Type} [Field Λ]
variable {J : Type} [SmallCategory J] {X U : SmallScheme₂}
namespace ColimitSystemSquares
theorem colimit_system (Q : Sh Λ X ⥤ D Λ X) (hQ : ∀ F, (Q.obj F).IsGE 0) (F : J ⥤ Sh Λ X) (c : Cocone F) :
    IsCofilteredSystemWithCone (I := Jᵒᵖ) (W := fun _ => X) (P := X) (fun _ => 𝟙 X) (𝟙 X)
    (fun j => Q.obj (F.obj j.unop)) (Q.obj c.pt) (fun _ _ _ => 𝟙 X) (fun _ => 𝟙 X)
    (fun _ _ a => DerivedArrowOver.ofD₀ (Q.map (F.map a.unop))) (fun j => DerivedArrowOver.ofD₀ (Q.map (c.ι.app j.unop))) 0 where
  hf _ := Category.comp_id _
  hπ _ := Category.comp_id _
  ff _ _ := Category.comp_id _
  πf _ := Category.comp_id _
  tt b a := by
    refine (DerivedArrowOver.ofD₀_comp _ _).trans ?_
    rw [← Functor.map_comp, ← Functor.map_comp]; rfl
  τt a := by
    refine (DerivedArrowOver.ofD₀_comp _ _).trans ?_
    rw [← Functor.map_comp, c.w]
  ge _ := hQ _
  geP := hQ _
theorem hsg (X : SmallScheme₂) (F : Sh Λ X) : ((singleTerm₂ Λ X).obj F).IsGE 0 := inferInstance
theorem sq_nat (u : U ⟶ X) {F₁ F₂ : Sh Λ X} {F₁' F₂' : Sh Λ U} (x : F₁ ⟶ F₂) (x' : F₁' ⟶ F₂') (θ₁ : (pb Λ u).obj F₁ ⟶ F₁')
    (θ₂ : (pb Λ u).obj F₂ ⟶ F₂') (h : (pb Λ u).map x ≫ θ₂ = θ₁ ≫ x') {fg : U ⟶ X} (h₁ : 𝟙 U ≫ u = fg) (h₂ : u ≫ 𝟙 X = fg) :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ U).map x')).comp (DerivedArrowOver.ofSh (f := u) θ₁) fg 0 h₁ (zero_add 0) =
      (DerivedArrowOver.ofSh (f := u) θ₂).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map x)) fg 0 h₂ (zero_add 0) := by
  have hu : u = fg := (Category.id_comp u).symm.trans h₁
  subst hu
  rw [DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofSh_comp _ _ h₁, DerivedArrowOver.ofSh_comp _ _ h₂]
  congr 1
  have n₁ : (pb Λ (𝟙 U)).map θ₁ ≫ (etalePullbackIdIso Λ U).hom.app F₁' = (etalePullbackIdIso Λ U).hom.app _ ≫ θ₁ := (etalePullbackIdIso Λ U).hom.naturality θ₁
  have e : (pb Λ u).map ((etalePullbackIdIso Λ X).inv.app F₁) ≫ (pb Λ u).map ((etalePullbackIdIso Λ X).hom.app F₁) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app]; exact (pb Λ u).map_id _
  rw [pbComp_id_left_inv_app, pbComp_id_right_inv_app, reassoc_of% n₁, Iso.inv_hom_id_app_assoc, ← h, Functor.map_comp,
    Category.assoc, reassoc_of% e]
theorem sq_id (u : U ⟶ X) : IsPullback u (𝟙 U) (𝟙 X) u := IsPullback.of_vert_isIso ⟨by simp⟩
def colimitSystemRestrict (F : J ⥤ Sh Λ X) (c : Cocone F) (u : U ⟶ X) {F' : J ⥤ Sh Λ U} (c' : Cocone F')
    (θ : ∀ j, (pb Λ u).obj (F.obj j) ⟶ F'.obj j) (θP : (pb Λ u).obj c.pt ⟶ c'.pt) (i₁ : ∀ j, IsIso (θ j)) (i₂ : IsIso θP)
    (h₁ : ∀ {j k : J} (a : j ⟶ k), (pb Λ u).map (F.map a) ≫ θ k = θ j ≫ F'.map a)
    (h₂ : ∀ j, (pb Λ u).map (c.ι.app j) ≫ θP = θ j ≫ c'.ι.app j) : Br (colimit_system (singleTerm₂ Λ X) (hsg X) F c) (colimit_system (singleTerm₂ Λ U) (hsg U) F' c') u where
  p _ := u
  pP := u
  sq _ := sq_id u
  sqP := sq_id u
  ψ j := DerivedArrowOver.ofSh (θ j.unop)
  ψP := DerivedArrowOver.ofSh θP
  c _ := (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 (i₁ _)
  cartesianOfDegree := (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 i₂
  pf _ := (Category.comp_id _).trans (Category.id_comp _).symm
  pπ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  nat a := sq_nat u _ _ _ _ (h₁ a.unop) _ _
  natP j := sq_nat u _ _ _ _ (h₂ j.unop) _ _
def IsCompactAlongFunctor (Q : Sh Λ X ⥤ D Λ X) (B : D Λ X) : Prop := ∀ (J : Type) [SmallCategory J] [IsFiltered J] (F : J ⥤ Sh Λ X) (c : Cocone F),
  IsColimit c → ∀ n : ℤ,
  (∀ x : DerivedArrowOver (𝟙 X) n (Q.obj c.pt) B, ∃ (j : J) (y : DerivedArrowOver (𝟙 X) n (Q.obj (F.obj j)) B),
    (DerivedArrowOver.ofD₀ (Q.map (c.ι.app j))).comp y (𝟙 X) n = x) ∧
  ∀ (j : J) (y : DerivedArrowOver (𝟙 X) n (Q.obj (F.obj j)) B), (DerivedArrowOver.ofD₀ (Q.map (c.ι.app j))).comp y (𝟙 X) n = 0 →
    ∃ (k : J) (a : j ⟶ k), (DerivedArrowOver.ofD₀ (Q.map (F.map a))).comp y (𝟙 X) n = 0
theorem cpt_eq (B : D Λ X) : Cpt B = IsCompactAlongFunctor (singleTerm₂ Λ X) B := rfl
theorem isCompactAlongFunctor_iff (Q : Sh Λ X ⥤ D Λ X) (hQ : ∀ F, (Q.obj F).IsGE 0) (B : D Λ X) :
    IsCompactAlongFunctor Q B ↔ ∀ (J : Type) [SmallCategory J] [IsFiltered J] (F : J ⥤ Sh Λ X) (c : Cocone F),
    IsColimit c → (colimit_system Q hQ F c).G B := by
  constructor
  · intro h J _ _ F c hc n
    obtain ⟨s, i⟩ := h J F c hc n
    refine ⟨fun x => ?_, fun j y hy => ?_⟩
    · obtain ⟨j, y, e⟩ := s x
      exact ⟨op j, y, e⟩
    · obtain ⟨k, a, e⟩ := i j.unop y hy
      exact ⟨op k, a.op, e⟩
  · intro h J _ _ F c hc n
    obtain ⟨s, i⟩ := h J F c hc n
    refine ⟨fun x => ?_, fun j y hy => ?_⟩
    · obtain ⟨j, y, e⟩ := s x
      exact ⟨j.unop, y, e⟩
    · obtain ⟨k, a, e⟩ := i (op j) y hy
      exact ⟨k.unop, a.unop, e⟩
theorem cpt_iff (B : D Λ X) : Cpt B ↔ ∀ (J : Type) [SmallCategory J] [IsFiltered J] (F : J ⥤ Sh Λ X) (c : Cocone F),
    IsColimit c → (colimit_system (singleTerm₂ Λ X) (hsg X) F c).G B := by
  rw [cpt_eq]; exact isCompactAlongFunctor_iff _ (hsg X) B
end ColimitSystemSquares
open ColimitSystemSquares
theorem constructibleImpliesCompact_of (Λ : Type) [Field Λ] (hG : StGen Λ) (hN : ConstructibleIffNoetherian Λ) (hC : ConstructibleComplexCalculus Λ) : ConstructibleImpliesCompact Λ := by
  intro X _ _ B hB
  refine (cpt_iff B).2 fun J _ _ F c hc => (colimit_system (singleTerm₂ Λ X) (hsg X) F c).main hG hN hC ?_ B hB
  intro U _ u _ L η hη n
  have : IsQuasiCompactSeparated U := ⟨inferInstance, inferInstance⟩
  have : PreservesColimitsOfSize.{0, 0} (pb Λ u) := (etalePullbackPushAdj Λ u).leftAdjoint_preservesColimits
  have hc' := isColimitOfPreserves (pb Λ u) hc
  have e := (colimitSystemRestrict F c u ((pb Λ u).mapCocone c) (fun j => 𝟙 ((pb Λ u).obj (F.obj j))) (𝟙 ((pb Λ u).obj c.pt))
    (fun _ => IsIso.id _) (IsIso.id _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)).iff η n hη
  have d := SystemAction.H_done (colimit_system (singleTerm₂ Λ U) (hsg U) (F ⋙ pb Λ u) ((pb Λ u).mapCocone c)) n (fun x => ?_) (fun i y h => ?_)
  · exact ⟨e.1.2 d.1, e.2.2 d.2⟩
  · obtain ⟨j, y, e⟩ := colim_surj (F ⋙ pb Λ u) _ hc' n x
    exact ⟨op j, y, e⟩
  · obtain ⟨k, a, e⟩ := colim_inj (F ⋙ pb Λ u) _ hc' n i.unop y h
    exact ⟨op k, a.op, e⟩
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
open InverseSystemComplexes SystemCartesianMaps ColimitSystemSquares
variable {Λ : Type} [Field Λ]
variable {I : Type} [SmallCategory I] {X U : SmallScheme₂}
namespace LimitSystemComparison
theorem limit_system (F : I ⥤ Over X) (c : Cone F) (ω : D Λ X) (lo : ℤ) [ω.IsGE lo] :
    IsCofilteredSystemWithCone (W := fun i => (F.obj i).left) (P := c.pt.left) (fun i => (F.obj i).hom) c.pt.hom
    (fun i => (derivedEtalePullback Λ (F.obj i).hom).obj ω) ((derivedEtalePullback Λ c.pt.hom).obj ω) (fun _ _ a => (F.map a).left) (fun i => (c.π.app i).left)
    (fun _ _ a => DerivedArrowOver.tr ω (F.map a).left (F.obj _).hom (F.obj _).hom (Over.w _))
    (fun i => DerivedArrowOver.tr ω (c.π.app i).left (F.obj i).hom c.pt.hom (Over.w _)) lo where
  hf _ := Over.w _
  hπ _ := Over.w _
  ff b a := by rw [F.map_comp]; rfl
  πf a := congrArg (·.left) (c.w a)
  tt b a := tr_tr ω _ _ _ _ _ _ _ _ (by rw [F.map_comp]; rfl)
  τt a := tr_tr ω _ _ _ _ _ _ _ _ (congrArg (·.left) (c.w a))
  ge _ := inferInstance
  geP := inferInstance
section psi
variable {W V : SmallScheme₂} (p : V ⟶ W) (q : V ⟶ U) (g : W ⟶ X) (u : U ⟶ X) (w : p ≫ g = q ≫ u) (ω : D Λ X)
theorem exists_psi : ∃ ψ : DerivedArrowOver p 0 ((derivedEtalePullback Λ q).obj ((derivedEtalePullback Λ u).obj ω)) ((derivedEtalePullback Λ g).obj ω),
    ψ.comp (DerivedArrowOver.cartesianArrow g ω) (q ≫ u) 0 w (zero_add 0) =
      (DerivedArrowOver.cartesianArrow q ((derivedEtalePullback Λ u).obj ω)).comp (DerivedArrowOver.cartesianArrow u ω) (q ≫ u) 0 rfl (zero_add 0) :=
  ((DerivedArrowOver.cart_isCartesianOfDegree g ω).bij p (q ≫ u) w 0 0 (zero_add 0) _).2 _
def psi : DerivedArrowOver p 0 ((derivedEtalePullback Λ q).obj ((derivedEtalePullback Λ u).obj ω)) ((derivedEtalePullback Λ g).obj ω) := Classical.choose (exists_psi p q g u w ω)
theorem psi_spec : (psi p q g u w ω).comp (DerivedArrowOver.cartesianArrow g ω) (q ≫ u) 0 w (zero_add 0) =
    (DerivedArrowOver.cartesianArrow q ((derivedEtalePullback Λ u).obj ω)).comp (DerivedArrowOver.cartesianArrow u ω) (q ≫ u) 0 rfl (zero_add 0) := Classical.choose_spec (exists_psi p q g u w ω)
theorem psi_isCartesianOfDegree₂ : (psi p q g u w ω).IsCartesianOfDegree := by
  refine DerivedArrowOver.IsCartesianOfDegree.of_comp w (zero_add 0) ?_ (DerivedArrowOver.cart_isCartesianOfDegree g ω)
  rw [psi_spec]
  exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) rfl (zero_add 0)
end psi
theorem psi_nat {W₁ W₂ V₁ V₂ : SmallScheme₂} (p₁ : V₁ ⟶ W₁) (p₂ : V₂ ⟶ W₂) (q₁ : V₁ ⟶ U) (q₂ : V₂ ⟶ U) (g₁ : W₁ ⟶ X) (g₂ : W₂ ⟶ X)
    (u : U ⟶ X) (w₁ : p₁ ≫ g₁ = q₁ ≫ u) (w₂ : p₂ ≫ g₂ = q₂ ≫ u) (ω : D Λ X) (f : W₁ ⟶ W₂) (f' : V₁ ⟶ V₂)
    (hf : f ≫ g₂ = g₁) (hf' : f' ≫ q₂ = q₁) (e : p₁ ≫ f = f' ≫ p₂) :
    (DerivedArrowOver.tr ((derivedEtalePullback Λ u).obj ω) f' q₂ q₁ hf').comp (psi p₂ q₂ g₂ u w₂ ω) (f' ≫ p₂) 0 rfl (zero_add 0) =
      (psi p₁ q₁ g₁ u w₁ ω).comp (DerivedArrowOver.tr ω f g₂ g₁ hf) (f' ≫ p₂) 0 e (zero_add 0) := by
  have E : (f' ≫ p₂) ≫ g₂ = q₁ ≫ u := by rw [Category.assoc, w₂, ← Category.assoc, hf']
  refine ((DerivedArrowOver.cart_isCartesianOfDegree g₂ ω).bij (f' ≫ p₂) (q₁ ≫ u) E 0 0 (zero_add 0) _).1 ?_
  show DerivedArrowOver.comp _ _ _ _ _ _ = DerivedArrowOver.comp _ _ _ _ _ _
  rw [DerivedArrowOver.comp_assoc _ _ (DerivedArrowOver.cartesianArrow g₂ ω) rfl w₂.symm.symm E (zero_add 0) (zero_add 0) (zero_add 0), psi_spec,
    ← DerivedArrowOver.comp_assoc _ _ (DerivedArrowOver.cartesianArrow u ω) hf' rfl rfl (zero_add 0) (zero_add 0) (zero_add 0), DerivedArrowOver.tr_comp_cart_eq_cart,
    DerivedArrowOver.comp_assoc _ _ (DerivedArrowOver.cartesianArrow g₂ ω) e hf E (zero_add 0) (zero_add 0) (zero_add 0), DerivedArrowOver.tr_comp_cart_eq_cart, psi_spec]
def limitSystemBaseChange (F : I ⥤ Over X) (c : Cone F) (u : U ⟶ X) (F' : I ⥤ Over U) (c' : Cone F') (ω : D Λ X) (lo : ℤ) [ω.IsGE lo]
    (p : ∀ i, (F'.obj i).left ⟶ (F.obj i).left) (pP : c'.pt.left ⟶ c.pt.left)
    (sq : ∀ i, IsPullback (p i) (F'.obj i).hom (F.obj i).hom u) (sqP : IsPullback pP c'.pt.hom c.pt.hom u)
    (pf : ∀ {l k : I} (a : l ⟶ k), p l ≫ (F.map a).left = (F'.map a).left ≫ p k)
    (pπ : ∀ i, pP ≫ (c.π.app i).left = (c'.π.app i).left ≫ p i) :
    Br (limit_system F c ω lo) (limit_system F' c' ((derivedEtalePullback Λ u).obj ω) lo) u where
  p := p
  pP := pP
  sq := sq
  sqP := sqP
  ψ i := psi (p i) (F'.obj i).hom (F.obj i).hom u (sq i).w ω
  ψP := psi pP c'.pt.hom c.pt.hom u sqP.w ω
  c i := psi_isCartesianOfDegree₂ _ _ _ _ _ _
  cartesianOfDegree := psi_isCartesianOfDegree₂ _ _ _ _ _ _
  pf := pf
  pπ := pπ
  nat a := psi_nat _ _ _ _ _ _ u _ _ ω _ _ _ _ _
  natP i := psi_nat _ _ _ _ _ _ u _ _ ω _ _ _ _ _
theorem lim_aux [IsQuasiCompactSeparated X] (F : I ⥤ Over X) (c : Cone F) (u : U ⟶ X) [Etale u] [IsAffine U] (F' : I ⥤ Over U) (c' : Cone F')
    [IsCofiltered I] (hc' : IsLimit c') (ω : D Λ X) (lo : ℤ) [ω.IsGE lo]
    (p : ∀ i, (F'.obj i).left ⟶ (F.obj i).left) (pP : c'.pt.left ⟶ c.pt.left)
    (sq : ∀ i, IsPullback (p i) (F'.obj i).hom (F.obj i).hom u) (sqP : IsPullback pP c'.pt.hom c.pt.hom u)
    (pf : ∀ {l k : I} (a : l ⟶ k), p l ≫ (F.map a).left = (F'.map a).left ≫ p k)
    (pπ : ∀ i, pP ≫ (c.π.app i).left = (c'.π.app i).left ≫ p i)
    (qs : ∀ i, IsQuasiCompactSeparated (F.obj i).left) (af : ∀ ⦃i j : I⦄ (a : i ⟶ j), IsAffineHom (F.map a).left)
    {L : D Λ X} (η : done Λ U ⟶ (derivedEtalePullback Λ u).obj L) (hη : IsEtaleShriek η) (n : ℤ) :
    ((limit_system F c ω lo).H L n).Surj ∧ ((limit_system F c ω lo).H L n).Inj := by
  have aU : IsAffineHom u := affHom_of_affine4b u
  have ap : ∀ i, IsAffineHom (p i) := fun i => MorphismProperty.of_isPullback (P := @IsAffineHom) (sq i).flip aU
  have qs' : ∀ i, IsQuasiCompactSeparated (F'.obj i).left := fun i => by
    have := ap i
    exact isQuasiCompactSeparated_of_isAffineHom (p i)
  have af' : ∀ {i j : I} (a : i ⟶ j), IsAffineHom (F'.map a).left := fun {i j} a => by
    have s : IsPullback ((F'.map a).left ≫ (F'.obj j).hom) (p i) u ((F.map a).left ≫ (F.obj j).hom) := by
      rw [Over.w, Over.w]; exact (sq i).flip
    have h : IsPullback (F'.map a).left (p i) (p j) (F.map a).left := IsPullback.of_right s (pf a).symm (sq j).flip
    exact MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip (af a)
  have e := (limitSystemBaseChange F c u F' c' ω lo p pP sq sqP pf pπ).iff η n hη
  have d := SystemAction.H_done (limit_system F' c' ((derivedEtalePullback Λ u).obj ω) lo) n (fun x => ?_) (fun i y h => ?_)
  · exact ⟨e.1.2 d.1, e.2.2 d.2⟩
  · exact lim_surj F' c' hc' _ ⟨lo, inferInstance⟩ n x
  · exact lim_inj F' c' hc' _ ⟨lo, inferInstance⟩ n i y h
end LimitSystemComparison
open LimitSystemComparison
theorem limHom_of (Λ : Type) [Field Λ] (hG : StGen Λ) (hN : ConstructibleIffNoetherian Λ) (hC : ConstructibleComplexCalculus Λ) : StLimHom Λ := by
  intro X _ _ I _ _ F c hc qs af B ω hB hω n
  obtain ⟨lo, hlo⟩ := hω
  have := hlo
  refine (fun G => ⟨G.1, G.2⟩ : ((limit_system F c ω lo).H B n).Surj ∧ ((limit_system F c ω lo).H B n).Inj → _)
    (IsCofilteredSystemWithCone.main (limit_system F c ω lo) hG hN hC ?_ B hB n)
  intro U _ u _ L η hη m
  have : PreservesLimitsOfSize.{0, 0} (Over.pullback u) := (Over.mapPullbackAdj u).rightAdjoint_preservesLimits
  exact lim_aux F c u (F ⋙ Over.pullback u) ((Over.pullback u).mapCone c) (isLimitOfPreserves _ hc) ω lo
    (fun i => pullback.fst (F.obj i).hom u) (pullback.fst c.pt.hom u) (fun i => IsPullback.of_hasPullback _ _)
    (IsPullback.of_hasPullback _ _) (fun _ => (pullback.lift_fst _ _ _).symm) (fun _ => (pullback.lift_fst _ _ _).symm)
    qs af η hη m
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
open InverseSystemComplexes SystemCartesianMaps ColimitSystemSquares
namespace TopCohomologySplitting
variable {Λ : Type} [Field Λ] {X : SmallScheme₂}
theorem split_top {J : Type} [SmallCategory J] {E : J ⥤ Sh Λ X} (c : Cocone E) {K₁ B K₃ : D Λ X} (T : Tri K₁ B K₃) (b : ℤ)
    [K₁.IsLE (b - 1)] (e : DerivedArrowOver (𝟙 X) b K₃ ((singleTerm₂ Λ X).obj c.pt)) (he : e.IsCartesianOfDegree)
    (hs : ∀ x : DerivedArrowOver (𝟙 X) (-b) ((singleTerm₂ Λ X).obj c.pt) B, ∃ (j : J) (y : DerivedArrowOver (𝟙 X) (-b) ((singleTerm₂ Λ X).obj (E.obj j)) B),
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (c.ι.app j))).comp y (𝟙 X) (-b) = x) :
    ∃ (j : J) (s : c.pt ⟶ E.obj j), s ≫ c.ι.app j = 𝟙 c.pt := by
  obtain ⟨d, hd⟩ := (he.bij (𝟙 X) (𝟙 X) (Category.comp_id _) (-b) 0 (by omega) ((singleTerm₂ Λ X).obj c.pt)).2 (DerivedArrowOver.id _)
  obtain ⟨j, y, hy⟩ := hs (d.comp T.b (𝟙 X) (-b) (Category.comp_id _) (add_zero _))
  have z₁ : y.comp T.a (𝟙 X) (-b) (Category.comp_id _) (add_zero _) = 0 := DerivedArrowOver.eq_zero_of_le _ 0 (b - 1) (by omega)
  obtain ⟨y₃, rfl⟩ := T.hom_pullback_exact_two (𝟙 X) (-b) _ y z₁
  obtain ⟨ι, hι⟩ : ∃ ι : DerivedArrowOver (𝟙 X) 0 ((singleTerm₂ Λ X).obj c.pt) ((singleTerm₂ Λ X).obj (E.obj j)), ι = DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (c.ι.app j)) := ⟨_, rfl⟩
  have hy' : (ι.comp y₃ (𝟙 X) (-b) (Category.comp_id _) (zero_add _)).comp T.b (𝟙 X) (-b) (Category.comp_id _) (add_zero _) =
      d.comp T.b (𝟙 X) (-b) (Category.comp_id _) (add_zero _) := by
    rw [DerivedArrowOver.comp_assoc ι y₃ T.b (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (zero_add _) (add_zero _) (add_zero _), hι]
    exact hy
  have z₂ : ι.comp y₃ (𝟙 X) (-b) (Category.comp_id _) (zero_add _) = d := by
    rw [← sub_eq_zero]
    have z₃ : (ι.comp y₃ (𝟙 X) (-b) (Category.comp_id _) (zero_add _) - d).comp T.b (𝟙 X) (-b) (Category.comp_id _) (add_zero _) = 0 := by
      have := DerivedArrowOver.add_comp (ι.comp y₃ (𝟙 X) (-b) (Category.comp_id _) (zero_add _) - d) d T.b (Category.comp_id _) (add_zero _)
      rw [sub_add_cancel, hy'] at this
      exact right_eq_add.1 this
    obtain ⟨w, hw⟩ := T.triangle_coexact_third (𝟙 X) (-b - 1) (-b) (by omega) _ _ z₃
    refine hw.symm.trans ?_
    rw [DerivedArrowOver.eq_zero_of_le w 0 (b - 1) (by omega)]
    exact DerivedArrowOver.zero_comp _ _ _
  obtain ⟨s', hs'⟩ := (DerivedArrowOver.ofD₀_bij _ _).2 (y₃.comp e (𝟙 X) 0 (Category.comp_id _) (by omega))
  obtain ⟨s, rfl⟩ := (singleTerm₂ Λ X).map_surjective s'
  refine ⟨j, s, (singleTerm₂ Λ X).map_injective ?_⟩
  have h₁ : ι.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map s)) (𝟙 X) 0 (Category.comp_id _) (zero_add _) = DerivedArrowOver.id _ := by
    rw [hs', ← DerivedArrowOver.comp_assoc ι y₃ e (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (zero_add _) (by omega) (by omega), z₂]
    exact hd
  rw [hι, DerivedArrowOver.ofD₀_comp] at h₁
  rw [Functor.map_comp, (DerivedArrowOver.ofD₀_bij _ _).1 h₁]
  exact ((singleTerm₂ Λ X).map_id _).symm
theorem cons_top (hU : StUnion Λ) (hB : StBasic Λ) {K₁ B K₃ : D Λ X} (T : Tri K₁ B K₃) (b : ℤ) [K₁.IsLE (b - 1)]
    {F : Sh Λ X} (e : DerivedArrowOver (𝟙 X) b K₃ ((singleTerm₂ Λ X).obj F)) (he : e.IsCartesianOfDegree) (hc : Cpt B) : Cons F := by
  obtain ⟨J, _, _, E, ι, ⟨hcol⟩, hJ⟩ := hU F
  obtain ⟨j, s, h⟩ := split_top (Cocone.mk F ι) T b e he (hc J E _ hcol (-b)).1
  have : Epi (ι.app j) := (SplitEpi.mk (f := ι.app j) s h).epi
  exact hB.1 (ι.app j) (hJ j).1
theorem cpt₁ {K₁ B K₃ : D Λ X} (T : Tri K₁ B K₃) (hB : Cpt B) (h₃ : Cpt K₃) : Cpt K₁ :=
  (cpt_iff K₁).2 fun J _ _ F c hc n =>
    have b := (cpt_iff B).1 hB J F c hc
    have k := (cpt_iff K₃).1 h₃ J F c hc
    ⟨IsCofilteredSystemWithCone.tri_surj₁ (colimit_system (singleTerm₂ Λ X) (hsg X) F c) T n (b n).1 (k _).1 (b _).2,
      IsCofilteredSystemWithCone.tri_inj₁ (colimit_system (singleTerm₂ Λ X) (hsg X) F c) T n (k n).1 (b n).2 (k _).2⟩
theorem isZero_of_lt (B : D Λ X) (a b : ℤ) [B.IsGE a] [B.IsLE b] (h : b < a) : IsZero B := by
  refine (IsZero.iff_id_eq_zero B).2 ((DerivedArrowOver.ofD₀_bij B B).1 ?_)
  exact (DerivedArrowOver.eq_zero_of_le _ a b (by omega)).trans (DerivedArrowOver.eq_zero_of_le _ a b (by omega)).symm
theorem aux (hU : StUnion Λ) (hB : StBasic Λ) (hC : ConstructibleComplexCalculus Λ) (hF : ConstructibleImpliesCompact Λ) [IsQuasiCompactSeparated X] [IsNoetherian X] (d : ℕ) :
    ∀ (B : D Λ X) (a b : ℤ), B.IsGE a → B.IsLE b → b < a + d → Cpt B → IsConstructibleComplex B := by
  induction d with
  | zero =>
    intro B a b ha hb h _
    exact hC.zero B (isZero_of_lt B a b (by simpa using h))
  | succ d ih =>
    intro B a b ha hb h hc
    obtain ⟨K₁, K₃, T, h₁, h₃, hge, hle⟩ := exists_trunc B (b - 1)
    have i₃ : K₃.IsGE b := by simpa using h₃
    have j₃ : K₃.IsLE b := hle b hb
    obtain ⟨F, e, he⟩ := exists_single_isCartesianOfDegree K₃ b
    have hFc : Cons F := cons_top hU hB T b e he hc
    have c₃ : IsConstructibleComplex K₃ := (hC.iso e he).2 ((hC.singleTerm₂ F).2 hFc)
    have p₁ : Cpt K₁ := cpt₁ T hc (hF K₃ c₃)
    have c₁ : IsConstructibleComplex K₁ := ih K₁ a (b - 1) (hge a ha) h₁ (by push_cast at h; omega) p₁
    exact (hC.tri T).2.1 c₁ c₃
end TopCohomologySplitting
theorem boundedCompactConstructible_of (Λ : Type) [Field Λ] (hU : StUnion Λ) (hB : StBasic Λ) (hC : ConstructibleComplexCalculus Λ) (hF : ConstructibleImpliesCompact Λ) : BoundedCompactConstructible Λ := by
  rintro X _ _ B ⟨a, b, ha, hb⟩ hc
  exact TopCohomologySplitting.aux hU hB hC hF (b - a + 1).toNat B a b ha hb (by omega) hc
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
variable {Λ : Type} [Field Λ] {l k : ℕ}

theorem weakLefschetzInjectivity_of_hypothesis (h : WeakLefschetzOpenVariety Λ l) : WeakLefschetzInjectivity Λ l := by
  intro κ _ _ hl X f hf Z Y U V hU hV hVa n _ hT hH X₀ j _ hj Y₀ i _ hi b hb
  have hc : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
  obtain ⟨J, P, R, hs, hr, -, -⟩ := exists_res_tri hc (done Λ X₀)
  have hsub : Subsingleton (EtaleHypercohomology J b) := h κ hl f hf Z Y U V hU hV hVa n hT hH j hj R.a (hi ▸ hs) b hb
  refine (injective_iff_map_eq_zero (puL Λ i b)).2 fun x hx => ?_
  obtain ⟨φ, hp, -, hw⟩ := IsRes.exists_push i hr (DerivedArrowOver.cst_isCartesianOfDegree (f := i) (ModuleCat.of Λ Λ))
  have hx1 : (DerivedArrowOver.u i : DerivedArrowOver i 0 (done Λ Y₀) _).act x b = 0 := hx
  have hx2 : (DerivedArrowOver.u i : DerivedArrowOver i 0 (done Λ Y₀) _).comp x i b = 0 := by
    rw [← DerivedArrowOver.act_comp_u, hx1, DerivedArrowOver.zero_comp]
  have hx3 : R.b.comp x (𝟙 X₀) b = 0 := by
    apply (hp.bij (𝟙 X₀) i (Category.comp_id i) b b (zero_add b) (done Λ X₀)).1
    dsimp only
    rw [← DerivedArrowOver.comp_assoc φ R.b x (Category.comp_id i) (Category.comp_id _) (Category.comp_id i) (zero_add 0)
      (zero_add b) (zero_add b), hw, DerivedArrowOver.comp_zero]
    exact hx2
  obtain ⟨y, rfl⟩ := R.ex₂ b (done Λ X₀) x hx3
  rw [hsub.elim y 0, DerivedArrowOver.comp_zero]

namespace PullbackExtensionInjective
theorem pullback_extensionByZero {U X V W : SmallScheme₂} {j : U ⟶ X} {J : D Λ X} {e₀ : DerivedArrowOver j 0 (done Λ U) J}
    (he : e₀.IsExt0) {j' : V ⟶ W} {a : V ⟶ U} {p : W ⟶ X} (sq : IsPullback j' a p j) :
    ∃ e : DerivedArrowOver j' 0 (done Λ V) ((derivedEtalePullback Λ p).obj J), e.IsExt0 ∧
      e.comp (DerivedArrowOver.cartesianArrow p J) (j' ≫ p) 0 = (DerivedArrowOver.u a).comp e₀ (j' ≫ p) 0 sq.w.symm := by
  obtain ⟨e, hew⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree p J).bij j' (j' ≫ p) rfl 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.u a).comp e₀ (j' ≫ p) 0 sq.w.symm)
  dsimp only at hew
  have hc : e.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hew]; exact (DerivedArrowOver.cst_isCartesianOfDegree _).comp he.1 _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  refine ⟨e, ⟨hc, ?_⟩, hew⟩
  have hr : (Set.range j')ᶜ ⊆ p ⁻¹' (Set.range j)ᶜ := by
    rintro w hw ⟨u, hu⟩
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := j) w u hu.symm
    exact hw ⟨sq.isoPullback.inv z, by rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_fst, hz]⟩
  exact cpt_vanOn_mono (res_vanOn_pull (DerivedArrowOver.cart_isCartesianOfDegree p J) he.2) hr

theorem pull_rel {U X UO XO UK XK : SmallScheme₂} {j : U ⟶ X} {J : D Λ X} {e₀ : DerivedArrowOver j 0 (done Λ U) J}
    {aU : UO ⟶ U} {aX : XO ⟶ X} {jO : UO ⟶ XO} (sqO : IsPullback jO aU aX j)
    {eO : DerivedArrowOver jO 0 (done Λ UO) ((derivedEtalePullback Λ aX).obj J)}
    (wO : eO.comp (DerivedArrowOver.cartesianArrow aX J) (jO ≫ aX) 0 = (DerivedArrowOver.u aU).comp e₀ (jO ≫ aX) 0 sqO.w.symm)
    {g : UK ⟶ UO} {gX : XK ⟶ XO} {jK : UK ⟶ XK} (sqK : IsPullback jK g gX jO)
    {eK : DerivedArrowOver jK 0 (done Λ UK) ((derivedEtalePullback Λ (gX ≫ aX)).obj J)}
    (wK : eK.comp (DerivedArrowOver.cartesianArrow (gX ≫ aX) J) (jK ≫ gX ≫ aX) 0 =
      (DerivedArrowOver.u (g ≫ aU)).comp e₀ (jK ≫ gX ≫ aX) 0 (sqK.paste_vert sqO).w.symm) :
    eK.comp (DerivedArrowOver.tr J gX aX (gX ≫ aX) rfl) (jK ≫ gX) 0 = (DerivedArrowOver.u g).comp eO (jK ≫ gX) 0 sqK.w.symm := by
  apply ((DerivedArrowOver.cart_isCartesianOfDegree aX J).bij (jK ≫ gX) (jK ≫ gX ≫ aX) (Category.assoc _ _ _) 0 0 (add_zero 0) _).1
  dsimp only
  rw [DerivedArrowOver.comp_assoc eK _ _ rfl rfl (Category.assoc _ _ _) (add_zero 0) (add_zero 0) (add_zero 0),
    DerivedArrowOver.tr_comp_cart_eq_cart, wK,
    DerivedArrowOver.comp_assoc (DerivedArrowOver.u g) eO _ sqK.w.symm rfl (Category.assoc _ _ _) (add_zero 0) (add_zero 0) (add_zero 0), wO,
    ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u g) (DerivedArrowOver.u aU) e₀ rfl sqO.w.symm (sqK.paste_vert sqO).w.symm
      (add_zero 0) (add_zero 0) (add_zero 0), DerivedArrowOver.cst_comp]

theorem proper_base_change_closed_point {O : Type} [CommRing O] [SH O] {X X' : SmallScheme₂} {f : X ⟶ Sp O} (hf : UniversalPushforwardBaseChange Λ f)
    {f' : X' ⟶ Sp (IsLocalRing.ResidueField O)} {g : X' ⟶ X}
    (sq : IsPullback g f' f (specMapOfRingHom₂ (IsLocalRing.residue O))) : AcycMap Λ g := by
  intro M ⟨a, ha⟩
  obtain ⟨L, φ, hL, hφ⟩ := DerivedArrowOver.exists_push f M a
  obtain ⟨φ', hb⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow g M) (DerivedArrowOver.cartesianArrow _ L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h1 := hf.baseChangeAlong_of_properBaseChange _ φ' φ _ _ hb ⟨a, ha⟩ hφ
  refine DerivedArrowOver.Acyc.of_comp_right (ef := g ≫ f) rfl (add_zero 0) ?_ hφ.acyc
  rw [← hb.w]
  exact h1.acyc.comp (acycMap_spm_residue O L ⟨a, hL⟩) _ _

theorem zero_act_eq_zero₂ {X Y : SmallScheme₂} {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (c : EtaleHypercohomology L n) (h : m + n = k) :
    (0 : DerivedArrowOver f m K L).act c k h = 0 := by
  have := DerivedArrowOver.smul_act (0 : Λ) (0 : DerivedArrowOver f m K L) c h
  simpa using this

theorem inj_core [Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0)
    {U X UO XO UK XK Us Xs : SmallScheme₂} {j : U ⟶ X} {J : D Λ X} {e₀ : DerivedArrowOver j 0 (done Λ U) J}
    (he : e₀.IsExt0) (p q : ℤ) [J.IsGE p] [J.IsLE q]
    {aU : UO ⟶ U} {aX : XO ⟶ X} {jO : UO ⟶ XO} [IsOpenImmersion jO] (sqO : IsPullback jO aU aX j)
    {g : UK ⟶ UO} {gX : XK ⟶ XO} {jK : UK ⟶ XK} [IsOpenImmersion jK] (sqK : IsPullback jK g gX jO)
    {i : Us ⟶ UO} {iX : Xs ⟶ XO} {js : Us ⟶ Xs} (sqs : IsPullback js i iX jO)
    (fK : XK ⟶ Sp κ) [IsProper fK] (hP : UniversalPushforwardBaseChange Λ fK) (n : ℕ) [SmoothOfRelativeDimension n (jK ≫ fK)]
    (hs : AcycMap Λ iX) (hy : ∀ m : ℤ, Function.Surjective fun c : PullbackHypercohomologyAlong J aX m => c.res gX (gX ≫ aX))
    (hg : (DerivedArrowOver.u g : DerivedArrowOver g 0 (done Λ UK) _).IsPush) (b : ℤ) : Function.Injective (puL Λ i b) := by
  refine (injective_iff_map_eq_zero (puL Λ i b)).2 fun x hx => ?_
  obtain ⟨eO, heO, wO⟩ := pullback_extensionByZero he sqO
  obtain ⟨eK, heK, wK⟩ := pullback_extensionByZero he (sqK.paste_vert sqO)
  obtain ⟨es, hes, ws⟩ := pullback_extensionByZero heO sqs
  have rK := pull_rel sqO wO sqK wK
  generalize hcK : DerivedArrowOver.tr J gX aX (gX ≫ aX) rfl = cK at rK
  have cKc : cK.IsCartesianOfDegree := hcK ▸ DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _
  obtain ⟨x', hx', -⟩ := existsUnique_cartesian_comp_eq_of_ext0 heO eO heO.1 b x
  have hx2 : (DerivedArrowOver.u i : DerivedArrowOver i 0 (done Λ Us) _).comp x i b = 0 := by
    have hx1 : (DerivedArrowOver.u i : DerivedArrowOver i 0 (done Λ Us) _).act x b = 0 := hx
    rw [← DerivedArrowOver.act_comp_u, hx1, DerivedArrowOver.zero_comp]
  have hz : (DerivedArrowOver.cartesianArrow iX ((derivedEtalePullback Λ aX).obj J)).comp x' iX b = 0 := by
    refine (DerivedArrowOver.IsExt0.bij heO sqs es hes.1 b 0).unique ?_ ?_
    · rw [← DerivedArrowOver.comp_assoc es (DerivedArrowOver.cartesianArrow iX _) x' rfl (Category.comp_id iX) (Category.comp_id _) (add_zero 0) (zero_add b) (zero_add b), ws,
        DerivedArrowOver.comp_assoc (DerivedArrowOver.u i) eO x' sqs.w.symm (Category.comp_id _) (Category.comp_id _) (add_zero 0) (zero_add b) (zero_add b), hx',
        ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u i) x eO (Category.comp_id _) (Category.id_comp _) sqs.w.symm (zero_add b) (add_zero b)
          (add_zero b), hx2, DerivedArrowOver.zero_comp]
    · simp
  obtain ⟨yK, hyK⟩ := (cKc.bij (𝟙 XK) gX (Category.id_comp _) b b (add_zero b) _).2 (cK.comp x' gX b)
  dsimp only at hyK
  have hB : Bdd ((derivedEtalePullback Λ aX).obj J) := (DerivedArrowOver.cart_isCartesianOfDegree aX J).bdd ⟨p, inferInstance⟩
  have hi := hs.acyc (DerivedArrowOver.cart_isCartesianOfDegree iX ((derivedEtalePullback Λ aX).obj J)) hB
  have : ((derivedEtalePullback Λ (gX ≫ aX)).obj J).IsGE p := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree (gX ≫ aX) J) p p (add_zero p)
  have : ((derivedEtalePullback Λ (gX ≫ aX)).obj J).IsLE q := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree (gX ≫ aX) J) q q (add_zero q)
  obtain ⟨t, ht⟩ := poincare_open (d := n) hl jK fK hP heK
  have h0 : yK = 0 := by
    refine (ht _ p q heK.2 (2 * n - b) b (by omega)).1 (LinearMap.ext fun y => ?_)
    obtain ⟨c, rfl⟩ := hy _ y
    have hres : c.res gX (gX ≫ aX) = cK.act c (2 * n - b) (zero_add _) := by rw [← hcK]; rfl
    have hb : b + (2 * (n : ℤ) - b) = 2 * n := by omega
    have h1 : x'.act c (2 * n) hb = 0 := by
      refine (hi _ _ (zero_add _)).1 ?_
      dsimp only
      rw [DerivedArrowOver.act_act _ x' c (Category.comp_id _) hb (zero_add _) (zero_add b), hz, zero_act_eq_zero₂,
        ← map_zero ((DerivedArrowOver.cartesianArrow iX ((derivedEtalePullback Λ aX).obj J)).actLinearMap (2 * n) (2 * n) (zero_add _))]
      rfl
    have h2 : yK.act (cK.act c (2 * n - b) (zero_add _)) (2 * n) hb = 0 := by
      rw [DerivedArrowOver.act_act yK cK c (Category.id_comp _) (zero_add _) hb (add_zero b), hyK,
        ← DerivedArrowOver.act_act cK x' c (Category.comp_id _) hb (zero_add _) (zero_add b), h1]
      exact map_zero (cK.actLinearMap (2 * n) (2 * n) (zero_add _))
    show t (yK.act _ _ _) = t ((0 : DerivedArrowOver (𝟙 XK) b _ _).act _ _ _)
    beta_reduce
    rw [hres, h2, zero_act_eq_zero₂]
  have e1 := DerivedArrowOver.act_comp_u (DerivedArrowOver.u g : DerivedArrowOver g 0 (done Λ UK) _) x (zero_add b)
  generalize hxk : (DerivedArrowOver.u g : DerivedArrowOver g 0 (done Λ UK) _).act x b (zero_add b) = xk at e1
  have e2 : (xk.comp eK jK b).comp cK (jK ≫ gX) b = 0 := by
    rw [DerivedArrowOver.comp_assoc xk eK cK (Category.id_comp _) rfl rfl (add_zero b) (add_zero 0) (add_zero b), rK,
      ← DerivedArrowOver.comp_assoc xk (DerivedArrowOver.u g) eO (Category.id_comp _) sqK.w.symm sqK.w.symm (add_zero b) (add_zero 0) (add_zero b),
      e1, DerivedArrowOver.comp_assoc (DerivedArrowOver.u g) x eO (Category.comp_id _) (Category.id_comp _) sqK.w.symm (zero_add b) (add_zero b)
        (add_zero b), ← hx',
      ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u g) eO x' sqK.w.symm (Category.comp_id _) (Category.comp_id _) (add_zero 0) (zero_add b)
        (zero_add b), ← rK,
      DerivedArrowOver.comp_assoc eK cK x' rfl (Category.comp_id _) (Category.comp_id _) (add_zero 0) (zero_add b) (zero_add b),
      ← hyK, h0, DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero]
  have e3 : xk.comp eK jK b = 0 := by
    apply (cKc.bij jK (jK ≫ gX) rfl b b (add_zero b) _).1
    dsimp only
    rw [e2, DerivedArrowOver.zero_comp]
  have e4 : xk = 0 := by
    apply (heK.1.bij (𝟙 UK) jK (Category.id_comp _) b b (add_zero b) _).1
    dsimp only
    rw [e3, DerivedArrowOver.zero_comp]
  apply (hg.acyc b b (zero_add b)).1
  dsimp only
  rw [hxk, e4]
  exact (map_zero ((DerivedArrowOver.u g : DerivedArrowOver g 0 (done Λ UK) _).actLinearMap b b (zero_add b))).symm
end PullbackExtensionInjective
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
variable {Λ : Type} [Field Λ] {l k : ℕ}
namespace LiftPullbackSquare
theorem lift_sq {U' U X' X S' S : SmallScheme₂} {j : U ⟶ X} {f : X ⟶ S} {b : S' ⟶ S} {a : U' ⟶ U} {fU : U' ⟶ S'}
    {aX : X' ⟶ X} {fX : X' ⟶ S'} (sqU : IsPullback a fU (j ≫ f) b) (sqX : IsPullback aX fX f b) :
    ∃ j' : U' ⟶ X', IsPullback j' a aX j ∧ j' ≫ fX = fU := by
  refine ⟨sqX.lift (a ≫ j) fU (by rw [Category.assoc, sqU.w]), ?_, sqX.lift_snd _ _ _⟩
  refine IsPullback.of_right ?_ (sqX.lift_fst _ _ _) sqX.flip
  rw [sqX.lift_snd]
  exact sqU.flip
theorem exists_scheme_isPullback {X S S' : SmallScheme₂} (f : X ⟶ S) (b : S' ⟶ S) :
    ∃ (X' : SmallScheme₂) (a : X' ⟶ X) (f' : X' ⟶ S'), IsPullback a f' f b :=
  ⟨_, _, _, IsPullback.of_hasPullback f b⟩
end LiftPullbackSquare
open PullbackExtensionInjective LiftPullbackSquare in
theorem stS [Coef Λ l k] (h6 : CohomologySurjectiveOntoGenericFibre Λ l) (hJ : ∀ ⦃X U : SmallScheme₂⦄ [IsQuasiCompactSeparated X] [IsNoetherian X] (j : U ⟶ X) [IsOpenImmersion j]
    ⦃J : D Λ X⦄ (e : DerivedArrowOver j 0 (done Λ U) J), e.IsExt0 → IsConstructibleComplex J) : StS Λ l := by
  intro R K _ _ _ _ ψ hψ hl X U f hf j _ n _
  have := hf.isProper
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  obtain ⟨J, e₀, he, hge, hle⟩ := exists_isExt0 j (done Λ U)
  have : J.IsGE 0 := hge 0 inferInstance
  have : J.IsLE 0 := hle 0 inferInstance
  obtain ⟨r₀, hr₀, H⟩ := h6 R K ψ hψ hl f hf J (hJ j e₀ he)
  refine ⟨l * r₀, ?_, ?_⟩
  · intro h0
    have h1 := congrArg ψ h0
    rw [map_mul, map_natCast, map_zero] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hl h2
    · exact hr₀ (hψ (h2.trans (map_zero ψ).symm))
  intro O _ _ hO ρ hρ hu UO UK Us a fO sq g fK sqK i fs sqs
  have := hO.toSH
  have hlO : IsUnit (l : O) := by
    rw [map_mul, map_natCast] at hu
    exact isUnit_of_mul_isUnit_left hu
  have hrO : IsUnit (ρ r₀) := by
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu
  have hlK : IsUnit ((l ^ k : ℕ) : K) := by
    rw [Nat.cast_pow]
    exact (IsUnit.mk0 _ hl).pow k
  have hlO' : IsUnit ((l ^ k : ℕ) : O) := by
    rw [Nat.cast_pow]
    exact hlO.pow k
  obtain ⟨XO, aX, fX, sqX⟩ := exists_scheme_isPullback f (specMapOfRingHom₂ ρ)
  have hpO : IsProj fX := hf.bc ρ sqX
  obtain ⟨XK, gX, fXK, sqXK⟩ := exists_scheme_isPullback fX (specMapOfRingHom₂ (algebraMap O K))
  have hpK : IsProj fXK := hpO.bc _ sqXK
  obtain ⟨Xs, iX, fXs, sqXs⟩ := exists_scheme_isPullback fX (specMapOfRingHom₂ (IsLocalRing.residue O))
  obtain ⟨jO, sqO, wO⟩ := lift_sq sq sqX
  obtain ⟨jK, sqJK, wK⟩ := lift_sq (wO ▸ sqK) sqXK
  obtain ⟨js, sqJs, -⟩ := lift_sq (wO ▸ sqs) sqXs
  have : IsOpenImmersion jO := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqO.flip ‹_›
  have : IsOpenImmersion jK := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqJK.flip ‹_›
  have hsm := smoothOfRelativeDimension_isStableUnderBaseChange.{0} (n := n)
  have : SmoothOfRelativeDimension n fO := hsm.of_isPullback sq ‹_›
  have : SmoothOfRelativeDimension n fK := hsm.of_isPullback sqK ‹_›
  have : SmoothOfRelativeDimension n (jK ≫ fXK) := by rw [wK]; infer_instance
  have : Smooth fO := SmoothOfRelativeDimension.smooth n fO
  have := hpK.isProper
  have := hpO.isProper
  have : IsQuasiCompactSeparated UO := by
    have : QuasiCompact jO := MorphismProperty.of_isPullback (P := @QuasiCompact) sqO.flip inferInstance
    have : IsQuasiCompactSeparated XO := IsQuasiCompactSeparated.of_hom fX
    exact IsQuasiCompactSeparated.of_hom (jO ≫ fX)
  have hpush : (DerivedArrowOver.u g : DerivedArrowOver g 0 (done Λ UK) _).IsPush := by
    have := hO.cl
    have hi : Inv l (Sp O) := by
      have := hlO.map (Scheme.ΓSpecIso (.of O)).inv.hom
      rwa [map_natCast] at this
    refine smooth_baseChange_along hi (specMapOfRingHom₂ (algebraMap O K)) fO (DerivedArrowOver.u g) (DerivedArrowOver.u _) (DerivedArrowOver.u fK) (DerivedArrowOver.u fO)
      ⟨sqK.flip, DerivedArrowOver.cst_isCartesianOfDegree _, DerivedArrowOver.cst_isCartesianOfDegree _, ?_⟩ (bounded_single₂ _) isPush_u_spm_algebraMap_of_trait
    rw [DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]
  refine ⟨hlO, hpush, fun b => ?_⟩
  exact inj_core hl he 0 0 sqO sqJK sqJs fXK (properBaseChange_of_isProj (n := l ^ k) hlK hpK) n
    (proper_base_change_closed_point (properBaseChange_of_isProj (n := l ^ k) hlO' hpO) sqXs) (H O ρ hρ hrO aX fX sqX gX fXK sqXK) hpush b
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
variable {Λ : Type} [Field Λ] {l k : ℕ}
namespace ClopenLiftSurjective
theorem top_equiv [Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0) {U X : SmallScheme₂} (j : U ⟶ X)
    [IsOpenImmersion j] (f : X ⟶ Sp κ) [IsProper f] (hP : UniversalPushforwardBaseChange Λ f) (n : ℕ) [SmoothOfRelativeDimension n (j ≫ f)]
    {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J} (he : e.IsExt0) (p q : ℤ) [J.IsGE p] [J.IsLE q]
    (hfin : Finite (EtaleHypercohomology J (2 * n))) : Nonempty (EtaleHypercohomology (done Λ U) 0 ≃ EtaleHypercohomology J (2 * n)) := by
  obtain ⟨t, ht⟩ := poincare_open (d := n) hl j f hP he
  have h1 := ht J p q he.2 (2 * n) 0 (zero_add _)
  have h2 := key_bij_3g j J he.2 e he.1 0
  have h3 := he.1.bij (𝟙 U) j (Category.id_comp _) 0 0 (add_zero 0) (done Λ U)
  have : Module.Finite Λ (EtaleHypercohomology J (2 * n)) := Module.Finite.of_finite
  refine ⟨((Equiv.ofBijective _ h3).trans (Equiv.ofBijective _ h2).symm).trans
    ((Equiv.ofBijective _ h1).trans ?_)⟩
  exact (Module.Free.chooseBasis Λ (EtaleHypercohomology J (2 * n))).toDualEquiv.symm.toEquiv

theorem restrict_specialFibre_surjective_of_injective [Coef Λ l k] {κ κ' : Type} [Field κ] [IsAlgClosed κ] [Field κ'] [IsAlgClosed κ']
    (hl : (l : κ) ≠ 0) (hl' : (l : κ') ≠ 0)
    {U X UO XO UK XK Us Xs : SmallScheme₂} {j : U ⟶ X} {J : D Λ X} {e₀ : DerivedArrowOver j 0 (done Λ U) J}
    (he : e₀.IsExt0) (p q : ℤ) [J.IsGE p] [J.IsLE q]
    {aU : UO ⟶ U} {aX : XO ⟶ X} {jO : UO ⟶ XO} [IsOpenImmersion jO] (sqO : IsPullback jO aU aX j)
    {g : UK ⟶ UO} {gX : XK ⟶ XO} {jK : UK ⟶ XK} [IsOpenImmersion jK] (sqK : IsPullback jK g gX jO)
    {i : Us ⟶ UO} {iX : Xs ⟶ XO} {js : Us ⟶ Xs} [IsOpenImmersion js] (sqs : IsPullback js i iX jO)
    (fK : XK ⟶ Sp κ) [IsProper fK] (hP : UniversalPushforwardBaseChange Λ fK) (fs : Xs ⟶ Sp κ') [IsProper fs] (hPs : UniversalPushforwardBaseChange Λ fs) (n : ℕ)
    [SmoothOfRelativeDimension n (jK ≫ fK)] [SmoothOfRelativeDimension n (js ≫ fs)]
    (hs : AcycMap Λ iX) (hy : Function.Bijective fun c : PullbackHypercohomologyAlong J aX (2 * n) => c.res gX (gX ≫ aX))
    (hg : (DerivedArrowOver.u g : DerivedArrowOver g 0 (done Λ UK) _).IsPush)
    (hfK : Finite (EtaleHypercohomology ((derivedEtalePullback Λ (gX ≫ aX)).obj J) (2 * n)))
    (hfs : Finite (EtaleHypercohomology ((derivedEtalePullback Λ iX).obj ((derivedEtalePullback Λ aX).obj J)) (2 * n)))
    (hi : Function.Injective (puL Λ i 0)) : Function.Surjective (puL Λ i 0) := by
  obtain ⟨eO, heO, -⟩ := PullbackExtensionInjective.pullback_extensionByZero he sqO
  obtain ⟨eK, heK, -⟩ := PullbackExtensionInjective.pullback_extensionByZero he (sqK.paste_vert sqO)
  obtain ⟨es, hes, -⟩ := PullbackExtensionInjective.pullback_extensionByZero heO sqs
  have hB : Bdd ((derivedEtalePullback Λ aX).obj J) := (DerivedArrowOver.cart_isCartesianOfDegree aX J).bdd ⟨p, inferInstance⟩
  have : ((derivedEtalePullback Λ (gX ≫ aX)).obj J).IsGE p := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree (gX ≫ aX) J) p p (add_zero p)
  have : ((derivedEtalePullback Λ (gX ≫ aX)).obj J).IsLE q := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree (gX ≫ aX) J) q q (add_zero q)
  have : ((derivedEtalePullback Λ aX).obj J).IsGE p := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree aX J) p p (add_zero p)
  have : ((derivedEtalePullback Λ aX).obj J).IsLE q := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree aX J) q q (add_zero q)
  have : ((derivedEtalePullback Λ iX).obj ((derivedEtalePullback Λ aX).obj J)).IsGE p := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree iX _) p p (add_zero p)
  have : ((derivedEtalePullback Λ iX).obj ((derivedEtalePullback Λ aX).obj J)).IsLE q := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree iX _) q q (add_zero q)
  obtain ⟨E₁⟩ := top_equiv hl jK fK hP n heK p q hfK
  obtain ⟨E₂⟩ := top_equiv hl' js fs hPs n hes p q hfs
  have E₃ := Equiv.ofBijective _ (hs.acyc (DerivedArrowOver.cart_isCartesianOfDegree iX ((derivedEtalePullback Λ aX).obj J)) hB (2 * n) (2 * n) (zero_add _))
  have E₄ := Equiv.ofBijective _ hy
  have E₅ := Equiv.ofBijective _ (hg.acyc 0 0 (zero_add 0))
  have E : EtaleHypercohomology (done Λ UO) 0 ≃ EtaleHypercohomology (done Λ Us) 0 :=
    (E₅.trans (E₁.trans (E₄.symm.trans (E₃.trans E₂.symm))))
  have : Finite (EtaleHypercohomology (done Λ Us) 0) := (Equiv.finite_iff E₂).2 hfs
  have : Finite (EtaleHypercohomology (done Λ UO) 0) := (Equiv.finite_iff E).2 ‹_›
  exact (Finite.injective_iff_surjective_of_equiv E).1 hi

theorem lift_clopen {Us UO : SmallScheme₂} (i : Us ⟶ UO) (h : Function.Surjective (puL Λ i 0)) (C : Set Us)
    (hC : IsClopen C) : ∃ C' : Set UO, IsClopen C' ∧ i ⁻¹' C' = C := by
  obtain ⟨c, hc⟩ := h ((lcEquiv Us (ModuleCat.of Λ Λ)).symm (LocallyConstant.charFn (ModuleCat.of Λ Λ) hC))
  refine ⟨{x | lcEquiv UO (ModuleCat.of Λ Λ) c x = (1 : Λ)},
    (lcEquiv UO (ModuleCat.of Λ Λ) c).isLocallyConstant.isClopen_fiber _, ?_⟩
  ext x
  have h1 := lcEquiv_act i (ModuleCat.of Λ Λ) c x
  have h2 : (DerivedArrowOver.cst i (ModuleCat.of Λ Λ)).act c 0 =
      (lcEquiv Us (ModuleCat.of Λ Λ)).symm (LocallyConstant.charFn (ModuleCat.of Λ Λ) hC) := hc
  rw [h2, LinearEquiv.apply_symm_apply] at h1
  show lcEquiv UO (ModuleCat.of Λ Λ) c (i x) = (1 : Λ) ↔ x ∈ C
  rw [← h1]
  exact LocallyConstant.charFn_eq_one (Y := Λ) x hC
end ClopenLiftSurjective
open PullbackExtensionInjective LiftPullbackSquare ClopenLiftSurjective in
theorem stSc [Coef Λ l k] (h6 : LocalRingGenericCohomology Λ l) (hS : StS Λ l) (hF : StFin Λ l) (cd : ConstructibleComplexCalculus Λ) : StSc l := by
  intro R K _ _ _ _ ψ hψ hlR hζ X U f hf j _ n _
  have := hf.isProper
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  have hlK : (l : K) ≠ 0 := by
    have := (hlR.map ψ).ne_zero
    rwa [map_natCast] at this
  have : CompactSpace U := by
    have h1 : IsCompact (Set.range j) := TopologicalSpace.NoetherianSpace.isCompact _
    exact isCompact_univ_iff.1 (j.isOpenEmbedding.isCompact_iff.2 (by simpa using h1))
  obtain ⟨J, e₀, he, hge, hle⟩ := exists_isExt0 j (done Λ U)
  have : J.IsGE 0 := hge 0 inferInstance
  have : J.IsLE 0 := hle 0 inferInstance
  have hJ : IsConstructibleComplex J := cd.ext0 j e₀ he (cd.done U)
  obtain ⟨r₁, hr₁, H⟩ := h6 R K ψ hψ hlR hζ f hf J hJ
  obtain ⟨r₂, hr₂, S⟩ := hS R K ψ hψ hlK f hf j n
  refine ⟨r₁ * r₂, ?_, ?_⟩
  · intro h0
    have h1 := congrArg ψ h0
    rw [map_mul, map_zero] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hr₁ (hψ (h2.trans (map_zero ψ).symm))
    · exact hr₂ (hψ (h2.trans (map_zero ψ).symm))
  intro O _ _ hO ρ hρ hu UO Us a fO sq i fs sqs C hC
  have := hO.toSH
  have := hO.cl'
  have hu₁ : IsUnit (ρ r₁) := by
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  have hu₂ : IsUnit (ρ r₂) := by
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu
  obtain ⟨UK, g, fK, sqK⟩ := exists_scheme_isPullback fO (specMapOfRingHom₂ (algebraMap O K))
  obtain ⟨hlO, hpush, hinj⟩ := S O ρ hρ hu₂ a fO sq g fK sqK i fs sqs
  have hls : (l : IsLocalRing.ResidueField O) ≠ 0 := by
    have := (hlO.map (IsLocalRing.residue O)).ne_zero
    rwa [map_natCast] at this
  have hlK' : IsUnit ((l ^ k : ℕ) : K) := by
    rw [Nat.cast_pow]
    exact (IsUnit.mk0 _ hlK).pow k
  have hlO' : IsUnit ((l ^ k : ℕ) : O) := by
    rw [Nat.cast_pow]
    exact hlO.pow k
  have hls' : IsUnit ((l ^ k : ℕ) : IsLocalRing.ResidueField O) := by
    rw [Nat.cast_pow]
    exact (IsUnit.mk0 _ hls).pow k
  obtain ⟨XO, aX, fX, sqX⟩ := exists_scheme_isPullback f (specMapOfRingHom₂ ρ)
  have hpO : IsProj fX := hf.bc ρ sqX
  obtain ⟨XK, gX, fXK, sqXK⟩ := exists_scheme_isPullback fX (specMapOfRingHom₂ (algebraMap O K))
  have hpK : IsProj fXK := hpO.bc _ sqXK
  obtain ⟨Xs, iX, fXs, sqXs⟩ := exists_scheme_isPullback fX (specMapOfRingHom₂ (IsLocalRing.residue O))
  have hps : IsProj fXs := hpO.bc _ sqXs
  obtain ⟨jO, sqO, wO⟩ := lift_sq sq sqX
  obtain ⟨jK, sqJK, wK⟩ := lift_sq (wO ▸ sqK) sqXK
  obtain ⟨js, sqJs, wS⟩ := lift_sq (wO ▸ sqs) sqXs
  have : IsOpenImmersion jO := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqO.flip ‹_›
  have : IsOpenImmersion jK := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqJK.flip ‹_›
  have : IsOpenImmersion js := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqJs.flip ‹_›
  have hsm := smoothOfRelativeDimension_isStableUnderBaseChange.{0} (n := n)
  have : SmoothOfRelativeDimension n fO := hsm.of_isPullback sq ‹_›
  have : SmoothOfRelativeDimension n fK := hsm.of_isPullback sqK ‹_›
  have : SmoothOfRelativeDimension n fs := hsm.of_isPullback sqs ‹_›
  have : SmoothOfRelativeDimension n (jK ≫ fXK) := by rw [wK]; infer_instance
  have : SmoothOfRelativeDimension n (js ≫ fXs) := by rw [wS]; infer_instance
  have := hpK.isProper
  have := hpO.isProper
  have := hps.isProper
  have qa : QuasiCompact aX := MorphismProperty.of_isPullback (P := @QuasiCompact) sqX.flip inferInstance
  have qg : QuasiCompact gX := MorphismProperty.of_isPullback (P := @QuasiCompact) sqXK.flip inferInstance
  have qi : QuasiCompact iX := MorphismProperty.of_isPullback (P := @QuasiCompact) sqXs.flip inferInstance
  have cO : IsConstructibleComplex ((derivedEtalePullback Λ aX).obj J) := cd.cart aX (DerivedArrowOver.cartesianArrow aX J) (DerivedArrowOver.cart_isCartesianOfDegree aX J) hJ
  have cK : IsConstructibleComplex ((derivedEtalePullback Λ (gX ≫ aX)).obj J) := cd.cart (gX ≫ aX) (DerivedArrowOver.cartesianArrow _ J) (DerivedArrowOver.cart_isCartesianOfDegree _ J) hJ
  have cs : IsConstructibleComplex ((derivedEtalePullback Λ iX).obj ((derivedEtalePullback Λ aX).obj J)) := cd.cart iX (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) cO
  exact lift_clopen i (restrict_specialFibre_surjective_of_injective hlK hls he 0 0 sqO sqJK sqJs fXK (properBaseChange_of_isProj (n := l ^ k) hlK' hpK)
    fXs (properBaseChange_of_isProj (n := l ^ k) hls' hps) n (proper_base_change_closed_point (properBaseChange_of_isProj (n := l ^ k) hlO' hpO) sqXs)
    (H O ρ hρ hu₁ aX fX sqX gX fXK sqXK (2 * n)) hpush (hF K hlK fXK hpK _ cK _)
    (hF _ hls fXs hps _ cs _) (hinj 0)) C hC
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
variable (Λ : Type) [Field Λ]
theorem noe : ConstructibleIffNoetherian Λ := constructible_iff_noetherian_of_split (Λ := Λ) split (fam Λ) (basic Λ) (union Λ)
theorem cd : ConstructibleComplexCalculus Λ := constructibleComplexCalculus_of_noetherian (Λ := Λ) (basic Λ) (noe Λ) (noetherianObject_local Λ)
theorem pushFin : StPushFin Λ := pushFin_of (Λ := Λ) (cd Λ) (pushFin_sh (Λ := Λ) split (basic Λ) (noe Λ))
theorem pt : StPt Λ := pt_of (Λ := Λ) (basic Λ) (cd Λ)
theorem f1a : ConstructibleImpliesCompact Λ := constructibleImpliesCompact_of (Λ := Λ) (gen Λ) (noe Λ) (cd Λ)
theorem f1b : BoundedCompactConstructible Λ := boundedCompactConstructible_of (Λ := Λ) (union Λ) (basic Λ) (cd Λ) (f1a Λ)
theorem limHom : StLimHom Λ := limHom_of (Λ := Λ) (gen Λ) (noe Λ) (cd Λ)
theorem spread : StSpread Λ := spread_of (Λ := Λ) split (fam Λ)
theorem closedPointSupportedSheaves_holds : ClosedPointSupportedSheaves Λ := closedPointSupport_of_union_of_spread (Λ := Λ) (union Λ) (basic Λ) (cd Λ) (noe Λ) (spread Λ)
variable (l : ℕ) [Coef Λ l 1]
theorem projectiveLine_finiteness : ProjectiveLineFiniteness Λ l := projectiveLine_finiteness_of_compact (Λ := Λ) (l := l) (cd Λ) (f1a Λ) (f1b Λ)
theorem f2 : ProperPushforwardConstructible Λ l := f2_of (Λ := Λ) (l := l) (basic Λ) (noe Λ) (cd Λ) (pushFin Λ) (projectiveLine_finiteness Λ l)
theorem fin : StFin Λ l := fin_of (Λ := Λ) (l := l) (pt Λ) (f2 Λ l)
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
variable (Λ : Type) [Field Λ] (l : ℕ) [Coef Λ l 1]
theorem mainU : StU Λ l := stU (Λ := Λ) (k := 1)
theorem mainL6 : CohomologySurjectiveOntoGenericFibre Λ l := cohomologySurjectiveOntoGenericFibre_of_constructible (k := 1) (fin Λ l) fun X Y _ _ f K hK =>
  have : QuasiCompact f := by
    have : QuasiCompact (f ≫ terminal.from Y) := by rw [terminal.comp_from]; infer_instance
    have : IsSeparated (terminal.from Y) := (IsQuasiCompactSeparated.sep (X := Y)).isSeparated_terminal_from
    exact .of_comp f (terminal.from Y)
  (cd Λ).cart f (DerivedArrowOver.cartesianArrow f K) (DerivedArrowOver.cart_isCartesianOfDegree f K) hK
theorem mainS : StS Λ l := stS (k := 1) (mainL6 Λ l) fun _ U _ _ j _ _ e he =>
  have : CompactSpace U := by
    have := j.isOpenEmbedding.isInducing.noetherianSpace
    infer_instance
  (cd Λ).ext0 j e he ((cd Λ).done U)
theorem localRing_cohomology_eq_generic : LocalRingGenericCohomology Λ l := localRingGenericCohomology_of_spread (k := 1) (f2 Λ l) (cd Λ) (spread Λ) (pt Λ)
include Λ in
theorem mainSc : StSc l := stSc (Λ := Λ) (k := 1) (localRing_cohomology_eq_generic Λ l) (mainS Λ l) (fin Λ l) (cd Λ)
omit Λ in
theorem coef_zmod_prime (p : ℕ) [h : Fact p.Prime] : Coef (ZMod p) p 1 := ⟨h.out, one_pos, ⟨ZMod.ringEquivCongr (pow_one p).symm⟩⟩
omit Λ in
theorem clopen (p : ℕ) (h : p.Prime) : StSc p :=
  have : Fact p.Prime := ⟨h⟩
  have := coef_zmod_prime p
  mainSc (ZMod p) p
end EtaleDuality
end
end
