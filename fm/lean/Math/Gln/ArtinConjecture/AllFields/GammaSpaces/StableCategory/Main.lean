import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.SuspensionCofibre
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.Chains
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.InvertEndofunctor
import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopyCategory.EilenbergMacLane
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.Defs
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

namespace StableCategory
variable (p : ℕ) [Fact p.Prime] (I : Type) [SmallCategory I]

lemma derivedChains_eq_comp_complexToDerived (R : Type) [CommRing R] : chD R I = each I (ch R) ⋙ complexToDerived R I := by
  unfold chD toD ch
  generalize stableSimplicialChains R = F
  generalize alternatingFaceMapComplex (ModuleCat.{0} R) = G
  generalize complexToDerived R I = K
  rfl

omit [Fact p.Prime] in
lemma fac : toHo p I ⋙ homotopyChains p I = each I (ch (ZMod p)) ⋙ complexToDerived _ I := (Localization.Construction.fac _ _).trans (derivedChains_eq_comp_complexToDerived I _)

variable {p I}

omit [Fact p.Prime] in
lemma isIso_iff {X Y : I ⥤ GSp} (f : X ⟶ Y) : IsIso ((toHo p I).map f) ↔ stableHomologyEquivalences p I f := by
  have key (L : (I ⥤ GSp) ⥤ HomotopyCategoryOfSpectra p I) (G) (F : GSp ⥤ _) (e : L ⋙ G = each I F ⋙ complexToDerived (ZMod p) I) (_ : IsIso (L.map f)) (i : I) :
      QuasiIso (F.map (f.app i)) :=
    (isIso_complexToDerived_iff _ _ ((each I F).map f)).1 ((NatIso.isIso_map_iff (eqToIso e) f).1 (G.map_isIso (L.map f))) i
  exact ⟨key _ _ _ (fac p I), Localization.inverts (toHo p I) (stableHomologyEquivalences p I) f⟩

lemma loc (c : Cones (I ⥤ GSp)) (z : ∀ X i, Acyclic (ZMod p) ((c.K.obj X).obj i)) : c.Loc (toHo p I) where
  pt := ((isZero_toHo_iff (𝟙_ _)).2 fun _ => acyclic_unit _).of_iso
    ((toHo p I).mapIso (terminalIsoIsTerminal CartesianMonoidalCategory.isTerminalTensorUnit))
  zero X := (isZero_toHo_iff _).2 (z X)
  po s := by
    simp only [isIso_iff]
    exact ⟨fun h i => (isEqv_pushout _ (s.app i)).1.1 (h i), fun h i => (isEqv_pushout _ (s.app i)).2.1 (h i)⟩
  roof φ := by
    obtain ⟨Z, f, s, _, hs, w⟩ := exists_roof φ
    exact ⟨Z, f, s, by rw [← coprod.inr_desc f s]; infer_instance, (isIso_iff _).2 hs, w⟩
  htpy f g e := by
    obtain ⟨E, Z, i, j, r, s, h, _, hi, hj, hr, hs, -, w⟩ := (toHo_map_eq_iff f g).1 e
    exact ⟨E, Z, i, j, r, s, h, by rw [← coprod.inl_desc i j]; infer_instance, hi, hj, (isIso_iff _).2 hr, (isIso_iff _).2 hs, w⟩

variable (p I) in
lemma exists_cones : ∃ c : Cones (I ⥤ GSp), c.Loc (toHo p I) := by
  obtain ⟨η, hη⟩ := exists_toSusp (ZMod p)
  obtain ⟨K, k, -, -, -, h⟩ := exists_seq (ZMod p) 0
  exact ⟨.ofMono (K := each I K) ((Functor.whiskeringRight I _ _).map (η ≫ k)) fun X => (NatTrans.mono_iff_mono_app _).2 fun i =>
    mono_comp' (hη (X.obj i)).1 (h (X.obj i)).1, loc _ fun X i => (h (X.obj i)).2⟩

variable {c : Cones (I ⥤ GSp)}

lemma susp_succ (l : c.Loc (toHo p I)) (n : ℕ) : Nonempty (each I (susp (n + 1)) ⋙ toHo p I ≅ each I (susp n) ⋙ c.S ⋙ toHo p I) := by
  have := exists_seq (ZMod p) n
  generalize susp n = A, susp (n + 1) = B at *
  obtain ⟨K, k, q, b, s, h⟩ := this
  let w := Functor.whiskeringRight I GSp GSp
  exact l.nonempty_iso (k := w.map k) (t := w.map (toPt A)) (q := w.map q) (b := w.map b)
    (.of_forall_isPushout_app fun X => .of_forall_isPushout_app fun i => s.app (X.obj i))
    (fun X => (NatTrans.mono_iff_mono_app _).2 fun i => (h (X.obj i)).1)
    (fun _ => CartesianMonoidalCategory.isTerminalTensorUnit (C := I ⥤ GSp)) fun X => (isZero_toHo_iff _).2 fun i => (h (X.obj i)).2

variable (I) in
lemma exists_complex_functor_comp_derived (R : Type) [CommRing R] (F : GSp ⥤ ChainComplex (ModuleCat.{0} R) ℕ) [F.PreservesMonomorphisms]
    [PreservesColimitsOfShape WalkingSpan F] : ∃ E : (I ⥤ GSp) ⥤ CochainComplex (I ⥤ ModuleCat.{0} R) ℤ,
      E.PreservesMonomorphisms ∧ PreservesColimitsOfShape WalkingSpan E ∧ each I F ⋙ complexToDerived R I = E ⋙ DerivedCategory.Q := by
  obtain ⟨_, _⟩ := pack_exact R I (.down ℕ)
  obtain ⟨_, _⟩ := extend_exact (A := I ⥤ ModuleCat.{0} R) ComplexShape.embeddingDownNat
  have : (each I F).PreservesMonomorphisms := ⟨fun f _ => (NatTrans.mono_iff_mono_app _).2 fun i => F.map_mono (f.app i)⟩
  exact ⟨each I F ⋙ pack R I _ ⋙ ComplexShape.embeddingDownNat.extendFunctor _, inferInstance, inferInstance, rfl⟩

lemma derived_complex_isLE_zero {R : Type} [CommRing R] {T : Type*} [Category* T] {L : (I ⥤ GSp) ⥤ T} {G} {F : GSp ⥤ _}
    (e : L ⋙ G = each I F ⋙ complexToDerived R I) (X : I ⥤ GSp) : (G.obj (L.obj X)).IsLE 0 ∧
      ((G.obj (L.obj X)).IsLE (-1) → ∀ i, IsZero ((F ⋙ HomologicalComplex.homologyFunctor _ _ 0).obj (X.obj i))) := by
  rw [show G.obj (L.obj X) = DerivedCategory.Q.obj (((pack R I _).obj (X ⋙ F)).extend ComplexShape.embeddingDownNat) from
    Functor.congr_obj e X]
  refine ⟨inferInstance, fun h i => ?_⟩
  rw [DerivedCategory.isLE_Q_obj_iff, CochainComplex.isLE_iff] at h
  have := (HomologicalComplex.extend_exactAt_iff _ ComplexShape.embeddingDownNat (j := 0) (j' := 0) rfl).1 (h 0 (by omega))
  exact HomologicalComplex.ExactAt.isZero_homology (K := F.obj (X.obj i)) (ShortComplex.Exact.map this ((evaluation _ _).obj i))

open DerivedCategory.TStructure in
lemma hull_range {R : Type} [CommRing R] {C : Type 1} [Category.{1} C] [Preadditive C] {F : C ⥤ C} {G : C ⥤ D R I}
    {θ : F ⋙ G ≅ G ⋙ shiftFunctor _ (1 : ℤ)} (U : Hull θ) (h0 : ∀ X, (G.obj X).IsLE 0) (h1 : ∀ X, (G.obj X).IsLE (-1) → F.essImage X)
    (A : U.T) : (∃ n, (U.ch.obj A).IsLE n) ∧ ((U.ch.obj A).IsLE 0 ↔ U.ι.essImage A) := by
  have i {n : ℤ} {X} (e : U.ι.obj X ≅ A⟦n⟧) : G.obj X ≅ (U.ch.obj A)⟦n⟧ := (U.e.app X).symm ≪≫ U.ch.mapIso e ≪≫ (U.ch.commShiftIso n).app A
  obtain ⟨n, X, ⟨e⟩⟩ := U.ess A
  refine ⟨⟨n, ?_⟩, fun h => ?_, fun ⟨Y, ⟨u⟩⟩ => t.isLE_of_iso ((U.e.app Y).symm ≪≫ U.ch.mapIso u) 0⟩
  · have := t.isLE_of_iso (i e) 0
    exact t.isLE_of_shift _ n n 0 (by omega)
  · induction n generalizing X with
    | zero => exact ⟨X, ⟨e ≪≫ (shiftFunctorZero U.T ℤ).app A⟩⟩
    | succ n ih =>
      have := t.isLE_shift (U.ch.obj A) 0 (n + 1 : ℕ) (-(n + 1 : ℕ)) (by omega)
      have := t.isLE_of_iso (i e).symm (-(n + 1 : ℕ))
      obtain ⟨Y, ⟨u⟩⟩ := h1 X (t.isLE_of_le _ (-(n + 1 : ℕ)) (-1) (by omega))
      exact ih Y ((shiftFunctor U.T (1 : ℤ)).preimageIso
        ((U.σ.app Y).symm ≪≫ U.ι.mapIso u ≪≫ e ≪≫ (shiftFunctorAdd U.T (n : ℤ) 1).app A))

section
variable {C T T' : Type*} [Category* C] [Category* T] [Category* T'] {L : C ⥤ T} {S : C ⥤ C} (A : ℕ → C ⥤ C) (η : 𝟭 C ⟶ A 0)
  (hη : ∀ X, IsIso (L.map (η.app X))) (s : ∀ n, Nonempty (A (n + 1) ⋙ L ≅ A n ⋙ S ⋙ L))
include hη s

lemma iso_one {G : T ⥤ T'} [G.ReflectsIsomorphisms] {E : T' ⥤ T'} (θ : S ⋙ L ⋙ G ≅ (L ⋙ G) ⋙ E) : Nonempty (S ⋙ L ≅ A 1 ⋙ L) := by
  have : IsIso (Functor.whiskerRight η (S ⋙ L)) := (NatTrans.isIso_iff_isIso_app _).2 fun X =>
    (isIso_iff_of_reflects_iso _ G).1 ((NatIso.isIso_map_iff θ (η.app X)).2 ((G ⋙ E).map_isIso (L.map (η.app X))))
  exact ⟨(asIso (Functor.whiskerRight η (S ⋙ L)) ≪≫ (s 0).some.symm :)⟩

lemma iso_all [HasShift T' ℤ] {F : T ⥤ T} {ι : T ⥤ T'} (e : S ⋙ L ≅ L ⋙ F) (σ : F ⋙ ι ≅ ι ⋙ shiftFunctor T' (1 : ℤ)) (n : ℕ) :
    Nonempty (A n ⋙ L ⋙ ι ≅ L ⋙ ι ⋙ shiftFunctor T' (n : ℤ)) := by
  induction n with
  | zero =>
    have : IsIso (Functor.whiskerRight η L) := (NatTrans.isIso_iff_isIso_app _).2 hη
    exact ⟨(Functor.isoWhiskerRight (asIso (Functor.whiskerRight η L)).symm ι ≪≫
      Functor.isoWhiskerLeft (L ⋙ ι) (shiftFunctorZero T' ℤ).symm :)⟩
  | succ n ih =>
    have a := Functor.isoWhiskerRight ((s n).some ≪≫ Functor.isoWhiskerLeft (A n) e) ι
    have b := Functor.isoWhiskerLeft (A n ⋙ L) σ
    have c := Functor.isoWhiskerRight ih.some (shiftFunctor T' (1 : ℤ))
    have d := Functor.isoWhiskerLeft (L ⋙ ι) (shiftFunctorAdd T' (n : ℤ) 1).symm
    exact ⟨a ≪≫ b ≪≫ c ≪≫ d⟩
end

variable (p I) in
theorem nonempty_stab : Nonempty (Stab p I) := by
  obtain ⟨_⟩ := nonempty_preadditive (p := p) (I := I)
  have : HasFiniteProducts (HomotopyCategoryOfSpectra p I) := hasFiniteProducts_of_hasProducts.{0} _
  obtain ⟨c, l⟩ := exists_cones p I
  have := l.pt.hasZeroObject
  have : (homotopyChains p I).Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨E, _, _, hE⟩ := exists_complex_functor_comp_derived I (ZMod p) (ch _)
  obtain ⟨θ, hθ⟩ := c.exists_theta E _ ((fac p I).trans hE) ((homotopyChains p I).map_isZero l.pt) fun X => (homotopyChains p I).map_isZero (l.zero X)
  obtain ⟨F, ⟨f⟩, _, _, ess⟩ := exists_suspHo (p := p) (I := I)
  obtain ⟨η, hη⟩ : ∃ η : 𝟭 _ ⟶ each I (susp 0), ∀ X, IsIso ((toHo p I).map (η.app X)) := by
    obtain ⟨η, h⟩ := exists_toSusp (ZMod p)
    exact ⟨(Functor.whiskeringRight I _ _).map η, fun X => (isIso_iff _).2 fun i => (h (X.obj i)).2⟩
  have e := (iso_one (fun n => each I (susp n)) η hη (susp_succ l) θ).some ≪≫ f.symm
  obtain ⟨θ', h⟩ := l.exists_pretriangulated (stableHomologyEquivalences p I) e θ hθ
  obtain ⟨U⟩ := nonempty_hull θ'
  obtain ⟨_, _, tri⟩ := h U
  have surj : Function.Surjective (toHo p I).obj := (Localization.Construction.objEquiv (stableHomologyEquivalences p I)).surjective
  have r := hull_range U (surj.forall.2 fun X => (derived_complex_isLE_zero (fac p I) X).1) (surj.forall.2 fun X h => ess X ((derived_complex_isLE_zero (fac p I) X).2 h))
  exact ⟨{ T := U.T, ι := U.ι, ch := U.ch, chIso := U.e
           suspIso n := (iso_all (fun n => each I (susp n)) η hη (susp_succ l) e U.σ n).some
           bounded A := (r A).1
           connective A := (r A).2.trans surj.exists
           triangle s z := tri s ((isZero_toHo_iff _).2 z) }⟩

end StableCategory
end ArtinAllFields.GammaSpaceModel
