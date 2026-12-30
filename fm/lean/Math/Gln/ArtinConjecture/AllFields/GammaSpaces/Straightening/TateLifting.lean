import Gln.ArtinConjecture.AllFields.GammaSpaces.AdamsTower.Existence
import Gln.ArtinConjecture.AllFields.GammaSpaces.TateEquivalence.TwistedHom
import Gln.ArtinConjecture.AllFields.GammaSpaces.TateEquivalence.TwistedChains
import Gln.ArtinConjecture.AllFields.GammaSpaces.FiniteProjectiveDimension.Cones
import Gln.ArtinConjecture.AllFields.GammaSpaces.FiniteProjectiveDimension.Criteria
import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.WreathProduct
open CategoryTheory Limits Pretriangulated Triangulated
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.SphereStraightening

section
variable {T B C : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] [Category* B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]

lemma van_cone (t : TStructure B) {S : Triangle B} (hS : S ∈ distTriang B) {a : ℤ}
    (h : ∀ x, t.IsGE x a → Function.Bijective fun g : x ⟶ S.obj₁ => g ≫ S.mor₁) {x : B} (hx : t.IsGE x a) : AdamsTower.Van x S.obj₃ 0 := by
  have ge (x) (_ : t.IsGE x a) (n : ℤ) (hn : 0 ≤ n) : t.IsGE (x⟦-n⟧) a :=
    have := t.isGE_shift x a (-n) (a + n)
    t.isGE_of_ge _ a (a + n)
  have sh {x y : B} (n : ℤ) (φ : x ⟶ y⟦n⟧) : ∃ ψ : x⟦-n⟧ ⟶ y, φ = (shiftNegShift x n).inv ≫ ψ⟦n⟧' :=
    ((shiftFunctor B n).map_surjective ((shiftNegShift x n).hom ≫ φ)).imp fun _ e => (Iso.eq_inv_comp _).2 e.symm
  have k (x) (hx : t.IsGE x a) (φ : x ⟶ S.obj₃) : φ = 0 := by
    obtain ⟨ψ, e⟩ := sh 1 (φ ≫ S.mor₃)
    have : ψ ≫ S.mor₁ = 0 := (shiftFunctor B (1 : ℤ)).zero_of_map_zero _ <| zero_of_epi_comp (shiftNegShift x (1 : ℤ)).inv <| by
      rw [Functor.map_comp, ← reassoc_of% e, comp_distTriang_mor_zero₃₁ _ hS, comp_zero]
    obtain rfl : ψ = 0 := (h _ (ge x hx 1 zero_le_one)).1 (this.trans zero_comp.symm)
    obtain ⟨g, rfl⟩ := S.coyoneda_exact₃ hS φ (by rw [e, Functor.map_zero, comp_zero])
    obtain ⟨g, rfl⟩ := (h x hx).2 g
    rw [Category.assoc, comp_distTriang_mor_zero₁₂ _ hS, comp_zero]
  intro n hn φ
  obtain ⟨ψ, rfl⟩ := sh n φ
  rw [k _ (ge x hx n hn) ψ, Functor.map_zero, comp_zero]

lemma lift_aux {A : Type*} [Category* A] {t : TStructure C} {F : T ⥤ C} [F.CommShift ℤ] [F.IsTriangulated] [F.ReflectsIsomorphisms]
    (fr : AdamsTower.Frame t F) (L : A ⥤ T) (le : ∀ X, t.IsLE (F.obj (L.obj X)) 0) {K : A ⥤ C} (e : L ⋙ F ≅ K) {G : A ⥤ B} {U : B ⥤ C}
    [U.CommShift ℤ] [U.IsTriangulated] (η : K ⟶ G ⋙ U) {X Y Z : A} (f : Y ⟶ Z)
    (adj : ∀ M, Function.Bijective fun g : G.obj X ⟶ M => η.app X ≫ U.map g) (_ : IsIso (η.app Y)) (_ : IsIso (η.app Z))
    (t' : TStructure B) {a : ℤ} (hX : t'.IsGE (G.obj X) a) (h : ∀ x, t'.IsGE x a → Function.Bijective fun g : x ⟶ G.obj Y => g ≫ G.map f)
    (φ : L.obj X ⟶ L.obj Z) : ∃ ψ, φ = ψ ≫ L.map f := by
  obtain ⟨N, u, v, hN⟩ := distinguished_cocone_triangle (L.map f)
  obtain ⟨M, u', v', hM⟩ := distinguished_cocone_triangle (G.map f)
  have i : F.obj N ≅ U.obj M := Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ (F.map_distinguished _ hN) (U.map_distinguished _ hM)
    (e.app Y ≪≫ (asIso (η.app Y) :)) (e.app Z ≪≫ (asIso (η.app Z) :)) ((e.hom ≫ η).naturality f))
  have l : t.IsLE (F.obj N) 0 := t.isLE₂ _ (rot_of_distTriang _ (F.map_distinguished _ hN)) 0 (le Z) <|
    have := t.isLE_shift (F.obj (L.obj Y)) 0 1 (-1)
    t.isLE_of_le ((F.obj (L.obj Y))⟦(1 : ℤ)⟧) (-1) 0
  have van : AdamsTower.Van (K.obj X) (U.obj M) 0 := fun n hn ψ => by
    have j : (U.obj M)⟦n⟧ ≅ U.obj (M⟦n⟧) := (U.commShiftIso n).symm.app M
    obtain ⟨g, hg⟩ := (adj _).2 (ψ ≫ j.hom)
    obtain rfl : g = 0 := van_cone t' hM h hX n hn g
    exact zero_of_comp_mono j.hom (by rw [← hg]; simp)
  exact Triangle.coyoneda_exact₂ _ hN φ (fr.eq_zero (le X) l ((van.iso i.symm).iso_left (e.app X).symm) _)
end

variable {p : ℕ} [Fact p.Prime] {κ I J : Type} [Field κ] [SmallCategory I] [SmallCategory J]

lemma isGE_complexToDerived {R : Type} [CommRing R] (P : I ⥤ ChainComplex (ModuleCat.{0} R) ℕ) {d : ℕ} (h : ∀ n, d < n → ∀ i, (P.obj i).ExactAt n) :
    ((complexToDerived R I).obj P).IsGE (-d) := by
  refine (DerivedCategory.isGE_Q_obj_iff _ _).2 ((CochainComplex.isGE_iff _ _).2 fun j hj => ?_)
  refine (HomologicalComplex.extend_exactAt_iff ((pack R I _).obj P) ComplexShape.embeddingDownNat (j := (-j).toNat)
    (by simp; omega)).2 ((ShortComplex.exact_iff_isZero_homology _).2 ?_)
  exact Functor.isZero _ fun i => IsZero.of_iso (h (-j).toNat (by omega) i).isZero_homology
    (ShortComplex.mapHomologyIso (((pack R I _).obj P).sc (-j).toNat) ((evaluation _ _).obj i)).symm

lemma exists_tateFunctor (p : ℕ) (κ : Type) [Field κ] (u : J ⥤ I) : ∃ L : HomotopyCategoryOfSpectra p (I × SingleObj κˣ) ⥤ D (ZMod p) J,
    ∀ {X Y : KSp κ I} (f : X ⟶ Y), DerivedConeFiniteProjDim (L.map ((toHo p _).map f)) ↔ TateEqv p u f := by
  have k (F : KSp κ I ⥤ J ⥤ ChainComplex (ModuleCat.{0} (ZMod p)) ℕ) (h : ∀ {X Y} (f : X ⟶ Y), stableHomologyEquivalences p _ f → ∀ j, QuasiIso ((F.map f).app j)) :
      ∃ L : HomotopyCategoryOfSpectra p (I × SingleObj κˣ) ⥤ D (ZMod p) J, ∀ {X Y : KSp κ I} (f : X ⟶ Y), DerivedConeFiniteProjDim (L.map ((toHo p _).map f)) ↔ ConeFiniteProjDim (F.map f) := by
    obtain ⟨L, ⟨e⟩⟩ : ∃ L, Nonempty (toHo p _ ⋙ L ≅ F ⋙ complexToDerived _ J) :=
      ⟨_, ⟨eqToIso (Localization.Construction.fac _ fun _ _ f hf => (isIso_complexToDerived_iff _ _ (F.map f)).2 (h f hf))⟩⟩
    exact ⟨L, fun f => (derivedConeFiniteProjDim_congr (e.app _) (e.app _) (e.hom.naturality f)).trans (finPd_iff_D (F.map f)).symm⟩
  exact k ((Functor.whiskeringLeft _ _ _).obj (u ⋙ Prod.sectL I (SingleObj.star κˣ)) ⋙ each J (ch (ZMod p))) fun _ h _ => h _

variable [CharP κ p] [PerfectRing κ p]

lemma exactAt_twistedChainDiagram {X : KSp κ I} (h : IsMod p X) {n : ℕ} {i : I} (z : IsZero ((H (ZMod p) n).obj (X.obj (i, .star _)))) :
    (((diagramTwistedChains (Units.coeHom κ) I).obj X).obj i).ExactAt n := by
  obtain ⟨e, -⟩ := h.exists_addEquiv (χ := Units.coeHom κ) 1 WittVector.constantCoeff (fun a => ⟨WittVector.teichmuller p a, rfl⟩)
    (by rw [pow_one, WittVector.ker_constantCoeff]) (fun _ => rfl) n
  have z : IsZero ((H (ZMod (p ^ 1)) n).obj (X.obj (i, .star _))) := by rwa [pow_one]
  have := ModuleCat.subsingleton_of_isZero z
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 (ModuleCat.isZero_iff_subsingleton.2 (e i).symm.subsingleton)

lemma lift_of_bijective {X Y Z : KSp κ I} (hX : IsMod p X) (hY : IsMod p Y) (hZ : IsMod p Z) (f : Y ⟶ Z) {d : ℕ}
    (top : ∀ n, d < n → ∀ i, IsZero ((H (ZMod p) n).obj (X.obj i)))
    (h : ∀ T : D κ I, T.IsGE (-d) → Function.Bijective fun g : T ⟶ _ => g ≫ (complexToDerived κ I).map ((diagramTwistedChains (Units.coeHom κ) I).map f))
    (φ : (toHo p _).obj X ⟶ (toHo p _).obj Z) : ∃ ψ, ψ ≫ (toHo p _).map f = φ := by
  obtain ⟨S⟩ := nonempty_stab p (I × SingleObj κˣ)
  have ge := isGE_complexToDerived _ fun n hn i => exactAt_twistedChainDiagram hX (top n hn (i, _))
  have k := exists_twistUnit p κ I
  have le := AdamsTower.isLE_ι S
  have e := homotopyChainsFac p (I × SingleObj κˣ)
  generalize diagramTwistedChains (Units.coeHom κ) I = A at k ge h
  generalize complexToDerived κ I = B at k ge h
  generalize toHo p (I × SingleObj κˣ) = L at *
  obtain ⟨U, _, η, _, adj, iso⟩ := k
  obtain ⟨ψ, hψ⟩ := lift_aux (AdamsTower.frame S) (L ⋙ S.ι) le (L.isoWhiskerLeft S.chIso ≪≫ e) η f (adj X) (iso Y hY) (iso Z hZ)
    DerivedCategory.TStructure.t ge h (S.ι.map φ)
  obtain ⟨ψ, rfl⟩ := S.ι.map_surjective ψ
  exact ⟨ψ, S.ι.map_injective ((S.ι.map_comp _ _).trans hψ.symm)⟩

variable (p) in
theorem exists_liftBound (S : Type) [Finite S] (k : ℕ) : ∃ r, ∀ (κ : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
    {X Y Z : KSp κ (ℕ × SingleObj (Mid S (step p k)))} (f : Y ⟶ Z) (d : ℕ), IsMod p X → IsMod p Y → IsMod p Z →
    (∀ n, d < n → ∀ i, IsZero ((H (ZMod p) n).obj (X.obj i))) →
    (∀ n ≤ d + r, ∀ i, IsZero ((H (ZMod p) n).obj (Y.obj i)) ∧ IsZero ((H (ZMod p) n).obj (Z.obj i))) →
    (∀ c : ℕ, TateEqv p (cyc (Mid.c S (step p k)) ⋙ Prod.sectR c _) f) →
    ∀ φ : (toHo p _).obj X ⟶ (toHo p _).obj Z, ∃ ψ, ψ ≫ (toHo p _).map f = φ := by
  obtain ⟨r, hr⟩ := exists_injBound (p := p) S k
  refine ⟨r, fun κ _ _ _ X Y Z f d hX hY hZ top low t => lift_of_bijective hX hY hZ f top fun T hT => ?_⟩
  have q {n i} (a : IsZero ((H (ZMod p) n).obj (Y.obj (i, .star _)))) (b : IsZero ((H (ZMod p) n).obj (Z.obj (i, .star _)))) :
      QuasiIsoAt (((diagramTwistedChains (Units.coeHom κ) _).map f).app i) n := (quasiIsoAt_iff_exactAt _ _ (exactAt_twistedChainDiagram hY a)).2 (exactAt_twistedChainDiagram hZ b)
  obtain ⟨a, ha⟩ := hY.bounded
  obtain ⟨b, hb⟩ := hZ.bounded
  have c : Nat.card (Subgroup.zpowers (Mid.c S (step p k))) = p := (Nat.card_zpowers _).trans (Mid.orderOf_c p k)
  have := Nat.finite_of_card_ne_zero (c.trans_ne (Fact.out : p.Prime).ne_zero)
  exact hr κ ℕ (.inr ⟨.refl⟩) _ _ _ ⟨a + b, fun m hm i => q (ha _ (by omega) _) (hb _ (by omega) _)⟩
    (fun j => (tateEqv_iff _ (.of_card (c.trans (pow_one p).symm)) hY hZ f).1 (t j)) d T hT fun i m hm => q (low m hm _).1 (low m hm _).2

end ArtinAllFields.GammaSpaceModel.SphereStraightening
