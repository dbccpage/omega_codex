import Gln.ArtinConjecture.AllFields.GammaSpaces.LadderLimits.HomotopyUltraproduct
import Gln.ArtinConjecture.AllFields.GammaSpaces.LadderLimits.BorelCriterion
import Gln.ArtinConjecture.AllFields.GammaSpaces.FiniteProjectiveDimension.Criteria
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableChains.ReducedProduct
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim
attribute [local irreducible] stableSimplicialChains ConeFiniteProjDim
variable {p : ℕ} [Fact p.Prime] {C : Type} [Group C] (hC : Nat.card C = p)

def TopDeg {R : Type} [CommRing R] (d : ℕ) (K : ChainComplex (ModuleCat.{0} R) ℕ) : Prop := ∀ i, d < i → IsZero (K.homology i)

lemma TopDeg.of_quasiIso {R : Type} [CommRing R] {d : ℕ} {K L : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L) (_ : QuasiIso f) (h : TopDeg d K) : TopDeg d L :=
  fun i hi => (h i hi).of_iso (asIso (HomologicalComplex.homologyMap f i)).symm

include hC

section
variable {k : Type} [Field k] [CharP k p]

variable (k) in
lemma exists_crit (d : ℕ) : ∃ g : SingleObj.star C ⟶ .star C, ∀ {P Q : SingleObj C ⥤ ChainComplex (ModuleCat.{0} k) ℕ} (f : P ⟶ Q),
    TopDeg d (P.obj (.star _)) → TopDeg d (Q.obj (.star _)) →
      (ConeFiniteProjDim f ↔ FiniteProjectiveDimension₂.BorelHomologyInjective p (P.map g) (Q.map g) d (f.app _) ∧ FiniteProjectiveDimension₂.BorelHomologySurjective p (P.map g) (Q.map g) (d + 1) (f.app _)) := by
  have := isCyclic_of_prime_card hC
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  exact ⟨g, fun f a b => finPd_iff_borel g ((orderOf_eq_card_of_forall_mem_zpowers hg).trans hC) hg f fun i hi =>
    (quasiIsoAt_iff_isIso_homologyMap _ _).2 ((a i hi).isIso (b i hi) _)⟩

lemma finPd_colim {𝓘 : Type*} [Category* 𝓘] [HasColimitsOfShape ℕ 𝓘] (T : 𝓘 ⥤ ChainComplex (ModuleCat.{0} k) ℕ) [PreservesColimitsOfShape ℕ T]
    {X Y : SingleObj C ⥤ ℕ ⥤ 𝓘} (f : X ⟶ Y) (d : ℕ) (hX : ∀ c, TopDeg d (T.obj ((X.obj (.star _)).obj c))) (hY : ∀ c, TopDeg d (T.obj ((Y.obj (.star _)).obj c)))
    (h : ∀ c, ConeFiniteProjDim ((each _ T).map (Functor.whiskerRight f ((evaluation _ _).obj c)))) : ConeFiniteProjDim ((each _ T).map (Functor.whiskerRight f colim)) := by
  obtain ⟨g, crit⟩ := exists_crit hC k d
  have l (F : ℕ ⥤ 𝓘) := isColimitOfPreserves T (colimit.isColimit F)
  have t (F : ℕ ⥤ 𝓘) (h : ∀ c, TopDeg d (T.obj (F.obj c))) : TopDeg d (T.obj (colimit F)) := fun i hi => (IsZero.iff_id_eq_zero _).2 <|
    (isColimitOfPreserves (HomologicalComplex.homologyFunctor _ _ i) (l F)).hom_ext fun c => (h c i hi).eq_of_src _ _
  have w {F G : ℕ ⥤ 𝓘} (u : F ⟶ G) (c) := ((CommSq.mk (ι_colimMap u c).symm).map T).w
  exact (crit _ (t _ hX) (t _ hY)).2 <| borel_colim (isCol (l (X.obj (.star _)))) (isCol (l (Y.obj (.star _)))) (Functor.whiskerRight (X.map g) T)
    (Functor.whiskerRight (Y.map g) T) (Functor.whiskerRight (f.app _) T) (w _) (w _) (w _) fun c => (crit _ (hX c) (hY c)).1 (h c)

lemma finPd_red {ι : Type} (U : Filter ι) {X Y : SingleObj C ⥤ (ι → SimplicialObject (ModuleCat.{0} k))} (f : X ⟶ Y) (d : ℕ)
    (hX : ∀ m, TopDeg d ((alternatingFaceMapComplex _).obj (X.obj (.star _) m))) (hY : ∀ m, TopDeg d ((alternatingFaceMapComplex _).obj (Y.obj (.star _) m)))
    (h : ∀ m, ConeFiniteProjDim (Functor.whiskerRight f (Pi.eval _ m ⋙ alternatingFaceMapComplex _))) :
    ConeFiniteProjDim (Functor.whiskerRight f (reducedProductSimplicialModule k U ⋙ alternatingFaceMapComplex _)) := by
  obtain ⟨g, crit⟩ := exists_crit hC k d
  have r (M : ι → SimplicialObject (ModuleCat.{0} k)) : IsRed (K := (alternatingFaceMapComplex _).obj ((reducedProductSimplicialModule k U).obj M)) U
      (fun m => (alternatingFaceMapComplex _).obj (M m)) fun i => reducedProductMk U M (op ⦋i⦌) :=
    ⟨fun _ => reducedProductMk_surjective U M _, fun _ => reducedProductMk_eq U M _, reducedProductMk_d U M⟩
  have ex (K : ChainComplex (ModuleCat.{0} k) ℕ) (i) : IsZero (K.homology (i + 1)) ↔ ∀ x, K.d (i + 1) i x = 0 → ∃ y, K.d (i + 1 + 1) (i + 1) y = x :=
    (K.exactAt_iff_isZero_homology _).symm.trans ((K.exactAt_iff' (i + 1 + 1) (i + 1) i (by simp) (by simp)).trans (ShortComplex.moduleCat_exact_iff _))
  have t {K : ChainComplex (ModuleCat.{0} k) ℕ} {F q} (r : IsRed (K := K) U F q) (h : ∀ m, TopDeg d (F m)) : TopDeg d K := by
    rintro (_ | i) hi
    · omega
    choose! y hy using fun m => (ex _ i).1 (h m _ hi)
    refine (ex K i).2 ((r.surj _).forall.2 fun x e => ⟨q _ fun m => y m (x m), ?_⟩)
    rw [r.d, ← map_zero (q i), r.eq] at e
    rw [r.d, r.eq]
    exact e.mono fun m e => hy m _ e
  exact (crit _ (t (r _) hX) (t (r _) hY)).2 <| borel_red (r (X.obj (.star _))) (r (Y.obj (.star _))) (fun m => (alternatingFaceMapComplex _).map (X.map g m))
    (fun m => (alternatingFaceMapComplex _).map (Y.map g m)) (fun m => (alternatingFaceMapComplex _).map (f.app _ m))
    (fun _ => reducedProductMk_map U _ (X.map g) _) (fun _ => reducedProductMk_map U _ (Y.map g) _) (fun _ => reducedProductMk_map U _ (f.app _) _)
    fun m => (crit _ (hX m) (hY m)).1 (h m)
end

theorem IsTateEquivalence.colim {X Y : SingleObj C ⥤ ℕ ⥤ GSp} (f : X ⟶ Y) (d : ℕ)
    (hX : ∀ i, d < i → ∀ c, IsZero ((H (ZMod p) i).obj ((X.obj (.star _)).obj c)))
    (hY : ∀ i, d < i → ∀ c, IsZero ((H (ZMod p) i).obj ((Y.obj (.star _)).obj c)))
    (h : ∀ c, IsTateEquivalence p (Functor.whiskerRight f ((evaluation _ _).obj c))) : IsTateEquivalence p (Functor.whiskerRight f colim) :=
  finPd_colim hC (ch (ZMod p)) f d (fun c i hi => hX i hi c) (fun c i hi => hY i hi c) h

lemma IsTateEquivalence.rprod {ι : Type} (U : Filter ι) {X Y : SingleObj C ⥤ (ι → GSp)} (f : X ⟶ Y) (d : ℕ)
    (hX : ∀ m, TopDeg d ((ch (ZMod p)).obj (X.obj (.star _) m))) (hY : ∀ m, TopDeg d ((ch (ZMod p)).obj (Y.obj (.star _) m)))
    (qX : ∀ j, QuasiIso ((alternatingFaceMapComplex _).map ((stableChainReducedProduct (ZMod p) U).app (X.obj j))))
    (qY : ∀ j, QuasiIso ((alternatingFaceMapComplex _).map ((stableChainReducedProduct (ZMod p) U).app (Y.obj j))))
    (h : ∀ m, IsTateEquivalence p (Functor.whiskerRight f (Pi.eval _ m))) : IsTateEquivalence p (Functor.whiskerRight f (rprod U)) := by
  have key {F G : (ι → GSp) ⥤ ChainComplex (ModuleCat.{0} (ZMod p)) ℕ} (η : F ⟶ G) (a : ConeFiniteProjDim (Functor.whiskerLeft X η))
      (b : ConeFiniteProjDim (Functor.whiskerLeft Y η)) (h : ConeFiniteProjDim (Functor.whiskerRight f G)) : ConeFiniteProjDim (Functor.whiskerRight f F) := by
    rwa [← b.comp_iff_left, ← Functor.whiskerLeft_comp_whiskerRight, a.comp_iff_right]
  exact key (Functor.whiskerRight (stableChainReducedProduct (ZMod p) U) (alternatingFaceMapComplex _)) (finPd_of_quasiIso qX) (finPd_of_quasiIso qY)
    (finPd_red hC U (Functor.whiskerRight f (stableChainFamily (ZMod p))) d hX hY h)

theorem IsTateEquivalence.uprod {ι : Type} (U : Filter ι) {X Y : SingleObj C ⥤ (ι → GSp)} (f : X ⟶ Y) (d : ℕ)
    (hX : ∀ i, d < i → ∀ m, IsZero ((H (ZMod p) i).obj (X.obj (.star _) m)))
    (hY : ∀ i, d < i → ∀ m, IsZero ((H (ZMod p) i).obj (Y.obj (.star _) m)))
    (h : ∀ m, IsTateEquivalence p (Functor.whiskerRight f (Pi.eval _ m))) : IsTateEquivalence p (Functor.whiskerRight f (uprod U)) := by
  have q (n) (e : p ^ 1 = n) (Z : ι → GSp) : QuasiIso ((alternatingFaceMapComplex _).map ((stableChainReducedProduct (ZMod n) U).app ((fibrantFamily ι).obj Z))) := by
    subst e; exact quasiIso_stableChainReducedProduct U p 1 (fun m => fib.obj (Z m)) fun _ => special_fib _
  have t (Z : GSp) (h : ∀ i, d < i → IsZero ((H (ZMod p) i).obj Z)) := TopDeg.of_quasiIso _ (eqv_toFib (ZMod p) Z) h
  exact IsTateEquivalence.rprod hC U (Functor.whiskerRight f (fibrantFamily ι)) d (fun m => t _ fun i hi => hX i hi m) (fun m => t _ fun i hi => hY i hi m)
    (fun j => q p (pow_one p) (X.obj j)) (fun j => q p (pow_one p) (Y.obj j))
    fun m => (IsTateEquivalence.iff_of_eqv toFib (Functor.whiskerRight f (Pi.eval _ m)) (fun _ => eqv_toFib _ _) fun _ => eqv_toFib _ _).1 (h m)

end ArtinAllFields.GammaSpaceModel.Lim
