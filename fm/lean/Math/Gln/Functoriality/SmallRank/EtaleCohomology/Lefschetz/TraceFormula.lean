import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.DerivedAdjunction
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.Cohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.StalkBounds
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.VanishingRanges
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.UniversalHomeomorphism
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.NoetherNormalization
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.RationalPointStalks
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.TranscendenceDegreeBound
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.ProEtaleField
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.ProEtaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.UniversalHomeomorphism
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.LocalStep
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.FibreTranscendenceDegree
import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Etale.NormalLocalization
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.CurveStatement
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.OfRegularStalks
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiFinite.OfFormallyUnramified
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.DimensionOne
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.FreeUpToTorsion
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.SectionsWithSupports
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.VanishingLemmas
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.CompositionMaps
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Specialization
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ}

theorem TranscendenceDegreeLEOn.of_pts {κ : Type} [Field κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) {T : Set X} {e : ℕ}
    (h : ∀ y ∈ T, TranscendenceDegreeLEOn f {y} e) : TranscendenceDegreeLEOn f T e :=
  fun Ω _ _ x h1 h2 h3 => h _ h3 Ω x h1 h2 rfl

theorem subsingleton_cohomology_of_vanOn_compl_closed [Coef Λ l k] {e : ℕ} (hAV : AV Λ e) {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0)
    {X : SmallScheme₂} [IsAffine X] (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (Z : Set X) (hZ : IsClosed Z)
    (hT : TranscendenceDegreeLEOn f Z e) (H : Sh Λ X) (hv : VanOn ((singleTerm₂ Λ X).obj H) Zᶜ) (n : ℤ) (hn : (e : ℤ) < n) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj H) n) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨Z, hZ⟩ : TopologicalSpace.Closeds X)
  let i := I.subschemeι
  have hr : Set.range i = Z := by
    simp only [i, I, Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : IsAffine I.subscheme := isAffine_of_isAffineHom i
  have hTD : TranscendenceDegreeLEOn (i ≫ f) Set.univ e := fun Ω _ _ x h1 h2 _ =>
    hT Ω (x ≫ i) (by rw [Category.assoc]; exact h1) inferInstance (by rw [← hr]; exact ⟨_, rfl⟩)
  have hcart := DerivedArrowOver.cart_isCartesianOfDegree i ((singleTerm₂ Λ X).obj H)
  have hpush : (DerivedArrowOver.cartesianArrow i ((singleTerm₂ Λ X).obj H)).IsPush := hcart.isPush_closed (by rw [hr]; exact hv)
  have : ((derivedEtalePullback Λ i).obj ((singleTerm₂ Λ X).obj H)).IsGE 0 := IsCartesianOfDegree.isGE hcart 0 0 (by simp)
  have : ((derivedEtalePullback Λ i).obj ((singleTerm₂ Λ X).obj H)).IsLE 0 := IsCartesianOfDegree.isLE hcart 0 0 (by simp)
  obtain ⟨F', a, ha⟩ := exists_single_isCartesianOfDegree ((derivedEtalePullback Λ i).obj ((singleTerm₂ Λ X).obj H)) 0
  have hacyc : a.Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree a).mpr ha).acyc
  have h0 : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj F') n) := hAV κ hl _ (i ≫ f) hTD F' n hn
  have h1 : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ i).obj ((singleTerm₂ Λ X).obj H)) n) := (hacyc n n (by omega)).2.subsingleton
  exact (hpush.acyc n n (by omega)).1.subsingleton

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

def openComplement (Z : Set X) (hZ : IsClosed Z) : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩

def openComplementUnit (G : Sh Λ X) (Z : Set X) (hZ : IsClosed Z) :
    G ⟶ (push Λ (openComplement Z hZ).ι).obj ((restr (openComplement Z hZ).ι Λ).obj G) :=
  (restrAdj (openComplement Z hZ).ι Λ).unit.app G

def PZ (G : Sh Λ X) (Z : Set X) (hZ : IsClosed Z) : Subobject G := kernelSubobject (openComplementUnit G Z hZ)

theorem isZero_restr_kernel {U : SmallScheme₂} (j : U ⟶ X) [Etale j] (G : Sh Λ X) :
    IsZero ((restr j Λ).obj (kernel ((restrAdj j Λ).unit.app G))) := by
  have : PreservesFiniteLimits (restr j Λ) := preservesFiniteLimits_of_natIso (etalePullbackIsoRestrict j Λ)
  have : Mono ((restr j Λ).map ((restrAdj j Λ).unit.app G)) :=
    SplitMono.mono ⟨_, (restrAdj j Λ).left_triangle_components G⟩
  exact (isZero_kernel_of_mono _).of_iso (PreservesKernel.iso (restr j Λ) _)

theorem isZero_pb_PZ_of_factors_openComplement (G : Sh Λ X) (Z : Set X) (hZ : IsClosed Z) {W : SmallScheme₂} (w : W ⟶ X) (g : W ⟶ openComplement Z hZ)
    (hw : g ≫ (openComplement Z hZ).ι = w) : IsZero ((pb Λ w).obj (PZ G Z hZ : Sh Λ X)) := by
  have h1 : IsZero ((pb Λ (openComplement Z hZ).ι).obj (PZ G Z hZ : Sh Λ X)) :=
    (isZero_restr_kernel (openComplement Z hZ).ι G).of_iso
      ((etalePullbackIsoRestrict (openComplement Z hZ).ι Λ).app _ ≪≫ (restr (openComplement Z hZ).ι Λ).mapIso (kernelSubobjectIso _))
  exact ((pb Λ g).map_isZero h1).of_iso ((pbComp Λ g (openComplement Z hZ).ι w hw).app _).symm

theorem vanOn_PZ_compl (G : Sh Λ X) (Z : Set X) (hZ : IsClosed Z) :
    VanOn ((singleTerm₂ Λ X).obj (PZ G Z hZ : Sh Λ X)) Zᶜ := by
  intro x hx
  let _ := x.fld
  have hr : Set.range x.x ⊆ Set.range (openComplement Z hZ).ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    have : p = IsLocalRing.closedPoint x.Ω := Subsingleton.elim _ _
    rw [this]; exact hx
  have h0 := isZero_pb_PZ_of_factors_openComplement (Λ := Λ) G Z hZ x.x (IsOpenImmersion.lift _ _ hr) (IsOpenImmersion.lift_fac _ _ _)
  exact ((singleTerm₂ Λ _).map_isZero h0).of_iso (((pb Λ x.x).mapDerivedCategorySingleFunctor 0).app _)

theorem PZ_le_of_subset (G : Sh Λ X) {Z Z' : Set X} (hZ : IsClosed Z) (hZ' : IsClosed Z') (h : Z ⊆ Z') :
    PZ G Z hZ ≤ PZ G Z' hZ' := by
  refine le_kernelSubobject _ _ ?_
  have hle : openComplement Z' hZ' ≤ openComplement Z hZ := fun x hx => fun hx' => hx (h hx')
  have h0 : IsZero ((restr (openComplement Z' hZ').ι Λ).obj (PZ G Z hZ : Sh Λ X)) :=
    (isZero_pb_PZ_of_factors_openComplement G Z hZ (openComplement Z' hZ').ι (X.homOfLE hle) (X.homOfLE_ι hle)).of_iso
      ((etalePullbackIsoRestrict (openComplement Z' hZ').ι Λ).app _).symm
  have := (restrAdj (openComplement Z' hZ').ι Λ).unit.naturality (PZ G Z hZ).arrow
  simp only [Functor.id_map, Functor.comp_map] at this
  rw [openComplementUnit, this, h0.eq_of_src ((restr (openComplement Z' hZ').ι Λ).map (PZ G Z hZ).arrow) 0, Functor.map_zero,
    Limits.comp_zero]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ]

theorem range_open_of_etale {V' V : SmallScheme₂} [IsAffine V'] [IsAffine V] (v : V' ⟶ V) [Etale v] :
    IsOpen (Set.range v) := by
  let w := V'.isoSpec.inv ≫ v ≫ V.isoSpec.hom
  let φ := Spec.preimage w
  have hw : Spec.map φ = w := Spec.map_preimage _
  have he : φ.hom.Etale := by
    rw [← HasRingHomProperty.Spec_iff (P := @Etale), hw]; infer_instance
  obtain ⟨hfl, -, hfp⟩ := RingHom.Etale.iff_flat_and_formallyUnramified.mp he
  let _ := φ.hom.toAlgebra
  have : Module.Flat Γ(V, ⊤) Γ(V', ⊤) := hfl
  have : Algebra.FinitePresentation Γ(V, ⊤) Γ(V', ⊤) := hfp
  have ho : IsOpenMap (PrimeSpectrum.comap (algebraMap Γ(V, ⊤) Γ(V', ⊤))) :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
  have h1 : IsOpen (Set.range w) := by
    rw [← hw]; exact ho.isOpen_range
  have h2 : Set.range v = V.isoSpec.hom ⁻¹' Set.range w := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨V'.isoSpec.hom y, ?_⟩
      simp only [w, Scheme.Hom.comp_apply]
      simp
    · rintro ⟨z, hz⟩
      refine ⟨V'.isoSpec.inv z, ?_⟩
      have : V.isoSpec.inv (V.isoSpec.hom x) = x := by simp
      rw [← this, ← hz]
      simp only [w, Scheme.Hom.comp_apply]
      simp
  rw [h2]; exact h1.preimage V.isoSpec.hom.continuous

theorem sec_eq_zero {X : SmallScheme₂} (G : Sh Λ X) {V : X.Etale} (s : G.obj.obj (op V)) {ι : Type}
    {W : ι → X.Etale} (a : ∀ i, W i ⟶ V) (hcov : ∀ x : V.left, ∃ i, x ∈ Set.range (a i).left)
    (h : ∀ i, G.obj.map (a i).op s = 0) : s = 0 := by
  have hS : Sieve.ofArrows W a ∈ X.smallEtaleTopology V := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact hcov x
  have hsh := G.property (ModuleCat.of Λ Λ)
  let m : ModuleCat.of Λ Λ ⟶ G.obj.obj (op V) := ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ s)
  have hm : m = 0 := by
    refine (hsh.isSeparated _ hS).ext fun Y f hf => ?_
    obtain ⟨i, g, rfl⟩ := (Sieve.mem_ofArrows_iff W a f).mp hf
    show m ≫ G.obj.map (g ≫ a i).op = (0 : ModuleCat.of Λ Λ ⟶ _) ≫ G.obj.map (g ≫ a i).op
    refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    show G.obj.map (g ≫ a i).op (t • s) = G.obj.map (g ≫ a i).op 0
    rw [op_comp, Functor.map_comp, map_smul, map_zero]
    show t • G.obj.map g.op (G.obj.map (a i).op s) = _
    rw [h i, map_zero, smul_zero]
  have := congrArg (fun φ => φ.hom (1 : Λ)) hm
  simpa [m] using this

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem subsingleton_cohomology_of_isZero {K : D Λ X} (hK : IsZero K) (n : ℤ) : Subsingleton (EtaleHypercohomology K n) :=
  ⟨fun a b => ((shiftFunctor (D Λ X) n).map_isZero hK).eq_of_tgt a.hom b.hom⟩

theorem DerivedArrowOver.derivedArrow_act_zero {Y : SmallScheme₂} {f : X ⟶ Y} {m : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (n k : ℤ)
    (h : m + n = k) : φ.act (0 : EtaleHypercohomology L n) k h = 0 :=
  (φ.actLinearMap n k h).map_zero

theorem res_cart_act {V T T' : SmallScheme₂} (K : D Λ V) (c : EtaleHypercohomology K 0) (b : T ⟶ V) (b' : T' ⟶ T) (a' : T' ⟶ V)
    (h : b' ≫ b = a') : PullbackHypercohomologyAlong.res (K := K) (a := b) ((DerivedArrowOver.cartesianArrow b K).act c 0) b' a' h = (DerivedArrowOver.cartesianArrow a' K).act c 0 := by
  show (DerivedArrowOver.tr K b' b a' h).act ((DerivedArrowOver.cartesianArrow b K).act c 0) 0 = _
  rw [DerivedArrowOver.act_act (DerivedArrowOver.tr K b' b a' h) (DerivedArrowOver.cartesianArrow b K) c (a := 0) (b := 0) (d := 0) h (by simp) (by simp) (by simp), DerivedArrowOver.tr_comp_cart_eq_cart]

theorem res_eq_zero_iff {V T : SmallScheme₂} (K : D Λ X) (a : V ⟶ X) (c : PullbackHypercohomologyAlong K a 0) (b : T ⟶ V) (a' : T ⟶ X)
    (h : b ≫ a = a') : c.res b a' h = 0 ↔ (DerivedArrowOver.cartesianArrow b ((derivedEtalePullback Λ a).obj K)).act c 0 = 0 := by
  obtain ⟨α, hα⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree b ((derivedEtalePullback Λ a).obj K)).bij (𝟙 T) b (by simp) 0 0 rfl
    ((derivedEtalePullback Λ a').obj K)).2 (DerivedArrowOver.tr K b a a' h)
  have hαc : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hα ▸ DerivedArrowOver.tr_isCartesianOfDegree K b a a' h) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hαa : α.Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree α).mpr hαc).acyc
  have e1 : c.res b a' h = α.act ((DerivedArrowOver.cartesianArrow b ((derivedEtalePullback Λ a).obj K)).act c 0) 0 := by
    show (DerivedArrowOver.tr K b a a' h).act c 0 = _
    rw [DerivedArrowOver.act_act α (DerivedArrowOver.cartesianArrow b ((derivedEtalePullback Λ a).obj K)) c (a := 0) (b := 0) (d := 0) (Category.id_comp b) (by simp) (by simp) (by simp)]
    simp only at hα
    rw [hα]
  rw [e1]
  constructor
  · intro h0
    exact (hαa 0 0 (by simp)).1 (h0.trans (α.derivedArrow_act_zero 0 0 (by simp)).symm)
  · intro h0
    rw [h0]; exact α.derivedArrow_act_zero 0 0 (by simp)

theorem gz {V : SmallScheme₂} [IsAffine V] (K : D Λ V) (hK : Bdd K) (c : EtaleHypercohomology K 0) (y : GPt V)
    (hy : (DerivedArrowOver.cartesianArrow y.x K).act c 0 = 0) : ∃ (V' : SmallScheme₂) (v' : V' ⟶ V) (_ : Etale v') (_ : IsAffine V'),
      y.pt ∈ Set.range v' ∧ (DerivedArrowOver.cartesianArrow v' K).act c 0 = 0 := by
  let _ := y.fld; have := y.cl
  obtain ⟨A, _, _, s, r, hs, hss, -⟩ := exists_strLoc y
  have hacyc : AcycMap Λ (specMapOfRingHom₂ (r.comp (IsLocalRing.residue A))) := acycMap_sh A r
  have h1 := res_cart_act K c s (specMapOfRingHom₂ (r.comp (IsLocalRing.residue A))) y.x hss
  have htr : (DerivedArrowOver.tr K (specMapOfRingHom₂ (r.comp (IsLocalRing.residue A))) s y.x hss).Acyc :=
    hacyc.acyc (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) ((DerivedArrowOver.cart_isCartesianOfDegree s K).bdd hK)
  have hcs : (DerivedArrowOver.cartesianArrow s K).act c 0 = 0 :=
    (htr 0 0 (by simp)).1 (h1.trans (hy.trans (DerivedArrowOver.derivedArrow_act_zero _ 0 0 (by simp)).symm))
  obtain ⟨I, _, _, F, π, ⟨hl⟩, hF⟩ := hs
  have hA : ∀ i, IsAffine (F.obj i).left := fun i => by
    have := (hF i).2; exact isAffine_of_isAffineHom (F.obj i).hom
  have : ∀ i, IsQuasiCompactSeparated (F.obj i).left := fun i => by have := hA i; exact IsQuasiCompactSeparated.of_isAffine
  have : ∀ {i j : I} (a : i ⟶ j), IsAffineHom (F.map a).left := fun {i j} a => by
    have := hA i; have := hA j; infer_instance
  obtain ⟨i⟩ : Nonempty I := IsCofiltered.nonempty
  obtain ⟨j, a, ha⟩ := lim_inj (F := F) (c := Cone.mk _ π) (hc := hl) (K := K) (hK := hK) (n := 0) i
    ((DerivedArrowOver.cartesianArrow (F.obj i).hom K).act c 0) (by rw [res_cart_act]; exact hcs)
  rw [res_cart_act] at ha
  refine ⟨(F.obj j).left, (F.obj j).hom, (hF j).1, hA j, ⟨(π.app j).left (specMapOfRingHom₂ (r.comp (IsLocalRing.residue A))
    (IsLocalRing.closedPoint y.Ω)), ?_⟩, ha⟩
  have hw : (π.app j).left ≫ (F.obj j).hom = s := Over.w (π.app j)
  have e : specMapOfRingHom₂ (r.comp (IsLocalRing.residue A)) ≫ (π.app j).left ≫ (F.obj j).hom = y.x := by rw [hw]; exact hss
  show _ = y.x (IsLocalRing.closedPoint y.Ω)
  rw [← e]
  exact ((Scheme.Hom.comp_apply _ _ _).trans (Scheme.Hom.comp_apply _ _ _)).symm

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem exists_lift_open {T W : SmallScheme₂} (O : T.Opens) (a : W ⟶ T) (ha : Set.range a ⊆ O) :
    ∃ b : W ⟶ O, b ≫ O.ι = a :=
  ⟨IsOpenImmersion.lift O.ι a (by rw [Scheme.Opens.range_ι]; exact ha), IsOpenImmersion.lift_fac _ _ _⟩
theorem surj_lift_open {T W : SmallScheme₂} (O : T.Opens) (a : W ⟶ T) (b : W ⟶ O) (hb : b ≫ O.ι = a)
    (h : (O : Set T) ⊆ Set.range a) (q : O.toScheme) : q ∈ Set.range b := by
  obtain ⟨z, hz⟩ := h (show O.ι q ∈ (O : Set T) from by rw [← Scheme.Opens.range_ι]; exact ⟨q, rfl⟩)
  exact ⟨z, O.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hb, hz])⟩
def oObj (V : X.Etale) (O : V.left.Opens) : X.Etale := Scheme.Etale.mk (O.ι ≫ eh V)

def oMap (V : X.Etale) (O : V.left.Opens) : oObj V O ⟶ V := etaleHomMk O.ι rfl

theorem map_eq_of_le (G : Sh Λ X) {V W : X.Etale} (O : V.left.Opens) (a : W ⟶ V)
    (ha : Set.range a.left ⊆ O) (s : G.obj.obj (op V)) (hs : G.obj.map (oMap V O).op s = 0) :
    G.obj.map a.op s = 0 := by
  obtain ⟨b0, hb0⟩ := exists_lift_open O a.left ha
  let b : W ⟶ oObj V O := etaleHomMk b0 ((Category.assoc b0 O.ι (eh V)).symm.trans (by rw [hb0]; exact e_w a))
  have hb : b ≫ oMap V O = a := e_ext hb0
  rw [← hb, op_comp, Functor.map_comp]
  show G.obj.map b.op (G.obj.map (oMap V O).op s) = 0
  rw [hs, map_zero]

theorem exists_open_zero (G : Sh Λ X) (V : X.Etale) [IsAffine V.left] (s : G.obj.obj (op V)) (w : V.left)
    (hG : ∀ y : GPt V.left, y.pt = w → IsZero ((derivedEtalePullback Λ (y.x ≫ eh V)).obj ((singleTerm₂ Λ X).obj G))) :
    ∃ O : V.left.Opens, w ∈ O ∧ G.obj.map (oMap V O).op s = 0 := by
  obtain ⟨y, hy, -⟩ := exists_small w
  set K' := (derivedEtalePullback Λ (eh V)).obj ((singleTerm₂ Λ X).obj G)
  let c : EtaleHypercohomology K' 0 := (etSec G V).symm s
  have h0 : (DerivedArrowOver.cartesianArrow y.x K').act c 0 = 0 :=
    (subsingleton_cohomology_of_isZero ((hG y hy).of_iso ((derivedPullbackCompIso Λ y.x (eh V) _ rfl).app _)) 0).elim _ _
  obtain ⟨V', v', hv', hV', hyr, hc⟩ := gz K' ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd (bounded_single₂ G)) c y h0
  have hres : PullbackHypercohomologyAlong.res (K := (singleTerm₂ Λ X).obj G) (a := eh V) c v' (v' ≫ eh V) rfl = 0 :=
    (res_eq_zero_iff _ _ c v' _ rfl).mpr hc
  let V'' : X.Etale := Scheme.Etale.mk (v' ≫ eh V)
  let a : V'' ⟶ V := etaleHomMk v' rfl
  have ha : G.obj.map a.op s = 0 := by
    have := etSec_res G a c
    rw [show etSec G V c = s from (etSec G V).apply_symm_apply s] at this
    rw [← this]
    exact (congrArg (etSec G V'') hres).trans (map_zero _)
  let O : V.left.Opens := ⟨Set.range v', range_open_of_etale v'⟩
  refine ⟨O, by rw [← hy]; exact hyr, ?_⟩
  obtain ⟨b0, hb0⟩ := exists_lift_open O v' subset_rfl
  let b : V'' ⟶ oObj V O := etaleHomMk b0 ((Category.assoc b0 O.ι (eh V)).symm.trans (by rw [hb0]; rfl))
  have hb : b ≫ oMap V O = a := e_ext hb0
  refine sec_eq_zero G _ (fun _ : Unit => b) (fun q => ⟨(), ?_⟩) (fun _ => ?_)
  · exact surj_lift_open O v' b0 hb0 subset_rfl q
  · show G.obj.map b.op (G.obj.map (oMap V O).op s) = 0
    rw [← G.obj.map_comp_apply, ← op_comp, hb]; exact ha

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ]
theorem kernel_sec {X : SmallScheme₂} {G H : Sh Λ X} (u : G ⟶ H) (V : X.Etale) (s : G.obj.obj (op V))
    (hs : u.hom.app (op V) s = 0) :
    ∃ t : (kernelSubobject u : Sh Λ X).obj.obj (op V), (kernelSubobject u).arrow.hom.app (op V) t = s := by
  let E : Sh Λ X ⥤ ModuleCat.{0} Λ := sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V)
  have : PreservesFiniteLimits E := comp_preservesFiniteLimits _ _
  let S : ShortComplex (Sh Λ X) := ShortComplex.mk (kernelSubobject u).arrow u (kernelSubobject_arrow_comp u)
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel S
    (IsLimit.ofIsoLimit (kernelIsKernel u) (Fork.ext (kernelSubobjectIso u).symm (by simp [S])))
  have : Mono S.f := inferInstanceAs (Mono (kernelSubobject u).arrow)
  exact (ShortComplex.moduleCat_exact_iff _).1 (hS.map_of_mono_of_preservesKernel E inferInstance inferInstance) s hs
theorem subobject_eq_top {X : SmallScheme₂} (G : Sh Λ X) (S : Subobject G)
    (h : ∀ (V : X.Etale), IsAffine V.left → ∀ s : G.obj.obj (op V),
      ∃ t : (S : Sh Λ X).obj.obj (op V), S.arrow.hom.app (op V) t = s) : S = ⊤ := by
  have : Sheaf.IsLocallySurjective S.arrow := ⟨fun {V} s => by
    let T : V.left.affineCover.I₀ → X.Etale := fun i => Scheme.Etale.mk (V.left.affineCover.f i ≫ eh V)
    let g : ∀ i, T i ⟶ V := fun i => etaleHomMk (V.left.affineCover.f i) rfl
    refine X.smallEtaleTopology.superset_covering (S := Sieve.ofArrows T g) ?_ ?_
    · rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro _ _ ⟨i⟩
      exact h (T i) (inferInstanceAs (IsAffine (V.left.affineCover.X i))) _
    · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      exact V.left.affineCover.iUnion_range⟩
  have : Epi S.arrow := Sheaf.epi_of_isLocallySurjective S.arrow
  have := isIso_of_mono_of_epi S.arrow
  exact Subobject.eq_top_of_isIso_arrow S
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {l k : ℕ}

theorem gen_pts {κ : Type} [Field κ] {V : SmallScheme₂} [IsAffine V] (g : V ⟶ Sp κ) [LocallyOfFiniteType g] (B : Set V)
    (hB : IsClosed B) : ∃ T : Set V, T.Finite ∧ T ⊆ B ∧ B ⊆ ⋃ η ∈ T, closure {η} := by
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsNoetherian V := {}
  obtain ⟨S, hS, hc, hi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hB
  choose η hη using fun t : S => QuasiSober.sober (hi t.1 t.2) (hc t.1 t.2)
  have := hS.to_subtype
  refine ⟨Set.range η, Set.finite_range η, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩; exact ⟨t.1, t.2, (hη t).mem⟩
  · rintro x ⟨t, ht, hx⟩
    exact Set.mem_biUnion ⟨⟨t, ht⟩, rfl⟩ (by rw [(hη ⟨t, ht⟩).def]; exact hx)

theorem openComplementUnit_app_section (G : Sh Λ X) (Z : Set X) (hZ : IsClosed Z) (V : X.Etale) (s : G.obj.obj (op V)) :
    (openComplementUnit G Z hZ).hom.app (op V) s = G.obj.map ((etAdj (openComplement Z hZ).ι).counit.app V).op s := rfl

theorem counit_range {U : SmallScheme₂} (j : U ⟶ X) [Etale j] (V : X.Etale) (p : ((etMap j).obj ((bcE j).obj V)).left) :
    eh V (((etAdj j).counit.app V).left p) ∈ Set.range j := by
  have h := e_w ((etAdj j).counit.app V)
  have h2 : ((etAdj j).counit.app V).left ≫ eh V = eh ((bcE j).obj V) ≫ j := h
  exact ⟨eh ((bcE j).obj V) p, ((Scheme.Hom.comp_apply _ _ _).symm.trans
    (congrArg (fun φ => φ p) h2.symm)).trans (Scheme.Hom.comp_apply _ _ _)⟩

theorem range_pre {T W : SmallScheme₂} (c : W ⟶ T) (O : T.Opens) : Set.range ((c ⁻¹ᵁ O).ι ≫ c) ⊆ O := by
  rintro _ ⟨q, rfl⟩
  rw [Scheme.Hom.comp_apply]
  exact q.2
theorem mem_range_ι {W : SmallScheme₂} (O : W.Opens) (p : W) (h : p ∈ O) : p ∈ Set.range O.ι := by
  rw [Scheme.Opens.range_ι]; exact h

theorem counit_zero (G : Sh Λ X) {V W : X.Etale} (c : W ⟶ V) (s : G.obj.obj (op V))
    (h : ∀ p : W.left, ∃ O : V.left.Opens, c.left p ∈ O ∧ G.obj.map (oMap V O).op s = 0) :
    G.obj.map c.op s = 0 := by
  choose O hO hs using h
  refine sec_eq_zero G _ (fun p => oMap W (c.left ⁻¹ᵁ O p)) (fun p => ⟨p, mem_range_ι _ p (hO p)⟩) fun p => ?_
  rw [← G.obj.map_comp_apply, ← op_comp]
  exact map_eq_of_le G (O p) _ (range_pre c.left (O p)) s (hs p)

theorem exists_Z {κ : Type} [Field κ] [IsAffine X] (f : X ⟶ Sp κ) [LocallyOfFiniteType f] {e : ℕ} (G : Sh Λ X)
    (hG : ∀ x : GPt X, ¬ TranscendenceDegreeLEOn f {x.pt} e → IsZero ((derivedEtalePullback Λ x.x).obj ((singleTerm₂ Λ X).obj G))) (V : X.Etale)
    [IsAffine V.left] (s : G.obj.obj (op V)) :
    ∃ (Z : Set X) (hZ : IsClosed Z), TranscendenceDegreeLEOn f Z e ∧ (openComplementUnit G Z hZ).hom.app (op V) s = 0 := by
  let U : Set V.left := ⋃ O ∈ {O : V.left.Opens | G.obj.map (oMap V O).op s = 0}, (O : Set V.left)
  have hU : IsOpen U := isOpen_biUnion fun O _ => O.isOpen
  obtain ⟨T, hT, hTB, hBT⟩ := gen_pts (eh V ≫ f) Uᶜ hU.isClosed_compl
  have hgood : ∀ w ∈ Uᶜ, TranscendenceDegreeLEOn f {eh V w} e := fun w hw => by
    by_contra hn
    obtain ⟨O, hO, hs⟩ := exists_open_zero G V s w fun y hy => hG (y.map (eh V)) (by
      have : (y.map (eh V)).pt = eh V w := by rw [← hy]; exact Scheme.Hom.comp_apply _ _ _
      rw [this]; exact hn)
    exact hw (Set.mem_biUnion hs hO)
  have hZ : IsClosed (⋃ η ∈ T, closure {eh V η}) := hT.isClosed_biUnion fun _ _ => isClosed_closure
  refine ⟨_, hZ, TranscendenceDegreeLEOn.of_pts f fun y hy => ?_, ?_⟩
  · obtain ⟨η, hη, hy⟩ := Set.mem_iUnion₂.mp hy
    exact TranscendenceDegreeLEOn.spec f (hgood η (hTB hη)) hy
  · rw [openComplementUnit_app_section]
    refine counit_zero G _ s fun p => ?_
    have hp := counit_range (openComplement _ hZ).ι V p
    rw [Scheme.Opens.range_ι] at hp
    have : ((etAdj (openComplement _ hZ).ι).counit.app V).left p ∈ U := by
      by_contra hn
      obtain ⟨η, hη, hy⟩ := Set.mem_iUnion₂.mp (hBT hn)
      exact hp (Set.mem_biUnion hη (specializes_iff_mem_closure.mp
        ((specializes_iff_mem_closure.mpr hy).map (eh V).continuous)))
    obtain ⟨O, hO, hx⟩ := Set.mem_iUnion₂.mp this
    exact ⟨O, hx, hO⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ}

theorem colim_van {X : SmallScheme₂} [IsQuasiCompactSeparated X] {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ Sh Λ X) (c : Cocone F)
    (hc : IsColimit c) (n : ℤ) (G : Sh Λ X) (hG : c.pt = G) (P : J → Sh Λ X) (hP : ∀ j, F.obj j = P j)
    (h : ∀ j, Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj (P j)) n)) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj G) n) := by
  subst hG
  obtain rfl : F.obj = P := funext hP
  have key : ∀ x : EtaleHypercohomology ((singleTerm₂ Λ X).obj c.pt) n, x = 0 := fun x => by
    obtain ⟨j, y, rfl⟩ := colim_surj F c hc n x
    rw [(h j).elim y 0]; exact DerivedArrowOver.derivedArrow_act_zero _ _ _ _
  exact ⟨fun a b => (key a).trans (key b).symm⟩

theorem sub_colim {C : Type*} [Category* C] [Abelian C] [IsGrothendieckAbelian.{0} C] {J : Type} [Preorder J]
    [Nonempty J] [IsDirectedOrder J] {G : C} (P : J → Subobject G) (hm : Monotone P)
    (h : ∀ S : Subobject G, (∀ j, P j ≤ S) → S = ⊤) :
    ∃ (F : J ⥤ C) (c : Cocone F), Nonempty (IsColimit c) ∧ c.pt = G ∧ ∀ j, F.obj j = (P j : C) := by
  let F : J ⥤ C := hm.functor ⋙ Subobject.underlying
  let α : F ⟶ (Functor.const J).obj G :=
    { app := fun Z => (P Z).arrow
      naturality := fun a b g => (Subobject.underlying_arrow (hm.functor.map g)).trans (Category.comp_id _).symm }
  let d : colimit F ⟶ G := colimit.desc F ⟨G, α⟩
  have hd : ∀ Z : J, colimit.ι F Z ≫ d = (P Z).arrow := fun Z => colimit.ι_desc _ _
  have : IsConnected J := IsFiltered.isConnected J
  have : ∀ Z : J, Mono (α.app Z) := fun Z => Subobject.arrow_mono _
  have : Mono α := NatTrans.mono_of_mono_app α
  have : Mono d := colim.map_mono' α (colimit.isColimit F) (isColimitConstCocone J G) d
    (fun Z => (hd Z).trans (Category.comp_id _).symm)
  have : IsIso d := (Subobject.isIso_iff_mk_eq_top d).mpr
    (h _ fun Z => Subobject.le_mk_of_comm (colimit.ι F Z) (hd Z))
  exact ⟨F, ⟨G, α⟩, ⟨(colimit.isColimit F).ofIsoColimit (Cocone.ext (asIso d) hd)⟩, rfl, fun _ => rfl⟩

theorem sec_of_le {X : SmallScheme₂} {G : Sh Λ X} {P S : Subobject G} (hle : P ≤ S) (V : X.Etale) (s : G.obj.obj (op V))
    (h : ∃ t : (P : Sh Λ X).obj.obj (op V), P.arrow.hom.app (op V) t = s) :
    ∃ t : (S : Sh Λ X).obj.obj (op V), S.arrow.hom.app (op V) t = s := by
  obtain ⟨t, ht⟩ := h
  refine ⟨(Subobject.ofLE _ _ hle).hom.app (op V) t, ?_⟩
  rw [← ht, ← Subobject.ofLE_arrow hle]
  rfl

theorem AV.supp [Coef Λ l k] {e : ℕ} (h : ∀ e' ≤ e, AV Λ e') (κ : Type) [Field κ] [IsAlgClosed κ]
    (hl : (l : κ) ≠ 0) (X : SmallScheme₂) [IsAffine X] (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (G : Sh Λ X)
    (hG : ∀ x : GPt X, ¬ TranscendenceDegreeLEOn f {x.pt} e → IsZero ((derivedEtalePullback Λ x.x).obj ((singleTerm₂ Λ X).obj G))) (n : ℤ) (hn : (e : ℤ) < n) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj G) n) := by
  let J : Type := {Z : Set X // IsClosed Z ∧ TranscendenceDegreeLEOn f Z e}
  have : Nonempty J := ⟨⟨∅, isClosed_empty, TranscendenceDegreeLEOn.empty f e⟩⟩
  have : IsDirectedOrder J := ⟨fun a b => ⟨⟨a.1 ∪ b.1, a.2.1.union b.2.1, TranscendenceDegreeLEOn.union f a.2.2 b.2.2⟩,
    Set.subset_union_left, Set.subset_union_right⟩⟩
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_isAffine
  have hm : Monotone fun Z : J => PZ G Z.1 Z.2.1 := fun a b hab => PZ_le_of_subset G _ _ hab
  obtain ⟨F, c, ⟨hc⟩, hpt, hF⟩ := sub_colim _ hm fun S hS => subobject_eq_top G S fun V hV s => by
    obtain ⟨Z, hZ, hT, hs⟩ := exists_Z f G hG V s
    exact sec_of_le (hS ⟨Z, hZ, hT⟩) V s (kernel_sec (openComplementUnit G Z hZ) V s hs)
  exact colim_van F c hc n G hpt _ hF fun Z =>
    subsingleton_cohomology_of_vanOn_compl_closed (h e le_rfl) hl f Z.1 Z.2.1 Z.2.2 _ (vanOn_PZ_compl G Z.1 Z.2.1) n hn

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ}

def OfAffSt (Λ : Type) [CommRing Λ] {l k : ℕ} [Coef Λ l k] : Prop :=
  ∀ {d : ℕ}, (∀ e ≤ d, ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ (A : SmallScheme₂) (a : A ⟶ Sp κ)
    (t : Fin e → Γ(A, ⊤)), IsAff a t → ∀ (F : Sh Λ A) (n : ℤ), (e : ℤ) < n → Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ A).obj F) n)) →
    AV Λ d

theorem td_univ_of_tdu {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ} {d : ℕ} (h : TDu f d) : TranscendenceDegreeLEOn f Set.univ d :=
  fun Ω _ _ x h1 h2 _ => h Ω x h1 h2

def ArtinStalkBound (Λ : Type) [CommRing Λ] (l : ℕ) (m : ℕ) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ (Y : SmallScheme₂) (b : Y ⟶ Sp κ) (s : Fin m → Γ(Y, ⊤)), IsAff b s →
    ∀ (B : SmallScheme₂) (q : B ⟶ Y) (t : Γ(B, ⊤)), IsAffineLineOver q t → ∀ (F : Sh Λ B) (L : D Λ Y) (φ : DerivedArrowOver q 0 ((singleTerm₂ Λ B).obj F) L),
    φ.IsPush → ∀ x : GPt Y, x.Small → ((derivedEtalePullback Λ x.x).obj L).IsLE ((m + 1 : ℕ) : ℤ) ∧
      ∀ e : ℕ, ¬ TranscendenceDegreeLEOn b {x.pt} e → ((derivedEtalePullback Λ x.x).obj L).IsLE (max 1 ((m : ℤ) - e))

theorem IsAff.iso {κ : Type} [Field κ] {A B : SmallScheme₂} {ι : Type} {a : A ⟶ Sp κ} {b : B ⟶ Sp κ} {t : ι → Γ(A, ⊤)}
    {s : ι → Γ(B, ⊤)} (ha : IsAff a t) (hb : IsAff b s) : ∃ φ : B ⟶ A, IsIso φ := by
  obtain ⟨φ, ⟨hφ1, hφ2⟩, -⟩ := ha B b s
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, -⟩ := hb A a t
  have e1 : ψ ≫ φ = 𝟙 A := by
    obtain ⟨u, -, hu⟩ := ha A a t
    rw [hu (ψ ≫ φ) ⟨by rw [Category.assoc, hφ1, hψ1], fun i => by
      simp only [fn, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]; show fn ψ (fn φ (t i)) = t i; rw [hφ2, hψ2]⟩,
      hu (𝟙 A) ⟨Category.id_comp _, fun i => by simp [fn]⟩]
  have e2 : φ ≫ ψ = 𝟙 B := by
    obtain ⟨u, -, hu⟩ := hb B b s
    rw [hu (φ ≫ ψ) ⟨by rw [Category.assoc, hψ1, hφ1], fun i => by
      simp only [fn, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]; show fn φ (fn ψ (s i)) = s i; rw [hψ2, hφ2]⟩,
      hu (𝟙 B) ⟨Category.id_comp _, fun i => by simp [fn]⟩]
  exact ⟨φ, ⟨ψ, e2, e1⟩⟩


section G
variable {κ : Type} [Field κ] [IsAlgClosed κ]

theorem affineSpace_vanishing_of_artinStalkBound [Coef Λ l k] (hl : (l : κ) ≠ 0) (m : ℕ) (hm : 1 ≤ m) (hAV : ∀ e < m + 1, AV Λ e)
    (hsupp : SuppSt Λ) (isAffineOpen_coverInter : AffSt) (hSB : ArtinStalkBound Λ l m) (A : SmallScheme₂) (a : A ⟶ Sp κ) (t : Fin (m + 1) → Γ(A, ⊤))
    (ht : IsAff a t) (F : Sh Λ A) (n : ℤ) (hn : ((m + 1 : ℕ) : ℤ) < n) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ A).obj F) n) := by
  obtain ⟨Y, b, s, hb⟩ := exists_isAff (Sp κ) (Fin m)
  obtain ⟨B, q, t₀, hq⟩ := exists_isAff Y Unit
  have hq' : IsAffineLineOver q (t₀ ()) := by
    have : (fun _ : Unit => t₀ ()) = t₀ := funext fun u => by cases u; rfl
    unfold IsAffineLineOver; rw [this]; exact hq
  obtain ⟨φ, hφ⟩ := ht.iso (hb.succ hq')
  obtain ⟨hYa, hYf, hYtd'⟩ := isAffineOpen_coverInter hb
  have hYtd := td_univ_of_tdu hYtd'
  have c1 : (DerivedArrowOver.ofSh (𝟙 ((pb Λ φ).obj F)) : DerivedArrowOver φ 0 _ ((singleTerm₂ Λ A).obj F)).IsPush :=
    (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 ((DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance)
  obtain ⟨L, φq, hL0, hpush⟩ := DerivedArrowOver.exists_push q ((singleTerm₂ Λ B).obj ((pb Λ φ).obj F)) 0
  have hSB' := hSB κ hl Y b s hb B q (t₀ ()) hq' ((pb Λ φ).obj F) L φq hpush
  have hLle : L.IsLE ((m + 1 : ℕ) : ℤ) := isLE_of_small L _ fun x hx => (hSB' x hx).1
  have hLn : Subsingleton (EtaleHypercohomology L n) := asm hl b (m + 1) (by omega) hAV hsupp (by simpa using hYtd) (m + 1) L le_rfl
    hL0 hLle (fun x hx e he => by
      have := (hSB' x hx).2 e he
      rwa [show ((m + 1 : ℕ) : ℤ) - 1 - e = m - e by push_cast; ring]) n hn
  have : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ B).obj ((pb Λ φ).obj F)) n) := (hpush.acyc n n (by simp)).2.subsingleton
  exact (c1.acyc n n (by simp)).1.subsingleton

theorem artinVanishing_of_artinStalkBound [Coef Λ l k] (h0 : AV Λ 0) (h1 : AV Λ 1) (hnoe : OfAffSt Λ) (hsupp : SuppSt Λ) (isAffineOpen_coverInter : AffSt)
    (hSB : ∀ m, 1 ≤ m → (∀ e ≤ m, AV Λ e) → ArtinStalkBound Λ l m) : ∀ d, AV Λ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with rfl | rfl | hd
    · exact h0
    · exact h1
    · refine hnoe fun e he κ _ _ hl A a t ht F n hn => ?_
      rcases lt_or_eq_of_le he with he | rfl
      · obtain ⟨hA, hf, htd'⟩ := isAffineOpen_coverInter ht
        have htd := td_univ_of_tdu htd'
        exact ih e he κ hl A a htd F n hn
      · obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
        exact affineSpace_vanishing_of_artinStalkBound hl m (by omega) (fun e' he' => ih e' he') hsupp isAffineOpen_coverInter
          (hSB m (by omega) (fun e' he' => ih e' (by omega))) A a t ht F n hn

end G
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
theorem exists_alg_sub (κ Ω : Type) [Field κ] [Field Ω] [IsAlgClosed Ω] [Algebra κ Ω] {ι : Type} (σ : ι → Ω) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra κ K) (i : K →ₐ[κ] Ω) (τ : ι → K) (J : Set ι),
      (∀ a, i (τ a) = σ a) ∧ IsTranscendenceBasis κ fun j : J => τ j := by
  let F := IntermediateField.adjoin κ (Set.range σ)
  let K := (algebraicClosure F Ω).restrictScalars κ
  have hK : IsAlgClosed K := IsAlgClosure.isAlgClosed F (K := algebraicClosure F Ω)
  let τ : ι → K := fun a => ⟨σ a, (algebraicClosure F Ω).algebraMap_mem
    ⟨σ a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩⟩
  have e : (Algebra.adjoin κ (Set.range τ)).map K.val = Algebra.adjoin κ (Set.range σ) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
  have alg : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range τ)) K := ⟨fun x => by
    have h1 : IsAlgebraic (Algebra.adjoin κ (Set.range σ)) (x : Ω) :=
      IntermediateField.isAlgebraic_adjoin_iff.1 (mem_algebraicClosure_iff.1 x.2)
    rw [← e] at h1
    exact IsAlgebraic.of_ringHom_of_comp_eq
      ((K.val.subalgebraMap (Algebra.adjoin κ (Set.range τ))) : _ →+* _) (K.val : K →+* Ω) h1
      (K.val.subalgebraMap_surjective _) Subtype.val_injective rfl⟩
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := κ) (Set.range τ)
  obtain ⟨J, hJ, inj⟩ : ∃ J : Set ι, τ '' J = t ∧ Set.InjOn τ J := Set.exists_image_eq_injOn_of_subset_range ht
  subst hJ
  exact ⟨K, inferInstance, hK, inferInstance, K.val, τ, J, fun _ => rfl, (isTranscendenceBasis_image inj).2 hb⟩
theorem fn_comp {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  simp only [fn, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
theorem fn_spm_specIso_inv {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) :
    fn (specMapOfRingHom₂ φ) ((Scheme.ΓSpecIso (.of R)).inv a) = (Scheme.ΓSpecIso (.of S)).inv (φ a) :=
  (congrArg (fun u => u a) (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)))).symm
theorem IsAff.ext' {A S T : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) {a b : T ⟶ A}
    (h₁ : a ≫ f = b ≫ f) (h₂ : ∀ i, fn a (t i) = fn b (t i)) : a = b :=
  (h T (b ≫ f) fun i => fn b (t i)).unique ⟨h₁, h₂⟩ ⟨rfl, fun _ => rfl⟩
theorem IsAff.reindex' {A S : SmallScheme₂} {ι ι' : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) (e : ι' ≃ ι) :
    IsAff f fun i => t (e i) := fun T g s => by
  obtain ⟨a, ⟨h1, h2⟩, -⟩ := h T g fun i => s (e.symm i)
  refine ⟨a, ⟨h1, fun i => by rw [h2]; simp⟩, fun b hb => h.ext' (hb.1.trans h1.symm) fun i => ?_⟩
  rw [h2, ← hb.2]; simp
theorem IsAff.split {A B S : SmallScheme₂} {ι : Type} (J : Set ι) {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) {g : B ⟶ S}
    {s : J → Γ(B, ⊤)} (h' : IsAff g s) {π : A ⟶ B} (h₁ : π ≫ g = f) (h₂ : ∀ j, fn π (s j) = t j) :
    IsAff π fun j : (Jᶜ : Set ι) => t j := fun T c u => by
  classical
  obtain ⟨a, ⟨h1, h2⟩, -⟩ := h T (c ≫ g) fun i => if hi : i ∈ J then fn c (s ⟨i, hi⟩) else u ⟨i, hi⟩
  have h3 : a ≫ π = c := h'.ext' (by rw [Category.assoc, h₁, h1]) fun j => by
    rw [fn_comp, h₂, h2, dif_pos j.2]
  refine ⟨a, ⟨h3, fun j => by rw [h2, dif_neg j.2]⟩, fun b hb => h.ext' ?_ fun i => ?_⟩
  · rw [← h₁, ← Category.assoc, hb.1, ← Category.assoc, h3]
  · rw [h2]
    split_ifs with hi
    · rw [← hb.1, fn_comp, h₂]
    · exact hb.2 ⟨i, hi⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ]
theorem generic_factor (hF : ProEtFieldSt) (hR : RadSt) (R K : Type) [CommRing R] [IsDomain R] [Field K]
    [IsAlgClosed K] [Algebra R K] [Algebra.IsAlgebraic R K] (inj : Function.Injective (algebraMap R K)) :
    ∃ (T : SmallScheme₂) (o : Sp K ⟶ T) (s : T ⟶ Sp R), IsProEt s ∧ o ≫ s = specMapOfRingHom₂ (algebraMap R K) ∧ IsIntegralHom o ∧
      UniversallyInjective o ∧ Surjective o := by
  obtain ⟨A, _, hA, s, r, hs, e, -⟩ := exists_strLoc (X := Sp R) ⟨K, specMapOfRingHom₂ (algebraMap R K)⟩
  dsimp only at r e
  have e0 : specMapOfRingHom₂ (r.comp (IsLocalRing.residue A)) = specMapOfRingHom₂ r ≫ specMapOfRingHom₂ (IsLocalRing.residue A) := by
    rw [← Spec.map_comp]; rfl
  have c : specMapOfRingHom₂ (r.comp (IsLocalRing.residue A)) (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint A :=
    IsLocalRing.comap_closedPoint (r.comp (IsLocalRing.residue A))
  have hg : s (IsLocalRing.closedPoint A) = genericPoint (Sp R) := by
    have e' := congrArg (fun u : Sp K ⟶ Sp R => u (IsLocalRing.closedPoint K)) e
    refine (((congrArg s c).symm.trans (Scheme.Hom.comp_apply _ _ _).symm).trans e').trans ?_
    refine Eq.trans ?_ (genericPoint_eq_bot_of_affine (.of R)).symm
    apply PrimeSpectrum.ext
    show Ideal.comap (algebraMap R K) (IsLocalRing.maximalIdeal K) = ⊥
    rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).1 inj
  have hf : IsField A := hF A s hs hg
  have bij : Function.Bijective (IsLocalRing.residue A) := ⟨by
    rw [RingHom.injective_iff_ker_eq_bot, IsLocalRing.ker_residue]
    exact (IsLocalRing.isField_iff_maximalIdeal_eq).1 hf, IsLocalRing.residue_surjective⟩
  have : IsIso (CommRingCat.ofHom (IsLocalRing.residue A)) := (ConcreteCategory.isIso_iff_bijective _).2 bij
  have := hA.sep
  let θ : R →+* IsLocalRing.ResidueField A := (IsLocalRing.residue A).comp (Spec.preimage s).hom
  have hθ : r.comp θ = algebraMap R K := by
    have : Spec.preimage s ≫ CommRingCat.ofHom (r.comp (IsLocalRing.residue A)) =
        CommRingCat.ofHom (algebraMap R K) := Spec.map_injective (by rw [Spec.map_comp, Spec.map_preimage]; exact e)
    exact congrArg CommRingCat.Hom.hom this
  let := θ.toAlgebra
  let := r.toAlgebra
  have : IsScalarTower R (IsLocalRing.ResidueField A) K := .of_algebraMap_eq' hθ.symm
  have : Algebra.IsAlgebraic (IsLocalRing.ResidueField A) K := ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := R) x).extendScalars (by
      rw [← hθ] at inj; exact Function.Injective.of_comp (f := r) inj)⟩
  obtain ⟨h1, h2, h3⟩ := hR (IsLocalRing.ResidueField A) K
  have h1' : IsIntegralHom (specMapOfRingHom₂ r) := h1
  have h2' : UniversallyInjective (specMapOfRingHom₂ r) := h2
  have h3' : Surjective (specMapOfRingHom₂ r) := h3
  refine ⟨_, _, s, hs, e, ?_, ?_, ?_⟩ <;> rw [e0]
  · infer_instance
  · exact MorphismProperty.comp_mem @UniversallyInjective _ _ h2' inferInstance
  · infer_instance
theorem baseChange_factor (hB : ProEtBCSt) {Z T S Y B Y' : SmallScheme₂} {o : Z ⟶ T} {s : T ⟶ S} (hs : IsProEt s) [IsIntegralHom o]
    [UniversallyInjective o] [Surjective o] [IsQuasiCompactSeparated Y] [IsQuasiCompactSeparated B] {π : Y ⟶ S} {g : Y' ⟶ Y} {π' : Y' ⟶ Z}
    (sq : IsPullback g π' π (o ≫ s)) (p : B ⟶ Y) {F : Sh Λ B} {L : D Λ Y} {φ : DerivedArrowOver p 0 ((singleTerm₂ Λ B).obj F) L}
    (hφ : φ.IsPush) : ∃ (B' : SmallScheme₂) (p' : B' ⟶ Y') (g' : B' ⟶ B) (F' : Sh Λ B') (L' : D Λ Y')
      (φ' : DerivedArrowOver p' 0 ((singleTerm₂ Λ B').obj F') L') (χ : DerivedArrowOver g 0 L' L), IsPullback g' p' p g ∧ φ'.IsPush ∧ χ.IsCartesianOfDegree := by
  have q₁ := IsPullback.of_hasPullback π s
  let g₂ : Y' ⟶ pullback π s := pullback.lift g (π' ≫ o) (by rw [sq.w, Category.assoc])
  have e : g₂ ≫ pullback.fst π s = g := pullback.lift_fst _ _ _
  have q₂ : IsPullback g₂ π' (pullback.snd π s) o :=
    IsPullback.of_right (by rw [e]; exact sq) (pullback.lift_snd _ _ _) q₁
  have : IsIntegralHom g₂ := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsIntegralHom) q₂.flip ‹_›
  have : UniversallyInjective g₂ := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @UniversallyInjective) q₂.flip ‹_›
  have : Surjective g₂ := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective) q₂.flip ‹_›
  have r₁ := IsPullback.of_hasPullback p (pullback.fst π s)
  obtain ⟨φ₁, h₁⟩ := (bcAlong_of_isProEt (Λ := Λ) p _ (hB hs q₁.flip)).push r₁ hφ (bounded_single₂ _) (shc_isCartesianOfDegree _ F)
  have r₂ := IsPullback.of_hasPullback (pullback.snd p (pullback.fst π s)) g₂
  obtain ⟨φ₂, h₂⟩ := (bcAlong_of_universalHomeomorphism (Λ := Λ) _ g₂).push r₂ h₁ (bounded_single₂ _) (shc_isCartesianOfDegree _ _)
  exact ⟨_, _, _, _, _, φ₂, _, e ▸ r₂.paste_horiz r₁, h₂, isCart_cart_comp g₂ (DerivedArrowOver.cart_isCartesianOfDegree _ L) g e⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ}
theorem artinStalkBoundRational_zero [Coef Λ l k] (hA : AffSt) (h1 : AV Λ 1) : ArtinStalkBoundRational Λ l 0 := by
  intro κ _ _ hl Y b s hb B q t hq F L φ hφ x hx
  have : IsIso x := ⟨b, hx, hb.ext' (by simp [hx]) fun i => i.elim0⟩
  obtain ⟨h₁, h₂, h₃⟩ := hA (hb.succ hq)
  have v : Van ((singleTerm₂ Λ B).obj F) 1 := fun n hn => h1 κ hl B (q ≫ b) (td_univ_of_tdu h₃) F n (by simpa using hn)
  have v2 := (((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cart_isCartesianOfDegree x L)).acyc.van 1).2 ((hφ.acyc.van 1).1 v)
  exact (isLE_iff_hypercohomology _ _).2 fun n hn => v2 n (by simp at hn; omega)
theorem trdeg_pt_le {κ K : Type} [Field κ] [Field K] [Algebra κ K] {X : SmallScheme₂} (f : X ⟶ Sp κ) (q : Sp K ⟶ X)
    (hq : q ≫ f = specMapOfRingHom₂ (algebraMap κ K)) (e : ℕ) (h : Algebra.trdeg κ K ≤ e) :
    TranscendenceDegreeLEOn f {q (IsLocalRing.closedPoint K)} e := by
  rw [TranscendenceDegreeLEOn.pt_iff]
  let _ := resAlg f (q (IsLocalRing.closedPoint K))
  set φ := X.descResidueField (Scheme.stalkClosedPointTo q)
  have hqφ : Spec.map φ ≫ X.fromSpecResidueField _ = q :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X q
  have hcomm : Spec.preimage (X.fromSpecResidueField (q (IsLocalRing.closedPoint K)) ≫ f) ≫ φ =
      CommRingCat.ofHom (algebraMap κ K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, hqφ, hq]
  let g : X.residueField (q (IsLocalRing.closedPoint K)) →ₐ[κ] K :=
    { toRingHom := φ.hom
      commutes' := fun c => by
        show φ.hom ((Spec.preimage (X.fromSpecResidueField (q (IsLocalRing.closedPoint K)) ≫ f)).hom c) =
          algebraMap κ K c
        rw [← CommRingCat.comp_apply, hcomm]; rfl }
  exact (trdeg_le_of_injective g g.toRingHom.injective).trans h
theorem specMapOfRingHom_comp_eq {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T) :
    specMapOfRingHom₂ ψ ≫ specMapOfRingHom₂ φ = specMapOfRingHom₂ (ψ.comp φ) := by rw [← Spec.map_comp]; rfl
theorem isLE_stalk_of_transcendenceBasis (hF : ProEtFieldSt) (hR : RadSt) (hB : ProEtBCSt) (hA : AffSt) {m : ℕ} (H : ∀ e ≤ m, ArtinStalkBoundRational Λ l e)
    {κ : Type} [Field κ] (hl : (l : κ) ≠ 0) {Y : SmallScheme₂} {b : Y ⟶ Sp κ} {s : Fin m → Γ(Y, ⊤)} (hb : IsAff b s)
    {B : SmallScheme₂} {q : B ⟶ Y} {t : Γ(B, ⊤)} (hq : IsAffineLineOver q t) {F : Sh Λ B} {L : D Λ Y} {φ : DerivedArrowOver q 0 ((singleTerm₂ Λ B).obj F) L}
    (hφ : φ.IsPush) {K : Type} [Field K] [IsAlgClosed K] [Algebra κ K] (τ : Fin m → K) (J : Set (Fin m))
    (hJ : IsTranscendenceBasis κ fun j : J => τ j) (x : Sp K ⟶ Y) (h₁ : x ≫ b = specMapOfRingHom₂ (algebraMap κ K))
    (h₂ : ∀ i, fn x (s i) = (Scheme.ΓSpecIso (.of K)).inv (τ i)) :
    ((derivedEtalePullback Λ x).obj L).IsLE (max 1 ((Nat.card (Jᶜ : Set (Fin m)) : ℤ) + 1)) := by
  have := (hA hb).1
  have := IsAff.isAffineHom hq
  have : IsAffine B := isAffine_of_isAffineHom q
  have : IsQuasiCompactSeparated Y := IsQuasiCompactSeparated.of_isAffine
  have : IsQuasiCompactSeparated B := IsQuasiCompactSeparated.of_isAffine
  let θ : MvPolynomial J κ →ₐ[κ] K := MvPolynomial.aeval fun j : J => τ j
  let _ : Algebra (MvPolynomial J κ) K := θ.toRingHom.toAlgebra
  have inj : Function.Injective (algebraMap (MvPolynomial J κ) K) := hJ.1
  have : Algebra.IsAlgebraic (MvPolynomial J κ) K := ⟨fun y =>
    IsAlgebraic.of_ringHom_of_comp_eq (f := hJ.1.aevalEquiv.toRingEquiv.toRingHom) (g := RingHom.id K) (hJ.isAlgebraic.isAlgebraic y)
      hJ.1.aevalEquiv.surjective Function.injective_id (RingHom.ext fun p => hJ.1.algebraMap_aevalEquiv p)⟩
  obtain ⟨T, o, u, hu, e, _, _, _⟩ := generic_factor hF hR _ K inj
  have hS := isAff_spec κ J
  obtain ⟨π, ⟨p₁, p₂⟩, -⟩ := hS Y b fun j => s j
  have ex : x ≫ π = 𝟙 _ ≫ o ≫ u := by
    rw [Category.id_comp, e]
    refine hS.ext' ?_ fun j => ?_
    · rw [Category.assoc, p₁, h₁, specMapOfRingHom_comp_eq]
      congr 1; exact (θ.comp_algebraMap).symm
    · rw [fn_comp, p₂, h₂, fn_spm_specIso_inv]
      congr 1; exact (MvPolynomial.aeval_X (fun j : J => τ j) j).symm
  have sq := IsPullback.of_hasPullback π (o ≫ u)
  obtain ⟨B', p', g', F', L', φ', χ, sq', hφ', hχ⟩ := baseChange_factor hB hu sq q hφ
  have hY' := ((hb.split J hS p₁ p₂).bc sq).reindex' (Finite.equivFin _).symm
  have hl' : (l : K) ≠ 0 := by rw [← map_natCast (algebraMap κ K)]; exact (map_ne_zero _).2 hl
  have hc : Nat.card (Jᶜ : Set (Fin m)) ≤ m :=
    (Nat.card_le_card_of_injective (Subtype.val : (Jᶜ : Set (Fin m)) → _) Subtype.val_injective).trans (by simp)
  have := H _ hc K hl' _ _ _ hY' B' p' _ (IsAff.bc hq sq') F' L' φ' hφ' (sq.lift x (𝟙 _) ex) (sq.lift_snd _ _ _)
  exact (isLE_pullback_iff_of_cartesian _ hχ x (sq.lift_fst _ _ _) _).2 this
theorem artinStalkBound_of_rational (hF : ProEtFieldSt) (hR : RadSt) (hB : ProEtBCSt) (hA : AffSt) {m : ℕ}
    (H : ∀ e ≤ m, ArtinStalkBoundRational Λ l e) : ArtinStalkBound Λ l m := by
  intro κ _ _ hl Y b s hb B q t hq F L φ hφ x _
  let _ : Algebra κ x.Ω := (Spec.preimage (x.x ≫ b)).hom.toAlgebra
  have hx : x.x ≫ b = specMapOfRingHom₂ (algebraMap κ x.Ω) := (Spec.map_preimage _).symm
  obtain ⟨K, _, _, _, i, τ, J, hτ, hJ⟩ := exists_alg_sub κ x.Ω fun a => (Scheme.ΓSpecIso (.of x.Ω)).hom (fn x.x (s a))
  obtain ⟨y, ⟨h₁, h₂⟩, -⟩ := hb (Sp K) (specMapOfRingHom₂ (algebraMap κ K)) fun a => (Scheme.ΓSpecIso (.of K)).inv (τ a)
  have e : specMapOfRingHom₂ (i : K →+* x.Ω) ≫ y = x.x := hb.ext' (by rw [Category.assoc, h₁, hx, specMapOfRingHom_comp_eq, i.comp_algebraMap])
    fun a => by
      rw [fn_comp, h₂, fn_spm_specIso_inv]
      show (Scheme.ΓSpecIso (.of x.Ω)).inv (i (τ a)) = _
      rw [hτ]; exact (Scheme.ΓSpecIso (.of x.Ω)).hom_inv_id_apply _
  have h0 := isLE_stalk_of_transcendenceBasis hF hR hB hA H hl hb hq hφ τ J hJ y h₁ h₂
  have h1 : ((derivedEtalePullback Λ x.x).obj L).IsLE (max 1 ((Nat.card (Jᶜ : Set (Fin m)) : ℤ) + 1)) :=
    (isLE_pullback_iff_of_cartesian _ (DerivedArrowOver.cart_isCartesianOfDegree y L) x.x e _).2 (IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _ (add_zero _))
  have hc : Nat.card J + Nat.card (Jᶜ : Set (Fin m)) = m := by
    have := Set.ncard_add_ncard_compl J
    simpa using this
  refine ⟨DerivedCategory.TStructure.t.isLE_of_le _ _ _
    (show max 1 ((Nat.card (Jᶜ : Set (Fin m)) : ℤ) + 1) ≤ _ by omega), fun d hd => ?_⟩
  have hp : x.pt = y (IsLocalRing.closedPoint K) := by
    refine (congrArg (fun u : Sp x.Ω ⟶ Y => u (IsLocalRing.closedPoint x.Ω)) e).symm.trans ?_
    exact (Scheme.Hom.comp_apply _ _ _).trans (congrArg y (Subsingleton.elim _ _))
  have hlt : d < Nat.card J := by
    by_contra hn
    refine hd (hp ▸ trdeg_pt_le b y h₁ d ?_)
    rw [← hJ.cardinalMk_eq_trdeg, ← Nat.cast_card]
    exact_mod_cast Nat.le_of_not_lt hn
  exact DerivedCategory.TStructure.t.isLE_of_le _ _ _ (show max 1 ((Nat.card (Jᶜ : Set (Fin m)) : ℤ) + 1) ≤ _ by omega)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ}
theorem artinVanishing_of_supp_of_one_of_local [Coef Λ l k] (hsupp : SuppSt Λ) (h1 : AV Λ 1) (hloc : ∀ c, AV Λ c → LocSt Λ l c) (d : ℕ) : AV Λ d :=
  artinVanishing_of_artinStalkBound AV.zero h1 (fun h => AV.of_aff h) hsupp affSt (fun m _ h => artinStalkBound_of_rational proEtFieldSt radSt proEtBCSt affSt
    fun e he => (Nat.eq_zero_or_pos e).elim (fun h0 => h0 ▸ artinStalkBoundRational_zero affSt h1)
      fun hp => stalkBound_rational_points e hp affSt (hloc e (h e he))) d
theorem artin_of [Coef Λ l k] (hsupp : SuppSt Λ) (h1 : AV Λ 1) (hloc : ∀ c, AV Λ c → LocSt Λ l c)
    {X : SmallScheme₂} {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0) [IsAffine X] (f : X ⟶ Sp κ)
    [LocallyOfFiniteType f] (d : ℕ)
    (hd : ∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (x : Sp Ω ⟶ X), x ≫ f = specMapOfRingHom₂ (algebraMap κ Ω) → IsPreimmersion x →
      Algebra.trdeg κ Ω ≤ d) (F : Sh Λ X) (n : ℤ) (hn : d < n) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj F) n) :=
  artinVanishing_of_supp_of_one_of_local hsupp h1 hloc d κ hl X f (td_univ_of_tdu hd) F n hn
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ}
theorem localVanishing_of_artinVanishing [Coef Λ l k] (c : ℕ) (h : AV Λ c) : LocSt Λ l c :=
  locSt_of proEtBCSt proEtFieldSt radSt etaleTrdegBound_holds genericFibreTrdegBound_holds c h
theorem artinVanishing_of_supp_of_one [Coef Λ l k] (hsupp : SuppSt Λ) (h1 : AV Λ 1) (d : ℕ) : AV Λ d := artinVanishing_of_supp_of_one_of_local hsupp h1 localVanishing_of_artinVanishing d
end EtaleCohomologyTheory
end
end
section
open scoped TensorProduct
open Polynomial
noncomputable section
namespace EtaleCohomologyTheory
namespace Cv
variable {R S : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [Algebra R S] [Algebra.Etale R S]

theorem exists_mul_eq (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] (e : K ⊗[R] S) :
    ∃ (r : R) (s : S), r ≠ 0 ∧ algebraMap R (K ⊗[R] S) r * e = Algebra.TensorProduct.includeRight s := by
  induction e using TensorProduct.induction_on with
  | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
  | tmul k s =>
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) k
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbK : algebraMap R K b ≠ 0 := by simpa using (IsFractionRing.injective R K).ne hb0
    refine ⟨b, a • s, hb0, ?_⟩
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      Algebra.TensorProduct.includeRight_apply, mul_div_cancel₀ _ hbK, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  | add x y hx hy =>
    obtain ⟨r, s, hr, h⟩ := hx
    obtain ⟨r', s', hr', h'⟩ := hy
    refine ⟨r * r', algebraMap R S r' * s + algebraMap R S r * s', mul_ne_zero hr hr', ?_⟩
    simp only [map_add, map_mul, mul_add, ← h, ← h', AlgHom.commutes]
    ring

theorem mem_range_of_isIntegral (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] (e : K ⊗[R] S)
    (he : IsIntegral R e) :
    e ∈ Set.range (Algebra.TensorProduct.includeRight : S →ₐ[R] K ⊗[R] S) := by
  set ι : S →ₐ[R] K ⊗[R] S := Algebra.TensorProduct.includeRight with hι
  have ιinj : Function.Injective ι :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K)
  obtain ⟨r, s, hr, hrs⟩ := exists_mul_eq K e
  set rS := algebraMap R S r with hrS
  have unitr : IsUnit (algebraMap R (K ⊗[R] S) r) := by
    rw [IsScalarTower.algebraMap_apply R K (K ⊗[R] S)]
    exact ((IsUnit.mk0 _ (by simpa using (IsFractionRing.injective R K).ne hr)) : IsUnit (algebraMap R K r)).map _
  have ιr : ι rS = algebraMap R (K ⊗[R] S) r := by simp [hrS]
  have nzd : ∀ x : S, rS * x = 0 → x = 0 := fun x hx => by
    have := congrArg ι hx
    rw [map_mul, ιr, map_zero] at this
    exact ιinj (by simpa using (unitr.mul_right_eq_zero).mp this)
  let I : Ideal S :=
    { carrier := {x | ∃ y, x * s = rS * y}
      add_mem' := by
        rintro a b ⟨y, hy⟩ ⟨z, hz⟩
        exact ⟨y + z, by rw [add_mul, hy, hz, mul_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨y, hy⟩
        exact ⟨c * y, by simp only [smul_eq_mul]; rw [mul_assoc, hy]; ring⟩ }
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨q, hq, hIq⟩ := Ideal.exists_le_maximal I hne
    have hqp := hq.isPrime
    let Sq := Localization.AtPrime q
    obtain ⟨hd, hic⟩ := Algebra.Etale.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime R S q Sq
    let F := FractionRing Sq
    have rq0 : algebraMap S Sq rS ≠ 0 := by
      intro h0
      obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl Sq rS).mp h0
      have : (m : S) = 0 := nzd _ (by rw [mul_comm]; exact hm)
      exact m.2 (by rw [this]; exact q.zero_mem)
    have rF0 : algebraMap S F rS ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply S Sq F]
      simpa using (IsFractionRing.injective Sq F).ne rq0
    obtain ⟨p, pm, hp⟩ := he
    let z : F := algebraMap S F s / algebraMap S F rS
    have hz : algebraMap S F rS * z = algebraMap S F s := mul_div_cancel₀ _ rF0
    have h1 : aeval s (p.scaleRoots r) = 0 := by
      apply ιinj
      rw [map_zero, ← Polynomial.aeval_algHom_apply, ← hrs, aeval_def]
      rw [Polynomial.scaleRoots_eval₂_mul, hp, mul_zero]
    have h2 : aeval z p = 0 := by
      have h3 : aeval (algebraMap S F s) (p.scaleRoots r) = 0 := by
        rw [Polynomial.aeval_algebraMap_apply, h1, map_zero]
      have h4 : algebraMap S F rS = algebraMap R F r := (IsScalarTower.algebraMap_apply R S F r).symm
      rw [← hz, h4, aeval_def, Polynomial.scaleRoots_eval₂_mul, ← aeval_def] at h3
      exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero _ (h4 ▸ rF0))
    have zint : IsIntegral Sq z := IsIntegral.tower_top (R := R) ⟨p, pm, by rwa [← aeval_def]⟩
    obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp zint
    obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl x
    have h5 : algebraMap S Sq rS * algebraMap S Sq a = algebraMap S Sq s * algebraMap S Sq (b : S) := by
      apply IsFractionRing.injective Sq F
      have h6 := IsLocalization.mk'_spec Sq a b
      rw [← h6]
      simp only [map_mul, hx, ← IsScalarTower.algebraMap_apply S Sq F]
      linear_combination (algebraMap S F (b : S)) * hz
    rw [← map_mul, ← map_mul] at h5
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists q.primeCompl Sq).mp h5
    have : (c : S) * b ∈ I := ⟨c * a, by linear_combination -hc⟩
    exact (q.primeCompl.mul_mem c.2 b.2) (hIq this)
  obtain ⟨y, hy⟩ : (1 : S) ∈ I := hI ▸ Submodule.mem_top
  refine ⟨y, ?_⟩
  apply unitr.mul_left_cancel
  rw [hrs, ← ιr, ← map_mul, ← hy, one_mul]
end Cv
end EtaleCohomologyTheory
end
end
section
open scoped TensorProduct
open Polynomial
noncomputable section
namespace EtaleCohomologyTheory
namespace Cv

theorem regular_of_pi {I : Type} [Finite I] (T : I → Type) [∀ i, CommRing (T i)]
    [∀ i, IsDedekindDomain (T i)] (hT : ∀ i, ∀ m : Ideal (T i), m.IsMaximal → m ≠ ⊥)
    (n : Ideal (Π i, T i)) [hn : n.IsMaximal] :
    IsRegularLocalRing (Localization.AtPrime n) ∧ ringKrullDim (Localization.AtPrime n) = 1 := by
  classical
  cases nonempty_fintype I
  have hnp := hn.isPrime
  obtain ⟨i, hi⟩ : ∃ i, (Pi.single i 1 : Π i, T i) ∉ n := by
    by_contra hc
    push Not at hc
    apply hnp.ne_top
    rw [Ideal.eq_top_iff_one, ← Finset.univ_sum_single (1 : Π i, T i)]
    exact n.sum_mem fun j _ => hc j
  let π : (Π i, T i) →+* T i := Pi.evalRingHom T i
  have πs : Function.Surjective π := Function.surjective_eval i
  let m := n.map π
  have sing : ∀ x : Π i, T i, π x = 0 → x ∈ n := fun x hx => by
    have : (Pi.single i 1 : Π i, T i) * x = 0 := by
      ext j
      by_cases h : j = i
      · subst h; simpa [π] using hx
      · simp [Pi.single_eq_of_ne h]
    exact (hnp.mem_or_mem (this ▸ n.zero_mem)).resolve_left hi
  have hmem : ∀ x, π x ∈ m ↔ x ∈ n := fun x => by
    refine ⟨fun h => ?_, fun h => Ideal.mem_map_of_mem _ h⟩
    obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective π πs).mp h
    have := n.add_mem hy (sing (x - y) (by simp [hxy]))
    simpa using this
  have hmax : m.IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective π πs hn).resolve_left fun h => ?_
    exact hnp.ne_top ((Ideal.eq_top_iff_one _).mpr ((hmem 1).mp (by rw [map_one]; exact (show m = ⊤ from h) ▸ Submodule.mem_top)))
  have hmp := hmax.isPrime
  let L := Localization.AtPrime m
  let _ : Algebra (Π i, T i) L := ((algebraMap (T i) L).comp π).toAlgebra
  have alg : ∀ x, algebraMap (Π i, T i) L x = algebraMap (T i) L (π x) := fun _ => rfl
  have : IsLocalization n.primeCompl L := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ?_⟩
    · rw [alg]
      exact IsLocalization.map_units L (⟨π y, fun h => y.2 ((hmem _).mp h)⟩ : m.primeCompl)
    · obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl z
      obtain ⟨x, rfl⟩ := πs a
      obtain ⟨y, hy⟩ := πs b
      refine ⟨(x, ⟨y, fun h => b.2 (hy ▸ (hmem y).mpr h)⟩), ?_⟩
      simp only [alg, hy, IsLocalization.mk'_spec]
    · rw [alg, alg] at h
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists m.primeCompl L).mp h
      obtain ⟨c', hc'⟩ := πs c
      have hne : (c' * Pi.single i 1 : Π i, T i) ∉ n := fun h =>
        c.2 (hc' ▸ (hmem _).mpr ((hnp.mem_or_mem h).resolve_right hi))
      refine ⟨⟨_, hne⟩, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj
        have h' : π c' * π x = π c' * π y := by rw [hc']; exact hc
        simpa [π] using h'
      · simp [Pi.single_eq_of_ne hj]
  have hdvr : IsDiscreteValuationRing L :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (T i) (hT i m hmax) L
  let e : Localization.AtPrime n ≃+* L := (IsLocalization.algEquiv n.primeCompl (Localization.AtPrime n) L).toRingEquiv
  exact ⟨IsRegularLocalRing.of_ringEquiv e.symm,
    (ringKrullDim_eq_of_ringEquiv e).trans (IsDiscreteValuationRing.ringKrullDim_eq_one L)⟩

theorem isIntegral_pi {R : Type} [CommRing R] {I : Type} [Finite I] {L : I → Type} [∀ i, CommRing (L i)]
    [∀ i, Algebra R (L i)] (y : Π i, L i) (h : ∀ i, IsIntegral R (y i)) : IsIntegral R y := by
  classical
  cases nonempty_fintype I
  choose p pm hp using h
  refine ⟨∏ i, p i, monic_prod_of_monic _ _ fun i _ => pm i, ?_⟩
  rw [← aeval_def]
  ext i
  have := Polynomial.aeval_algHom_apply (Pi.evalAlgHom R L i) y (∏ i, p i)
  refine this.symm.trans ?_
  simp only [Pi.evalAlgHom_apply, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [aeval_def]; exact hp i)

theorem regular_transport {A B : Type} [CommRing A] [CommRing B] (ψ : A ≃+* B) (n : Ideal A) [hn : n.IsMaximal]
    (h : ∀ (n' : Ideal B) [n'.IsMaximal], IsRegularLocalRing (Localization.AtPrime n') ∧
      ringKrullDim (Localization.AtPrime n') = 1) :
    IsRegularLocalRing (Localization.AtPrime n) ∧ ringKrullDim (Localization.AtPrime n) = 1 := by
  have hm : (n.comap ψ.symm).IsMaximal := Ideal.comap_isMaximal_of_surjective _ ψ.symm.surjective
  obtain ⟨h1, h2⟩ := h (n.comap ψ.symm)
  have hp := hn.isPrime
  have hH : Submonoid.map ψ.toMonoidHom n.primeCompl = (n.comap ψ.symm).primeCompl := by
    ext x
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, Ideal.mem_comap]
    refine ⟨?_, fun h => ⟨ψ.symm x, h, by simp⟩⟩
    rintro ⟨y, hy, rfl⟩
    simpa using hy
  let e : Localization.AtPrime n ≃+* Localization.AtPrime (n.comap ψ.symm) :=
    IsLocalization.ringEquivOfRingEquiv _ _ ψ hH
  exact ⟨IsRegularLocalRing.of_ringEquiv e.symm, (ringKrullDim_eq_of_ringEquiv e).trans h2⟩
end Cv
end EtaleCohomologyTheory
end
end
section
open scoped TensorProduct
open Polynomial
noncomputable section
namespace EtaleCohomologyTheory
namespace Cv

theorem integralClosure_etale (R S : Type) [CommRing R] [IsDedekindDomain R] (hR : ¬ IsField R) [CommRing S]
    [Algebra R S] [Algebra.Etale R S] :
    Module.Finite R (integralClosure R S) ∧ ∀ (n : Ideal (integralClosure R S)) [n.IsMaximal],
      IsRegularLocalRing (Localization.AtPrime n) ∧ ringKrullDim (Localization.AtPrime n) = 1 := by
  classical
  let K := FractionRing R
  let E := K ⊗[R] S
  obtain ⟨I, _, L, _, _, e, h⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K E).mp inferInstance
  cases nonempty_fintype I
  let _ : ∀ i, Algebra R (L i) := fun i => ((algebraMap K (L i)).comp (algebraMap R K)).toAlgebra
  have : ∀ i, IsScalarTower R K (L i) := fun i => .of_algebraMap_eq' rfl
  have : ∀ i, Module.Finite K (L i) := fun i => (h i).1
  have : ∀ i, Algebra.IsSeparable K (L i) := fun i => (h i).2
  let T : I → Type := fun i => integralClosure R (L i)
  let _ : ∀ i, CommRing (T i) := fun i => inferInstanceAs (CommRing (integralClosure R (L i)))
  let _ : ∀ i, Algebra R (T i) := fun i => inferInstanceAs (Algebra R (integralClosure R (L i)))
  have : ∀ i, IsDedekindDomain (T i) := fun i => integralClosure.isDedekindDomain R K (L i)
  have : ∀ i, Module.Finite R (T i) := fun i => IsIntegralClosure.finite R K (L i) (T i)
  let ι : S →ₐ[R] E := Algebra.TensorProduct.includeRight
  have ιinj : Function.Injective ι :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K)
  let eR : E ≃ₐ[R] Π i, L i := e.restrictScalars R
  let θ : integralClosure R S →ₐ[R] Π i, L i := (eR.toAlgHom.comp ι).comp (integralClosure R S).val
  have θint : ∀ (x : integralClosure R S) i, IsIntegral R (θ x i) := fun x i =>
    x.2.map (((Pi.evalAlgHom R L i).comp eR.toAlgHom).comp ι)
  let ψ : integralClosure R S →ₐ[R] Π i, T i :=
    AlgHom.pi fun i => ((Pi.evalAlgHom R L i).comp θ).codRestrict (integralClosure R (L i)) fun x => θint x i
  have ψinj : Function.Injective ψ := fun x y hxy => by
    apply Subtype.ext
    apply ιinj
    apply eR.injective
    ext i
    exact congrArg Subtype.val (congrFun hxy i)
  have ψsurj : Function.Surjective ψ := fun t => by
    have hy : IsIntegral R (eR.symm fun i => (t i : L i)) :=
      (isIntegral_pi _ fun i => (t i).2).map eR.symm.toAlgHom
    obtain ⟨s, hs⟩ := mem_range_of_isIntegral K _ hy
    have hsint : IsIntegral R s := (isIntegral_algHom_iff ι ιinj).mp (by rw [show ι s = _ from hs]; exact hy)
    refine ⟨⟨s, hsint⟩, ?_⟩
    ext i
    have : eR (ι s) i = t i := by rw [show ι s = _ from hs]; simp
    exact this
  let Ψ : integralClosure R S ≃ₐ[R] Π i, T i := AlgEquiv.ofBijective ψ ⟨ψinj, ψsurj⟩
  refine ⟨Module.Finite.equiv Ψ.symm.toLinearEquiv, fun n _ => ?_⟩
  have hT : ∀ i, ∀ m : Ideal (T i), m.IsMaximal → m ≠ ⊥ := fun i m hm => ?_
  · have key : ∀ (n' : Ideal (Π i, T i)) [n'.IsMaximal], IsRegularLocalRing (Localization.AtPrime n') ∧
        ringKrullDim (Localization.AtPrime n') = 1 := fun n' _ => regular_of_pi T hT n'
    exact regular_transport Ψ.toRingEquiv n key
  refine Ring.ne_bot_of_isMaximal_of_not_isField hm fun hf => hR ?_
  have hinj : Function.Injective (algebraMap R (L i)) :=
    (algebraMap K (L i)).injective.comp (IsFractionRing.injective R K)
  exact isField_of_isIntegral_of_isField (R := R) (S := T i) (fun a b h => hinj (congrArg Subtype.val h)) hf
end Cv
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
noncomputable section
namespace EtaleCohomologyTheory
namespace Cv

def cm {T : SmallScheme₂} {A : CommRingCat.{0}} (y : T ⟶ Spec A) : A ⟶ Γ(T, ⊤) := (Scheme.ΓSpecIso A).inv ≫ y.appTop

theorem cm_apply {T : SmallScheme₂} {A : CommRingCat.{0}} (y : T ⟶ Spec A) (a : A) :
    (cm y).hom a = fn y ((Scheme.ΓSpecIso A).inv a) := rfl

theorem cm_inj {T : SmallScheme₂} {A : CommRingCat.{0}} {y y' : T ⟶ Spec A} (h : cm y = cm y') : y = y' :=
  ext_of_isAffine ((cancel_epi (Scheme.ΓSpecIso A).inv).mp h)

theorem fn_comp {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  simp only [fn, Scheme.Hom.comp_appTop]
  rfl

theorem cm_comp {T : SmallScheme₂} {A B : CommRingCat.{0}} (y : T ⟶ Spec B) (ψ : A ⟶ B) :
    cm (y ≫ Spec.map ψ) = ψ ≫ cm y := by
  simp [cm, Scheme.ΓSpecIso_inv_naturality_assoc]

theorem cm_mk {T : SmallScheme₂} {A : CommRingCat.{0}} (φ : A ⟶ Γ(T, ⊤)) : cm (T.toSpecΓ ≫ Spec.map φ) = φ := by
  rw [cm_comp]
  have : cm T.toSpecΓ = 𝟙 _ := by simp [cm, Scheme.toSpecΓ_appTop]
  rw [this, Category.comp_id]

theorem isA1_spec_polynomial (R : Type) [CommRing R] :
    IsAffineLineOver (specMapOfRingHom₂ (algebraMap R R[X])) ((Scheme.ΓSpecIso (.of R[X])).inv X) := by
  intro T g s
  let r : R →+* Γ(T, ⊤) := (cm g).hom
  let φ : R[X] →+* Γ(T, ⊤) := eval₂RingHom r (s ())
  have hφ : cm (T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) = CommRingCat.ofHom φ := cm_mk _
  refine ⟨T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ), ⟨?_, fun _ => ?_⟩, ?_⟩
  · apply cm_inj
    rw [cm_comp, hφ]
    ext x
    simp [φ, r]
  · rw [← cm_apply, hφ]
    simp [φ]
  · rintro y ⟨h1, h2⟩
    apply cm_inj
    rw [hφ]
    ext : 1
    apply Polynomial.ringHom_ext
    · intro a
      have h3 : CommRingCat.ofHom (algebraMap R R[X]) ≫ cm y = cm g := by rw [← cm_comp, h1]
      have h4 := congrArg (fun c => c.hom a) h3
      simpa [φ, r] using h4
    · have := h2 ()
      rw [← cm_apply] at this
      simpa [φ] using this

theorem nonempty_iso_spec_polynomial_of_isA1 (κ : Type) [Field κ] {A : SmallScheme₂} {f : A ⟶ Sp κ} {t : Γ(A, ⊤)} (h : IsAffineLineOver f t) :
    Nonempty (A ≅ Sp κ[X]) := by
  have hs := isA1_spec_polynomial κ
  set t₀ := (Scheme.ΓSpecIso (.of κ[X])).inv X
  obtain ⟨b, ⟨hb1, hb2⟩, -⟩ := hs A f fun _ => t
  obtain ⟨a, ⟨ha1, ha2⟩, -⟩ := h (Sp κ[X]) (specMapOfRingHom₂ (algebraMap κ κ[X])) fun _ => t₀
  have hb2' := hb2 ()
  have ha2' := ha2 ()
  refine ⟨⟨b, a, ?_, ?_⟩⟩
  · obtain ⟨c, -, hc⟩ := h A f fun _ => t
    rw [hc (b ≫ a) ⟨by simp [ha1, hb1], fun _ => by rw [fn_comp, ha2', hb2']⟩,
      hc (𝟙 A) ⟨by simp, fun _ => by simp [fn]⟩]
  · obtain ⟨c, -, hc⟩ := hs (Sp κ[X]) (specMapOfRingHom₂ (algebraMap κ κ[X])) fun _ => t₀
    rw [hc (a ≫ b) ⟨by simp [ha1, hb1], fun _ => by rw [fn_comp, hb2', ha2']⟩,
      hc (𝟙 _) ⟨by simp, fun _ => by simp [fn]⟩]

theorem chart_ring (κ : Type) [Field κ] {P A : SmallScheme₂} (j : A ⟶ P) [IsOpenImmersion j] (e : A ≅ Sp κ[X]) :
    IsAffineOpen (j ''ᵁ ⊤) ∧ IsDedekindDomain Γ(P, j ''ᵁ ⊤) ∧ ¬ IsField Γ(P, j ''ᵁ ⊤) := by
  have : IsAffine A := .of_isIso e.hom
  let ρ : Γ(P, j ''ᵁ ⊤) ≅ CommRingCat.of κ[X] :=
    (j.appIso ⊤) ≪≫ Scheme.Γ.mapIso e.symm.op ≪≫ Scheme.ΓSpecIso _
  let ρ' : Γ(P, j ''ᵁ ⊤) ≃+* κ[X] := ρ.commRingCatIsoToRingEquiv
  have hd : IsDomain Γ(P, j ''ᵁ ⊤) := ρ'.toMulEquiv.isDomain _
  have hp : IsPrincipalIdealRing Γ(P, j ''ᵁ ⊤) := IsPrincipalIdealRing.of_surjective ρ'.symm.toRingHom ρ'.symm.surjective
  refine ⟨(isAffineOpen_top A).image_of_isOpenImmersion j, inferInstance, fun hf => ?_⟩
  exact Polynomial.not_isField κ (MulEquiv.isField hf ρ'.symm.toMulEquiv)
end Cv
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
namespace Cv
variable {U P : SmallScheme₂}

theorem chart_alg (f : U ⟶ P) [Etale f] [IsAffineHom f] {V : P.Opens} (hV : IsAffineOpen V)
    [IsDedekindDomain Γ(P, V)] (hn : ¬ IsField Γ(P, V)) :
    letI := (f.app V).hom.toAlgebra
    Module.Finite Γ(P, V) (integralClosure Γ(P, V) Γ(U, f ⁻¹ᵁ V)) ∧
      ∀ (n : Ideal (integralClosure Γ(P, V) Γ(U, f ⁻¹ᵁ V))) [n.IsMaximal],
        IsRegularLocalRing (Localization.AtPrime n) ∧ ringKrullDim (Localization.AtPrime n) = 1 := by
  let _ := (f.app V).hom.toAlgebra
  have h : (f.appLE V (f ⁻¹ᵁ V) le_rfl).hom.Etale := f.etale_appLE hV (hV.preimage f) le_rfl
  rw [← Scheme.Hom.app_eq_appLE] at h
  have : Algebra.Etale Γ(P, V) Γ(U, f ⁻¹ᵁ V) := h.toAlgebra
  exact integralClosure_etale _ _ hn

theorem stalk_regular {X : SmallScheme₂} {W : X.Opens} (hW : IsAffineOpen W) {x : X} (hx : x ∈ W)
    (hcl : IsClosed ({x} : Set X)) {B : Type} [CommRing B] (ρ : Γ(X, W) ≃+* B)
    (H : ∀ (n : Ideal B) [n.IsMaximal], IsRegularLocalRing (Localization.AtPrime n) ∧
      ringKrullDim (Localization.AtPrime n) = 1) :
    IsRegularLocalRing (X.presheaf.stalk x) ∧ ringKrullDim (X.presheaf.stalk x) = 1 := by
  set p := hW.primeIdealOf ⟨x, hx⟩ with hp
  have hfp : hW.fromSpec p = x := hW.fromSpec_primeIdealOf ⟨x, hx⟩
  have hpc : IsClosed ({p} : Set (PrimeSpectrum Γ(X, W))) := by
    have : ({p} : Set (PrimeSpectrum Γ(X, W))) = hW.fromSpec ⁻¹' {x} := by
      ext q
      simp only [Set.mem_singleton_iff]
      refine ⟨fun h => h ▸ hfp, fun h => hW.fromSpec.isOpenEmbedding.injective (h.trans hfp.symm)⟩
    rw [this]
    exact hcl.preimage hW.fromSpec.continuous
  have hmax : p.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hpc
  obtain ⟨h1, h2⟩ := regular_transport ρ p.asIdeal H
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : W)
  have hl := hW.isLocalization_stalk ⟨x, hx⟩
  let e : Localization.AtPrime p.asIdeal ≃+* X.presheaf.stalk x :=
    (IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal) (X.presheaf.stalk x)).toRingEquiv
  exact ⟨IsRegularLocalRing.of_ringEquiv e, (ringKrullDim_eq_of_ringEquiv e).symm.trans h2⟩

set_option backward.isDefEq.respectTransparency false in
theorem isFinite_fromNormalization (f : U ⟶ P) [QuasiCompact f] [QuasiSeparated f] {ι : Type} (V : ι → P.Opens) (hV : ∀ i, IsAffineOpen (V i))
    (hc : ⨆ i, V i = ⊤)
    (h : ∀ i, letI := (f.app (V i)).hom.toAlgebra
      Module.Finite Γ(P, V i) (integralClosure Γ(P, V i) Γ(U, f ⁻¹ᵁ V i))) :
    IsFinite f.fromNormalization := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite) _ hc]
  intro i
  let W : P.affineOpens := ⟨V i, hV i⟩
  let e := IsOpenImmersion.isoOfRangeEq (f.fromNormalization ⁻¹ᵁ W).ι (f.normalizationOpenCover.f W)
      (by simpa using congr($(f.fromNormalization_preimage W).1))
  change IsFinite (f.fromNormalization ∣_ W.1)
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsFinite e.inv,
    ← MorphismProperty.cancel_right_of_respectsIso @IsFinite _ W.2.isoSpec.hom]
  have : (f.normalizationDiagramMap.app (.op W.1)).hom.Finite := by
    let := (f.app W).hom.toAlgebra
    have := h i
    change (algebraMap Γ(P, W) (integralClosure Γ(P, W) Γ(U, f ⁻¹ᵁ W))).Finite
    exact RingHom.finite_algebraMap.mpr this
  convert! (IsFinite.SpecMap_iff _).mpr this
  rw [← cancel_mono W.2.fromSpec]
  simp [IsAffineOpen.isoSpec_hom, e, Scheme.Hom.ι_fromNormalization]
end Cv
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
noncomputable section
namespace EtaleCohomologyTheory

theorem stCurve : StCurve := by
  intro κ _ _ Q U _ h _
  let f : U ⟶ Q.P := h ≫ Q.j
  have hsep : IsAffineHom f := by
    have : IsAffineHom (f ≫ Q.p) := inferInstance
    exact IsAffineHom.of_comp f Q.p
  have hlqf : LocallyQuasiFinite f := .of_formallyUnramified_of_locallyOfFiniteType f
  obtain ⟨eA⟩ := Cv.nonempty_iso_spec_polynomial_of_isA1 κ Q.a1
  obtain ⟨eA'⟩ := Cv.nonempty_iso_spec_polynomial_of_isA1 κ Q.a1'
  obtain ⟨a1, a2, a3⟩ := Cv.chart_ring κ Q.j eA
  obtain ⟨b1, b2, b3⟩ := Cv.chart_ring κ Q.j' eA'
  let V : Bool → Q.P.Opens := fun b => cond b (Q.j ''ᵁ ⊤) (Q.j' ''ᵁ ⊤)
  have hV : ∀ b, IsAffineOpen (V b) := fun b => by cases b <;> assumption
  have hc : ⨆ b, V b = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [TopologicalSpace.Opens.mem_iSup]
    rcases Q.cov x with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ⟨true, y, trivial, hy⟩
    · exact ⟨false, y, trivial, hy⟩
  have hD : ∀ b, IsDedekindDomain Γ(Q.P, V b) := fun b => by cases b <;> assumption
  have hN : ∀ b, ¬ IsField Γ(Q.P, V b) := fun b => by cases b <;> assumption
  have hfin : IsFinite f.fromNormalization :=
    Cv.isFinite_fromNormalization f V hV hc fun b => (Cv.chart_alg f (hV b) (hN b)).1
  refine ⟨f.normalization, f.fromNormalization, f.toNormalization, hfin, inferInstance,
    by simp [f], f.toNormalization.denseRange, ?_⟩
  refine smoothOfRelativeDimension_of_forall_isClosed_isRegularLocalRing_stalk κ _ 1 fun c hcl => ?_
  obtain ⟨b, hb⟩ : ∃ b, f.fromNormalization c ∈ V b := by
    have : f.fromNormalization c ∈ ⨆ b, V b := hc ▸ trivial
    exact TopologicalSpace.Opens.mem_iSup.mp this
  have := Cv.stalk_regular ((hV b).preimage f.fromNormalization) (x := c) hb hcl
    (f.normalizationObjIso (hV b)).commRingCatIsoToRingEquiv (Cv.chart_alg f (hV b) (hN b)).2
  simpa using this
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ}
theorem artinVanishing_of_supp [Coef Λ l k] (hsupp : SuppSt Λ) (d : ℕ) : AV Λ d :=
  artinVanishing_of_supp_of_one hsupp (AV.one_of_loc stCurve affSt (localVanishing_of_artinVanishing 0 AV.zero)) d
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {l k : ℕ}
theorem AV.all [Coef Λ l k] (d : ℕ) : AV Λ d :=
  artinVanishing_of_supp (fun h κ _ _ hl X _ f _ G hG n hn => AV.supp h κ hl X f G hG n hn) d
theorem artin' [hΛ : Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0) [IsAffine X] (f : X ⟶ Sp κ)
    [LocallyOfFiniteType f] (d : ℕ)
    (hd : ∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (x : Sp Ω ⟶ X), x ≫ f = specMapOfRingHom₂ (algebraMap κ Ω) → IsPreimmersion x →
      Algebra.trdeg κ Ω ≤ d) (F : Sh Λ X) (n : ℤ) (hn : d < n) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj F) n) :=
  AV.all d κ hl X f (td_univ_of_tdu hd) F n hn
end EtaleCohomologyTheory
end
end
section
namespace EtaleCohomologyTheory
alias artin := artin'
end EtaleCohomologyTheory
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
namespace ExtensionByZeroVanishing
variable {Λ : Type} [CommRing Λ] {W X Y U : SmallScheme₂}
theorem isCart_unit (f : X ⟶ Y) : (DerivedArrowOver.u f : DerivedArrowOver f 0 (done Λ X) _).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
theorem exists_factor_through_extensionByZero {j : U ⟶ X} [IsOpenImmersion j] {i : Y ⟶ X} [IsClosedImmersion i] (hr : Set.range i = (Set.range j)ᶜ)
    {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J} (he : e.IsExt0) {P : D Λ X} (σ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P)
    (h : (DerivedArrowOver.u i).comp σ i 0 = 0) : ∃ (a : DerivedArrowOver (𝟙 X) 0 (done Λ X) J) (s : DerivedArrowOver (𝟙 X) 0 J P), a.comp s (𝟙 X) 0 = σ := by
  have sq : IsPullback j (𝟙 U) (𝟙 X) j := IsPullback.of_vert_isIso ⟨by simp⟩
  obtain ⟨a, ha, -⟩ := he.bij sq (DerivedArrowOver.u j) (isCart_unit j) 0 (DerivedArrowOver.id _)
  have ha' : ((DerivedArrowOver.u j).comp a j 0).IsCartesianOfDegree := by
    have h3 : ∀ (g) (e1 : j ≫ 𝟙 X = g), ((DerivedArrowOver.u j).comp a (j ≫ 𝟙 X) 0).IsCartesianOfDegree → ((DerivedArrowOver.u j).comp a g 0).IsCartesianOfDegree := by
      rintro _ rfl h; exact h
    refine h3 j (by simp) ?_
    rw [ha]
    exact (DerivedArrowOver.id_isCartesianOfDegree _).comp he.1 _ _
  obtain ⟨Q, T, rfl⟩ := Tri.exists_cone a
  obtain ⟨T', A⟩ := Tri.exists_pull T j _ _ (DerivedArrowOver.cartesianArrow j Q) ha' (isCart_unit j) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hz : IsZero ((derivedEtalePullback Λ j).obj Q) :=
    T'.isCartesianOfDegree_a_iff.1 (DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [A.a]; exact ha') ha')
  have hv : VanOn Q (Set.range i)ᶜ := by
    intro x hx
    rw [hr, compl_compl] at hx
    have hr : Set.range x.x ⊆ Set.range j := by
      rintro _ ⟨p, rfl⟩; rwa [Subsingleton.elim p (IsLocalRing.closedPoint x.Ω)]
    exact Loc.isZero_pullback_comp j (IsOpenImmersion.lift j x.x hr) _ (IsOpenImmersion.lift_fac _ _ _) hz
  have hp := (DerivedArrowOver.cart_isCartesianOfDegree i Q).isPush_closed hv
  obtain ⟨β, hβ⟩ := ((isCart_unit (Λ := Λ) i).bij (𝟙 Y) i (by simp) 0 0 rfl _).2 ((DerivedArrowOver.cartesianArrow i Q).comp T.b i 0)
  obtain ⟨s, hs⟩ := T.ex₂ 0 P σ ((hp 0 0 rfl P).1 (by
    show (DerivedArrowOver.cartesianArrow i Q).comp _ i 0 = (DerivedArrowOver.cartesianArrow i Q).comp _ i 0
    rw [← Loc.asc (ef := i) _ _ _ (by simp) (by simp) (by simp) (by simp), ← hβ]
    show (β.comp (DerivedArrowOver.u i) i 0).comp σ i 0 = _
    rw [Loc.asc (fg := i) _ _ _ (by simp) (by simp) (by simp) (by simp), h, DerivedArrowOver.comp_zero, DerivedArrowOver.comp_zero]))
  exact ⟨T.a, s, hs⟩

variable {κ : Type} [Field κ] [IsAlgClosed κ]
theorem hc_zero {l k : ℕ} [Coef Λ l k] (hl : (l : κ) ≠ 0) {d : ℕ} {f : X ⟶ Sp κ} (hf : Good Λ d f) (j : U ⟶ X)
    [IsOpenImmersion j] [IsAffine U] : ∃ (J : D Λ X) (e : DerivedArrowOver j 0 (done Λ U) J), e.IsExt0 ∧
      ∀ i : ℤ, i < d → Subsingleton (EtaleHypercohomology J i) := by
  obtain ⟨J, e, he, h1, h2⟩ := exists_isExt0 j (done Λ U)
  refine ⟨J, e, he, fun i hi => ?_⟩
  have := h1 0 inferInstance
  have := h2 0 inferInstance
  have := hf.sm
  have : SmoothOfRelativeDimension d (j ≫ f) := by
    rw [← zero_add d]; exact smoothOfRelativeDimension_comp 0 d j f
  have : Smooth (j ≫ f) := SmoothOfRelativeDimension.smooth d _
  obtain ⟨t, ht, -⟩ := poincare (Λ := Λ) hl d
  have hb := ht f hf J 0 0 i (2 * d - i) (by omega)
  have hU := artin (Λ := Λ) hl (j ≫ f) d (trdeg_smooth (j ≫ f) d) (one Λ U) (2 * d - i) (by omega)
  have sq : IsPullback j (𝟙 U) (𝟙 X) j := IsPullback.of_vert_isIso ⟨by simp⟩
  have hs : ∀ v : DerivedArrowOver (𝟙 X) (2 * d - i) (done Λ X) J, v = 0 := fun v => by
    obtain ⟨b, hb⟩ := (he.1.bij (𝟙 U) (j ≫ 𝟙 X) (by simp) (2 * d - i) (2 * d - i) (by omega) (done Λ U)).2
      ((DerivedArrowOver.u j).comp v (j ≫ 𝟙 X) _)
    obtain rfl : b = 0 := hU.elim _ _
    exact (he.bij sq (DerivedArrowOver.u j) (isCart_unit j) (2 * d - i) 0).unique hb.symm (by rw [DerivedArrowOver.comp_zero, DerivedArrowOver.zero_comp])
  refine dual_faithful (Λ := Λ) fun φ => ?_
  obtain ⟨v, rfl⟩ := hb.2 φ
  obtain ⟨w, hw⟩ := hb.2 0
  rw [← hw, hs v, hs w]

theorem ofSh_zero {f : X ⟶ Y} {F : Sh Λ X} {G : Sh Λ Y} : DerivedArrowOver.ofSh (0 : (pb Λ f).obj G ⟶ F) = 0 := by
  rw [← zero_smul Λ (0 : (pb Λ f).obj G ⟶ F), DerivedArrowOver.ofSh_smul, zero_smul]

theorem zero_of_closed (s : Y ⟶ Sp κ) [LocallyOfFiniteType s] {g : Y ⟶ X} {P : D Λ X} [P.IsGE 0] [P.IsLE 0]
    (θ : DerivedArrowOver g 0 (done Λ Y) P) (h : ∀ x : Sp κ ⟶ Y, x ≫ s = 𝟙 _ → (DerivedArrowOver.u x).comp θ (x ≫ g) 0 = 0) : θ = 0 := by
  obtain ⟨F, a, ha⟩ := exists_single_isCartesianOfDegree P 0
  obtain ⟨α, hα⟩ := DerivedArrowOver.ofSh_bij.2 (θ.comp a g 0)
  have h0 : α = 0 := sh_ext_closed s _ _ fun x hx => by
    have h1 : (DerivedArrowOver.u x).comp (DerivedArrowOver.ofSh α) (x ≫ g) 0 = 0 := by
      rw [hα, ← Loc.asc (ef := x ≫ g) _ _ _ rfl (by simp) (by simp) rfl, h x hx, DerivedArrowOver.zero_comp]
    have h2 := (DerivedArrowOver.ofSh_comp ((constantSheafPullbackIso Λ x).hom.app (ModuleCat.of Λ Λ)) α (fg := x ≫ g) rfl).symm.trans h1
    have h3 := DerivedArrowOver.ofSh_bij.1 (h2.trans ofSh_zero.symm)
    rw [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at h3
    rw [h3, Functor.map_zero]
  refine (ha.bij g g (by simp) 0 0 rfl _).1 ?_
  show θ.comp a g 0 = (0 : DerivedArrowOver g 0 (done Λ Y) P).comp a g 0
  rw [← hα, h0, ofSh_zero, DerivedArrowOver.zero_comp]

theorem zero_of_act {P : D Λ (Sp κ)} [P.IsGE 0] [P.IsLE 0] (θ : DerivedArrowOver (𝟙 _) 0 (done Λ (Sp κ)) P)
    (h : ∀ w : EtaleHypercohomology P 0, θ.act w 0 = 0) : θ = 0 := by
  obtain ⟨F, a, ha⟩ := exists_single_isCartesianOfDegree P 0
  refine (ha.bij (𝟙 _) (𝟙 _) (by simp) 0 0 rfl _).1 ?_
  show θ.comp a (𝟙 _) 0 = (0 : DerivedArrowOver (𝟙 _) 0 (done Λ (Sp κ)) P).comp a (𝟙 _) 0
  rw [DerivedArrowOver.zero_comp]
  refine pt_inj _ fun x => ?_
  rw [Loc.asc (fg := 𝟙 _) _ _ _ (by simp) (by simp) (by simp) (by simp), ← DerivedArrowOver.act_id_map _ _ (zero_add 0), h]

theorem act_zero_of_closed {l k : ℕ} [Coef Λ l k] (hl : (l : κ) ≠ 0) {d : ℕ} {f : X ⟶ Sp κ} (hf : Good Λ d f)
    (j : U ⟶ X) [IsOpenImmersion j] [IsAffine U] {P : D Λ X} [P.IsGE 0] [P.IsLE 0] (σ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P)
    (h : ∀ x : Sp κ ⟶ X, x ≫ f = 𝟙 _ → x (IsLocalRing.closedPoint κ) ∉ Set.range j → (DerivedArrowOver.u x).comp σ x 0 = 0)
    (n : ℤ) (hn : n < d) (w : EtaleHypercohomology P n) : σ.act w n = 0 := by
  let Z : TopologicalSpace.Closeds X := ⟨(Set.range j)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  let i := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
  have hr : Set.range i = (Set.range j)ᶜ := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl
  have := hf.pr
  obtain ⟨J, e, he, hJ⟩ := hc_zero hl hf j
  obtain ⟨a, s, rfl⟩ := exists_factor_through_extensionByZero hr he σ (zero_of_closed (i ≫ f) _ fun x hx => by
    rw [← Loc.asc (ef := x ≫ i) _ _ _ rfl (by simp) (by simp) rfl, DerivedArrowOver.cst_comp]
    refine h _ (by simpa using hx) ?_
    rw [← Set.mem_compl_iff, ← hr]
    exact ⟨x (IsLocalRing.closedPoint κ), rfl⟩)
  rw [← DerivedArrowOver.act_act (a := n) (d := 0) (ef := 𝟙 X) a s w (by simp) (zero_add n) (zero_add n) rfl, (hJ n hn).elim (s.act w n) 0]
  exact map_zero (a.actLinearMap n n)
end ExtensionByZeroVanishing
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y : SmallScheme₂} {κ : Type} [Field κ] [IsAlgClosed κ]
namespace ExtensionByZeroVanishing
theorem sum_act {I : Type} [Fintype I] {K L : D Λ X} (n : I → Λ) (θ : I → DerivedArrowOver (𝟙 X) 0 K L) {i : ℤ} (w : EtaleHypercohomology L i) :
    (∑ a, n a • θ a).act w i = ∑ a, n a • (θ a).act w i := by
  rw [DerivedArrowOver.act_id_map _ _ (zero_add i), DerivedArrowOver.sum_comp']
  exact Finset.sum_congr rfl fun a _ => by rw [DerivedArrowOver.smul_comp, DerivedArrowOver.act_id_map _ _ (zero_add i)]
omit [IsAlgClosed κ] in
theorem bij_pts {C : SmallScheme₂} (c : C ⟶ X) (x : Sp κ ⟶ X) :
    Set.BijOn (fun z : {z : Sp κ ⟶ pullback c x // z ≫ pullback.snd c x = 𝟙 _} => z.1 ≫ pullback.fst c x) Set.univ
      {z | z ≫ c = x} := by
  refine ⟨fun z _ => ?_, fun z _ z' _ h => Subtype.ext (pullback.hom_ext h (z.2.trans z'.2.symm)), fun z hz => ?_⟩
  · show (z.1 ≫ _) ≫ c = x
    rw [Category.assoc, pullback.condition, ← Category.assoc, z.2, Category.id_comp]
  · exact ⟨⟨pullback.lift z (𝟙 _) (by simpa using hz), pullback.lift_snd _ _ _⟩, trivial, pullback.lift_fst _ _ _⟩
theorem stalk_zero {Γ : SmallScheme₂} {s : Γ ⟶ X} {P₀ : D Λ X} [P₀.IsGE 0] [P₀.IsLE 0] (φ₀ : DerivedArrowOver s 0 (done Λ Γ) P₀)
    {I : Type} [Fintype I] {C : I → SmallScheme₂} {c : ∀ a, C a ⟶ X} [∀ a, IsFinite (c a)] {r : ∀ a, C a ⟶ Γ}
    (hr : ∀ a, r a ≫ s = c a) {P : I → D Λ X} (φ : ∀ a, DerivedArrowOver (c a) 0 (done Λ (C a)) (P a))
    (τ : ∀ a, DerivedArrowOver (𝟙 X) 0 (done Λ X) (P a)) (ρ : ∀ a, DerivedArrowOver (𝟙 X) 0 (P a) P₀)
    (hρ : ∀ a, (φ a).comp (ρ a) (c a) 0 = (DerivedArrowOver.u (r a)).comp φ₀ (c a) 0 (hr a)) (x : Sp κ ⟶ X)
    (m : ∀ a, (Sp κ ⟶ C a) → Λ) (hm : ∀ a, IsWt (φ a) (τ a) x (m a)) (n : I → Λ)
    (h : ∀ ζ : Sp κ ⟶ Γ, ∑ a, n a * ∑ᶠ z ∈ {z : Sp κ ⟶ C a | z ≫ c a = x ∧ z ≫ r a = ζ}, m a z = 0) :
    (DerivedArrowOver.u x).comp (∑ a, n a • (τ a).comp (ρ a) (𝟙 X) 0) x 0 = 0 := by
  classical
  have hχ := DerivedArrowOver.cart_isCartesianOfDegree x P₀
  have := IsCartesianOfDegree.isGE hχ 0 0 rfl
  have := IsCartesianOfDegree.isLE hχ 0 0 rfl
  have B := fun J => hχ.bij (𝟙 _) x (Category.id_comp x) 0 0 rfl J
  choose φ₁ hb using fun a => exists_isBC (IsPullback.of_hasPullback (c a) x) (φ a) (DerivedArrowOver.u _) (DerivedArrowOver.cartesianArrow x (P a))
    (isCart_unit _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  choose τ₁ hτ using fun a =>
    ((hb a).c₂.bij (𝟙 _) x (Category.id_comp x) 0 0 rfl (done Λ _)).2 ((DerivedArrowOver.u x).comp (τ a) x 0)
  choose ρ₁ hρ₁ using fun a => (B _).2 ((DerivedArrowOver.cartesianArrow x (P a)).comp (ρ a) x 0)
  choose ε hε using fun (ζ : Sp κ ⟶ Γ) (hζ : ζ ≫ s = x) => (B _).2 ((DerivedArrowOver.u ζ).comp φ₀ x 0 hζ)
  dsimp only at hτ hρ₁ hε
  have e1 : (DerivedArrowOver.u x).comp (∑ a, n a • (τ a).comp (ρ a) (𝟙 X) 0) x 0 =
      (∑ a, n a • (τ₁ a).comp (ρ₁ a) (𝟙 _) 0).comp (DerivedArrowOver.cartesianArrow x P₀) x 0 := by
    rw [DerivedArrowOver.comp_sum', DerivedArrowOver.sum_comp']
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [DerivedArrowOver.comp_smul, DerivedArrowOver.smul_comp, Loc.asc (fg := x) (τ₁ a) _ _ (by simp) (by simp) (by simp) (by simp), hρ₁,
      ← Loc.asc (ef := x) (τ₁ a) _ _ (by simp) (by simp) (by simp) (by simp), hτ,
      Loc.asc (fg := 𝟙 X) _ _ _ (by simp) (by simp) (by simp) (by simp)]
  rw [e1, zero_of_act (∑ a, n a • (τ₁ a).comp (ρ₁ a) (𝟙 _) 0) fun w => ?_, DerivedArrowOver.zero_comp]
  let F : (Sp κ ⟶ Γ) → EtaleHypercohomology (done Λ (Sp κ)) 0 := fun ζ => if hζ : ζ ≫ s = x then (ε ζ hζ).act w 0 else 0
  have hS : ∀ a, {z : Sp κ ⟶ C a | z ≫ c a = x}.Finite := fun a => by
    have := (HH_finite_scheme_bijective_points (pullback.snd (c a) x) (done Λ _) 0).1
    rw [← (bij_pts (c a) x).image_eq]
    exact Set.finite_univ.image _
  rw [sum_act, ← sum_fib _ hS (fun a z => z ≫ r a) m n F h]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [← DerivedArrowOver.act_act (a := 0) (b := 0) (d := 0) (ef := 𝟙 _) (τ₁ a) (ρ₁ a) w (by simp) rfl rfl rfl, hm a (φ₁ a) _ (hb a) (τ₁ a) (hτ a), ← finsum_mem_univ]
  refine finsum_mem_eq_of_bijOn _ (bij_pts (c a) x) fun z _ => ?_
  congr 1
  have h1 : (z.1 ≫ pullback.fst (c a) x) ≫ c a = x := (bij_pts (c a) x).mapsTo (Set.mem_univ z)
  have h2 : ((z.1 ≫ pullback.fst (c a) x) ≫ r a) ≫ s = x := by rw [Category.assoc, hr, h1]
  have h3 : pullback.snd (c a) x ≫ x = pullback.fst (c a) x ≫ c a := pullback.condition.symm
  have h4 : z.1 ≫ pullback.fst (c a) x ≫ c a = x := by rw [← Category.assoc, h1]
  simp only [F, dif_pos h2]
  rw [DerivedArrowOver.act_act (a := 0) (b := 0) (d := 0) (ef := 𝟙 _) (DerivedArrowOver.u z.1) (φ₁ a) _ z.2 rfl rfl rfl,
    DerivedArrowOver.act_act (a := 0) (b := 0) (d := 0) (ef := 𝟙 _) _ (ρ₁ a) _ (Category.id_comp _) rfl rfl rfl]
  congr 1
  refine (B _).1 ?_
  dsimp only
  rw [hε, Loc.asc (fg := x) _ (ρ₁ a) _ (by simp) (by simp) (by simp) (by simp), hρ₁,
    ← Loc.asc (ef := x) _ (DerivedArrowOver.cartesianArrow x (P a)) _ (by simp) (by simp) (by simp) (by simp),
    Loc.asc (DerivedArrowOver.u z.1) (φ₁ a) _ z.2 h3 (by simp) h4, (hb a).w,
    ← Loc.asc (ef := z.1 ≫ pullback.fst (c a) x) (DerivedArrowOver.u z.1) _ _ rfl rfl h1 h4, DerivedArrowOver.cst_comp,
    Loc.asc (fg := c a) _ (φ a) _ h1 (by simp) (by simp) h1, hρ,
    ← Loc.asc (ef := (z.1 ≫ pullback.fst (c a) x) ≫ r a) _ (DerivedArrowOver.u (r a)) _ rfl (hr a) h2 h1, DerivedArrowOver.cst_comp]
end ExtensionByZeroVanishing
variable {l k : ℕ} [hΛ : Coef Λ l k] (hl : (l : κ) ≠ 0) {d : ℕ} {f : X ⟶ Sp κ} (hf : Good Λ d f)
include hΛ hl hf
theorem van' {U : SmallScheme₂} (j : U ⟶ X) [IsOpenImmersion j] [IsAffine U] (I : Type) [Fintype I] (C : I → SmallScheme₂)
    (c γ : ∀ a, C a ⟶ X) [∀ a, IsFinite (c a)] (hγ : ∀ a, γ a ≫ f = c a ≫ f) (P : I → D Λ X)
    (φ : ∀ a, DerivedArrowOver (c a) 0 (done Λ (C a)) (P a)) (hφ : ∀ a, (φ a).IsPush) (τ : ∀ a, DerivedArrowOver (𝟙 X) 0 (done Λ X) (P a))
    (m : ∀ a, (Sp κ ⟶ C a) → Λ) (hm : ∀ a (x : Sp κ ⟶ X), x ≫ f = 𝟙 _ → IsWt (φ a) (τ a) x (m a)) (n : I → Λ)
    (h : ∀ x x' : Sp κ ⟶ X, x ≫ f = 𝟙 _ → x (IsLocalRing.closedPoint κ) ∉ Set.range j →
      ∑ a, n a * ∑ᶠ z ∈ {z : Sp κ ⟶ C a | z ≫ c a = x ∧ z ≫ γ a = x'}, m a z = 0)
    (i : ℤ) (hi : i < d) (y : EtaleHypercohomology (done Λ X) i) : ∑ a, n a • trL (hφ a) (τ a) i (puL Λ (γ a) i y) = 0 := by
  have := hf.pr
  have : ∀ a, IsFinite (pullback.lift (γ a) (c a) (hγ a) ≫ pullback.snd f f) := fun a => by
    rw [pullback.lift_snd]; infer_instance
  obtain ⟨Γ, ι, r, _, _, hr⟩ := ExtensionByZeroVanishing.exists_supp (pullback.snd f f) I C fun a => pullback.lift (γ a) (c a) (hγ a)
  have h1 : ∀ a, r a ≫ ι ≫ pullback.snd f f = c a := fun a => by rw [← Category.assoc, hr, pullback.lift_snd]
  have h2 : ∀ a, r a ≫ ι ≫ pullback.fst f f = γ a := fun a => by rw [← Category.assoc, hr, pullback.lift_fst]
  obtain ⟨P₀, φ₀, hφ₀, g1, g2⟩ := exists_push_integral (ι ≫ pullback.snd f f) (done Λ Γ)
  have := g1 0 inferInstance
  have := g2 0 inferInstance
  choose ρ hρ using fun a => (hφ a 0 0 rfl P₀).2 ((DerivedArrowOver.u (r a)).comp φ₀ (c a) 0 (h1 a))
  dsimp only at hρ
  obtain ⟨w, hw⟩ := (hφ₀.acyc i i (zero_add i)).2 (puL Λ (ι ≫ pullback.fst f f) i y)
  dsimp only at hw
  rw [← ExtensionByZeroVanishing.act_zero_of_closed hl hf j (∑ a, n a • (τ a).comp (ρ a) (𝟙 X) 0) (fun x hx hj =>
    ExtensionByZeroVanishing.stalk_zero φ₀ h1 φ τ ρ hρ x m (fun a => hm a x hx) n fun ζ => ?_) i hi w, ExtensionByZeroVanishing.sum_act]
  · refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [← DerivedArrowOver.act_act (a := i) (b := i) (d := 0) (ef := 𝟙 X) (τ a) (ρ a) w (by simp) (zero_add i) (zero_add i) rfl, ← trL_act_of_isPush (hφ a),
      DerivedArrowOver.act_act (a := i) (b := i) (d := 0) (ef := c a) (φ a) (ρ a) w (by simp) (zero_add i) (zero_add i) rfl, hρ,
      ← DerivedArrowOver.act_act (a := i) (b := i) (d := 0) (DerivedArrowOver.u (r a)) φ₀ w (h1 a) (zero_add i) (zero_add i) rfl, hw, ← h2 a, puL_comp']
    rfl
  · by_cases hζ : ζ ≫ ι ≫ pullback.snd f f = x
    · rw [← h x (ζ ≫ ι ≫ pullback.fst f f) hx hj]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      refine finsum_mem_congr (Set.ext fun z => and_congr_right fun hz => ⟨?_, fun e => ?_⟩) fun _ _ => rfl
      · rintro rfl
        rw [Category.assoc, h2]
      · rw [← cancel_mono ι]
        apply pullback.hom_ext
        · simp only [Category.assoc, h2, e]
        · simp only [Category.assoc, h1, hz, hζ]
    · refine Finset.sum_eq_zero fun a _ => ?_
      have : {z : Sp κ ⟶ C a | z ≫ c a = x ∧ z ≫ r a = ζ} = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro z ⟨hz, rfl⟩
        exact hζ (by rw [Category.assoc, h1, hz])
      rw [this, finsum_mem_empty, mul_zero]
end EtaleCohomologyTheory
end
end
section
namespace EtaleCohomologyTheory
alias lefschetz_trace_field := lefschetz_alternating_trace_field
alias van := van'
alias sp_gen := isPush_u_genericFibre
alias sp_sp := acycMap_specialFibre
alias wt_lift := wt_lift'
end EtaleCohomologyTheory
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace EtaleCohomologyTheory
namespace Frob
theorem stalk_mem {X Y : SmallScheme₂} (f : X ⟶ Y) (x : X) {a : Y.presheaf.stalk (f x)}
    (ha : a ∈ IsLocalRing.maximalIdeal _) : (f.stalkMap x).hom a ∈ IsLocalRing.maximalIdeal _ :=
  map_nonunit _ a ha
theorem contr_of {C X : SmallScheme₂} (c₁ c₂ : C ⟶ X) (G : X ⟶ X) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (e N : ℕ)
    (hN : ∀ z : C, IsLocalRing.maximalIdeal (C.presheaf.stalk z) ^ N ≤
      (IsLocalRing.maximalIdeal (X.presheaf.stalk (c₂ z))).map (c₂.stalkMap z).hom) (he : N < p ^ e) (z : C) :
    Contr (c₁ ≫ absoluteFrobenius p hX e ≫ G) c₂ z := by
  have h1 : (IsLocalRing.maximalIdeal _).map ((c₁ ≫ absoluteFrobenius p hX e ≫ G).stalkMap z).hom ≤
      IsLocalRing.maximalIdeal (C.presheaf.stalk z) ^ (p ^ e) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp]
    have h2 := stalk_mem G (absoluteFrobenius p hX e (c₁ z)) ha
    have h3 := aFr_stalk p hX e (c₁ z) (Ideal.mem_map_of_mem _ h2)
    have h4 := Ideal.mem_map_of_mem (c₁.stalkMap z).hom h3
    rw [Ideal.map_pow] at h4
    have h5 : (IsLocalRing.maximalIdeal _).map (c₁.stalkMap z).hom ≤ IsLocalRing.maximalIdeal (C.presheaf.stalk z) :=
      Ideal.map_le_iff_le_comap.2 fun b hb => Ideal.mem_comap.2 (stalk_mem c₁ z hb)
    exact Ideal.pow_right_mono h5 _ h4
  refine h1.trans ((Ideal.pow_le_pow_right (Nat.succ_le_of_lt he)).trans ?_)
  rw [pow_succ']
  exact Ideal.mul_mono_right (hN z)
theorem finsum_fib {Y Z W M : Type} [AddCommMonoid M] {s : Set Y} (hs : s.Finite) (π : Y → W) {ρ : Z → W}
    (hρ : Function.Injective ρ) (h : ∀ y ∈ s, ∃ z, π y = ρ z) (m : Y → M) :
    ∑ᶠ y ∈ s, m y = ∑ᶠ z, ∑ᶠ y ∈ {y | y ∈ s ∧ π y = ρ z}, m y := by
  classical
  have hI : (ρ ⁻¹' (π '' s)).Finite := (hs.image π).preimage hρ.injOn
  have e : s = ⋃ z ∈ ρ ⁻¹' (π '' s), {y | y ∈ s ∧ π y = ρ z} := by
    ext y
    simp only [Set.mem_iUnion]
    refine ⟨fun hy => ?_, fun ⟨_, _, hy⟩ => hy.1⟩
    obtain ⟨z, hz⟩ := h y hy
    exact ⟨z, ⟨y, hy, hz⟩, hy, hz⟩
  conv_lhs => rw [e]
  rw [finsum_mem_biUnion _ hI fun z _ => hs.subset fun y hy => hy.1]
  · refine finsum_congr fun z => ?_
    by_cases hz : z ∈ ρ ⁻¹' (π '' s)
    · rw [finsum_eq_if, if_pos hz]
    · have : {y | y ∈ s ∧ π y = ρ z} = ∅ := Set.eq_empty_of_forall_notMem fun y hy => hz ⟨y, hy.1, hy.2⟩
      rw [finsum_eq_if, if_neg hz, this, finsum_mem_empty]
  · intro z _ z' _ hne
    exact Set.disjoint_left.2 fun y hy hy' => hne (hρ (hy.2.symm.trans hy'.2))
variable {Λ : Type} [CommRing Λ]
theorem Perfect.inj {X : SmallScheme₂} {e : ℤ} {t : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ} (ht : Perfect t) (r : EtaleHypercohomology (done Λ X) 0)
    (h : ∀ x : EtaleHypercohomology (done Λ X) e, t (r.comp x (𝟙 X) e) = 0) : r = 0 := by
  refine (ht (done Λ X) 0 0 e 0 (zero_add e)).1 ?_
  ext x
  change t (r.act x e) = t ((0 : EtaleHypercohomology (done Λ X) 0).act x e)
  rw [DerivedArrowOver.act_id_map _ _ (zero_add e), DerivedArrowOver.act_id_map _ _ (zero_add e), h, DerivedArrowOver.zero_comp, map_zero]
def spI {Xs Xg XO : SmallScheme₂} {gη : Xg ⟶ XO} {gs : Xs ⟶ XO} (bη : ∀ i, Function.Bijective (puL Λ gη i))
    (bs : ∀ i, Function.Bijective (puL Λ gs i)) (i : ℤ) : EtaleHypercohomology (done Λ Xg) i ≃ₗ[Λ] EtaleHypercohomology (done Λ Xs) i :=
  (LinearEquiv.ofBijective _ (bη i)).symm.trans (LinearEquiv.ofBijective _ (bs i))
section
variable {Xs Xg XO : SmallScheme₂} {gη : Xg ⟶ XO} {gs : Xs ⟶ XO} (bη : ∀ i, Function.Bijective (puL Λ gη i))
    (bs : ∀ i, Function.Bijective (puL Λ gs i))
theorem spI_puL_generic_eq_puL_special (i : ℤ) (y : EtaleHypercohomology (done Λ XO) i) : spI bη bs i (puL Λ gη i y) = puL Λ gs i y :=
  congrArg (puL Λ gs i) ((LinearEquiv.ofBijective _ (bη i)).symm_apply_apply y)
theorem spI_mul {i j m : ℤ} (h : i + j = m) (x : EtaleHypercohomology (done Λ Xg) i) (y : EtaleHypercohomology (done Λ Xg) j) :
    spI bη bs m (x.comp y (𝟙 Xg) m) = (spI bη bs i x).comp (spI bη bs j y) (𝟙 Xs) m := by
  obtain ⟨x, rfl⟩ := (bη i).2 x
  obtain ⟨y, rfl⟩ := (bη j).2 y
  rw [← puL_mul gη h, spI_puL_generic_eq_puL_special, spI_puL_generic_eq_puL_special, spI_puL_generic_eq_puL_special, puL_mul gs h]
include bη bs in
theorem lefschetz_trace_of_dual_families {κ : Type} [Field κ] [IsAlgClosed κ] {l k : ℕ} [Coef Λ l k] (hl : (l : κ) ≠ 0) {d : ℕ}
    {f : Xs ⟶ Sp κ} (hf : Good Λ d f) {t : EtaleHypercohomology (done Λ Xg) (2 * d) →ₗ[Λ] Λ} (ht : Perfect t) {C : SmallScheme₂} {c : C ⟶ Xs}
    [IsFinite c] {γ : C ⟶ Xs} (hγ : γ ≫ f = c ≫ f) {P : D Λ Xs} {φ : DerivedArrowOver c 0 (done Λ C) P} (hφ : φ.IsPush)
    (τ : DerivedArrowOver (𝟙 Xs) 0 (done Λ Xs) P) (m : (Sp κ ⟶ C) → Λ) (hm : ∀ x : Sp κ ⟶ Xs, x ≫ f = 𝟙 _ → IsWt φ τ x m)
    (hc : ∀ z, Contr γ c z) (A : ∀ i : ℤ, EtaleHypercohomology (done Λ Xg) i → EtaleHypercohomology (done Λ Xg) i)
    (hA : ∀ i y, ∃ y', A i (puL Λ gη i y) = puL Λ gη i y' ∧ trL hφ τ i (puL Λ γ i (puL Λ gs i y)) = puL Λ gs i y')
    (ι : ℕ → Type) [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (a : ∀ i : ℕ, ι i → EtaleHypercohomology (done Λ Xg) i)
    (b : ∀ i : ℕ, ι i → EtaleHypercohomology (done Λ Xg) (2 * d - i)) (s : Λ)
    (gen : ∀ i ≤ 2 * d, ∀ x : EtaleHypercohomology (done Λ Xg) i, s • x ∈ Submodule.span Λ (Set.range (a i)))
    (dual : ∀ i ≤ 2 * d, ∀ j j', t ((b i j).comp (a i j') (𝟙 Xg) _) = if j = j' then s else 0) :
    s ^ (4 * d + 4) * ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * ∑ j, t ((b i j).comp (A i (a i j)) (𝟙 Xg) _) =
      s ^ (4 * d + 4) * (s * ∑ᶠ z ∈ {z : Sp κ ⟶ C | z ≫ c ≫ f = 𝟙 _ ∧ z ≫ γ = z ≫ c}, m z) := by
  let t' : EtaleHypercohomology (done Λ Xs) (2 * d) →ₗ[Λ] Λ := t ∘ₗ (spI bη bs (2 * d)).symm.toLinearMap
  have ht' : ∀ {i j : ℤ} (h : i + j = 2 * d) (x : EtaleHypercohomology (done Λ Xg) i) (y : EtaleHypercohomology (done Λ Xg) j),
      t' ((spI bη bs i x).comp (spI bη bs j y) (𝟙 Xs) (2 * d)) = t (x.comp y (𝟙 Xg) (2 * d)) := by
    intro i j h x y
    rw [← spI_mul bη bs h]
    exact congrArg t ((spI bη bs (2 * d)).symm_apply_apply _)
  have hp : Perfect t' := by
    refine perfect_of_inj hl hf rfl t' fun r hr => ?_
    obtain ⟨r, rfl⟩ := (spI bη bs 0).surjective r
    rw [Perfect.inj ht r fun x => (ht' (zero_add _) r x).symm.trans (hr _), map_zero]
  have hA' : ∀ i x, trL hφ τ i (puL Λ γ i (spI bη bs i x)) = spI bη bs i (A i x) := by
    intro i x
    obtain ⟨y, rfl⟩ := (bη i).2 x
    obtain ⟨y', h1, h2⟩ := hA i y
    rw [h1, spI_puL_generic_eq_puL_special, spI_puL_generic_eq_puL_special, h2]
  have := lefschetz_trace_field hl hf hp hγ hφ τ m hm (fun z _ _ => hc _) ι (fun i j => spI bη bs i (a i j))
    (fun i j => spI bη bs _ (b i j)) s ?_ ?_
  · rw [← this]
    congr 1
    refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [hA', ht' (by omega)]
  · intro i hi x
    obtain ⟨x, rfl⟩ := (spI bη bs i).surjective x
    have h := Submodule.mem_map_of_mem (f := (spI bη bs i).toLinearMap) (gen i hi x)
    rw [Submodule.map_span, ← Set.range_comp, map_smul] at h
    exact h
  · intro i hi j j'
    rw [ht' (by omega), dual i hi]
end
end Frob
end EtaleCohomologyTheory
end
end
