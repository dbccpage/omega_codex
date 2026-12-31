import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupCoprod
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupLocal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProper
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.Saturation
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransform
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupSubscheme
import Gln.AlgebraicGeometry.Resolution.Coordinates.SmoothRegular
import Gln.AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import Gln.AlgebraicGeometry.Resolution.ForMathlib.ClopenSubscheme
import Gln.AlgebraicGeometry.Resolution.ForMathlib.Coproduct
import Gln.AlgebraicGeometry.Resolution.ForMathlib.ReducedImage
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Resolution.ExtractBlowup
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace Hironaka

namespace ChartSetup

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]

variable (S : ChartSetup k Y pY)

theorem isNoetherian_level (i : ℕ) (hi : i ≤ S.len) :
    AlgebraicGeometry.IsNoetherian (S.level i) := by
  have hring : IsNoetherianRing ↥(CommRingCat.of k) := by
    show IsNoetherianRing k
    infer_instance
  have hspec : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) :=
    AlgebraicGeometry.isNoetherian_Spec.mpr hring
  have hamb : AlgebraicGeometry.IsNoetherian S.ambient :=
    isNoetherian_of_locallyOfFiniteType S.ambientStruct
  have h0 : AlgebraicGeometry.IsNoetherian (S.ambientSeq.obj 0) :=
    isNoetherian_of_iso S.ambientSeq.isoZero.symm
  revert hi
  induction i with
  | zero =>
    intro _
    exact h0
  | succ n ih =>
    intro hi
    have hn : AlgebraicGeometry.IsNoetherian (S.ambientSeq.obj n) :=
      ih (Nat.le_of_succ_le hi)
    exact isNoetherian_of_isBlowup (S.ambientSeq.isBlowup_blowupMap n hi)

theorem aliveι_def (j : ℕ) :
    S.resolutionDef21 j = (S.resolutionDef11 j).subschemeι := rfl

private theorem noetherianSpace_of_isClosedImmersion
    {Z X : Scheme.{u}} (f : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥X) :
    TopologicalSpace.NoetherianSpace ↥Z := by
  have := h
  have hcl := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding f
  exact hcl.toIsEmbedding.toIsInducing.noetherianSpace

theorem noetherianSpace_aliveScheme (j : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.level j)) :
    TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 j) :=
  noetherianSpace_of_isClosedImmersion (S.resolutionDef11 j).subschemeι h

theorem quasiCompact_strictTransformMorphism_alive (i : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.level (i + 1))) :
    AlgebraicGeometry.QuasiCompact
      (strictTransformMorphism (S.blowdown i) (S.ambientCenter i) (S.resolutionDef11 i)) := by
  have := h
  exact quasiCompact_strictTransformMorphism_of_noetherianSpace _ _ _

def frozenOpen (i : ℕ) (h : IsOpen (S.frozenLocus i)) : (S.resolutionDef17 i).Opens :=
  ⟨S.frozenLocus i, h⟩

theorem frozenOpen_coe (i : ℕ) (h : IsOpen (S.frozenLocus i)) :
    ((S.frozenOpen i h : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)) =
      S.frozenLocus i := rfl

theorem disjoint_frozenOpen_frozenCompl (i : ℕ) (h : IsOpen (S.frozenLocus i))
    (_hn : TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 i)) :
    Disjoint ((S.frozenOpen i h : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i))
      ((S.frozenCompl i : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 : x ∈ S.frozenLocus i := hx
  have h2 : x ∈ closure (S.frozenLocus i) := subset_closure h1
  exact hx' h2

theorem union_frozenOpen_frozenCompl (i : ℕ) (h : IsOpen (S.frozenLocus i))
    (hn : TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 i)) :
    ((S.frozenOpen i h : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)) ∪
        ((S.frozenCompl i : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)) = Set.univ := by
  have := hn
  rw [S.frozenOpen_coe i h, S.frozenCompl_coe i, S.frozenClosed_coe i]
  exact Set.union_compl_self _

theorem isCompl_frozenOpen_frozenCompl (i : ℕ) (h : IsOpen (S.frozenLocus i))
    (hn : TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 i)) :
    IsCompl (S.frozenOpen i h) (S.frozenCompl i) := by
  have hd := S.disjoint_frozenOpen_frozenCompl i h hn
  have hu := S.union_frozenOpen_frozenCompl i h hn
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot,
      ← Set.disjoint_iff_inter_eq_empty]
    exact hd
  · rw [codisjoint_iff]
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top]
    exact hu

theorem coe_frozenCompl (i : ℕ) :
    ((S.frozenCompl i : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)) =
      ((S.frozenClosed i : TopologicalSpace.Closeds ↥(S.resolutionDef17 i)) :
        Set ↥(S.resolutionDef17 i))ᶜ := rfl

theorem isClosed_frozenCompl (i : ℕ)
    (hn : TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 i))
    (h : IsOpen (S.frozenLocus i)) :
    IsClosed ((S.frozenCompl i : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)) := by
  have := hn
  have hc : ((S.frozenCompl i : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i))
      = (S.frozenLocus i)ᶜ := by
    rw [S.coe_frozenCompl i, S.frozenClosed_coe i]
  rw [hc]
  exact isClosed_compl_iff.mpr h

theorem image_frozenLocus_subset_support (i : ℕ) :
    ⇑(S.resolutionDef21 i).base '' (S.frozenLocus i) ⊆
      ((S.ambientCenter i).support : Set ↥(S.level i)) := by
  rintro x ⟨y, hy, rfl⟩
  rw [S.frozenLocus_eq i, Set.mem_sUnion] at hy
  obtain ⟨C, hC, hyC⟩ := hy
  exact ((S.mem_frozenComponents i C).mp hC).2 ⟨y, hyC, rfl⟩

theorem resolution_lemma65 (i : ℕ)
    (hn : TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 i))
    (h : IsOpen (S.frozenLocus i)) :
    ((S.resolutionDef9 i).support : Set ↥(S.resolutionDef17 i)) ⊆
      ((S.frozenCompl i : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)) := by
  have := hn
  have hco : ((S.frozenCompl i : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)) =
      (S.frozenLocus i)ᶜ := by
    rw [S.frozenCompl_coe i, S.frozenClosed_coe i]
  have hoe := (S.frozenCompl i).ι.isOpenEmbedding
  have hnU := hoe.toIsEmbedding.toIsInducing.noetherianSpace
  have hnW := noetherianSpace_of_isClosedImmersion
    ((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).subschemeι hnU
  have hqc : AlgebraicGeometry.QuasiCompact
      (((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).subschemeι ≫
        (S.frozenCompl i).ι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hr : Set.range ⇑(S.frozenCompl i).ι.base =
      ((S.frozenCompl i : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)) :=
    (S.frozenCompl i).range_ι
  rw [S.aliveCenter_eq i, Scheme.Hom.support_ker, hco]
  refine closure_minimal ?_ h.isClosed_compl
  rintro y ⟨z, rfl⟩
  rw [← hco, ← hr]
  exact ⟨_, rfl⟩

theorem isReduced_aliveScheme [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j))
    (i : ℕ) (hi : i ≤ S.len) :
    AlgebraicGeometry.IsReduced (S.resolutionDef17 i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have hq : AlgebraicGeometry.QuasiCompact S.emb := inferInstance
    have hq2 : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.ambientSeq.isoZero.inv) :=
      inferInstance
    exact isReduced_subscheme_ker (S.emb ≫ S.ambientSeq.isoZero.inv)
  | succ n ih =>
    intro hi
    have hred : AlgebraicGeometry.IsReduced (S.resolutionDef11 n).subscheme :=
      ih (Nat.le_of_succ_le hi)
    have hno : AlgebraicGeometry.IsNoetherian (S.level (n + 1)) := hN (n + 1) hi
    have hqc : AlgebraicGeometry.QuasiCompact
        (strictTransformMorphism (S.blowdown n) (S.ambientCenter n) (S.resolutionDef11 n)) :=
      Hironaka.quasiCompact_strictTransformMorphism
        (S.blowdown n) (S.ambientCenter n) (S.resolutionDef11 n)
    exact isReduced_subscheme_strictTransform (S.blowdown n) (S.ambientCenter n)
      (S.resolutionDef11 n) (S.ambientSeq.isBlowup_blowupMap n hi)

private theorem range_coprod_inl_eq_preimage {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' V := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base z) = a.base z := by
      have h := congrArg (fun f : A ⟶ X => f.base z) (coprod.inl_desc a b)
      exact h
    rw [Set.mem_preimage, h1]
    exact ha z
  · intro z hz
    by_contra hzn
    have hz2 : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [range_coprod_inr_eq_compl]
      exact hzn
    obtain ⟨y, rfl⟩ := hz2
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      exact h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj hz (hb y)

private theorem range_coprod_inr_eq_preimage {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' W := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      exact h
    rw [Set.mem_preimage, h1]
    exact hb y
  · intro z hz
    rw [range_coprod_inr_eq_compl]
    intro hzl
    obtain ⟨x, rfl⟩ := hzl
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base x) = a.base x := by
      have h := congrArg (fun f : A ⟶ X => f.base x) (coprod.inl_desc a b)
      exact h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj (ha x) hz

private theorem exists_iso_subscheme_of_eq_vanishingIdeal {X : Scheme.{u}}
    [AlgebraicGeometry.IsReduced X] (C : X.Opens)
    (hC : IsClosed ((C : Set ↥X))) (J : X.IdealSheafData)
    (hJ : J = Scheme.IdealSheafData.vanishingIdeal
      (⟨(C : Set ↥X), hC⟩ : TopologicalSpace.Closeds ↥X)) :
    ∃ e : J.subscheme ≅ C.toScheme, e.hom ≫ C.ι = J.subschemeι := by
  subst hJ
  exact exists_iso_subscheme_vanishingIdeal_of_isClosed C hC

private theorem isBlowup_lift_of_comp_eq {X X₁ S₀ : Scheme.{u}} (j : S₀ ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [Mono j]
    [AlgebraicGeometry.IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (hπ : IsBlowup π Z) (D : X.IdealSheafData) (hD : Scheme.Hom.ker j = D)
    (q : (strictTransform π Z D).subscheme ⟶ S₀)
    (hq : q ≫ j = (strictTransform π Z D).subschemeι ≫ π) :
    IsBlowup q (Z.comap j) := by
  subst hD
  have h2 := strictTransformLift_comp j π Z
  have h3 : q = strictTransformLift j π Z := by
    rw [← cancel_mono j, hq, h2]
  rw [h3]
  exact isBlowup_strictTransformLift j π Z hπ

private theorem isBlowup_coprod_desc_of_split {A A' F : Scheme.{u}} (g : A' ⟶ A) (j : F ⟶ A)
    (I : A.IdealSheafData) (V W : A.Opens)
    (hdisj : Disjoint ((V : Set ↥A)) ((W : Set ↥A)))
    (hcov : (V : Set ↥A) ∪ (W : Set ↥A) = Set.univ)
    (hgV : ∀ x : ↥A', g.base x ∈ (V : Set ↥A))
    (hjW : ∀ y : ↥F, j.base y ∈ (W : Set ↥A))
    (e : F ≅ W.toScheme) (he : e.hom ≫ W.ι = j)
    (hIW : I.comap W.ι = ⊤)
    (gV : A' ⟶ V.toScheme) (hgv : gV ≫ V.ι = g)
    (hblow : IsBlowup gV (I.comap V.ι)) :
    IsBlowup (coprod.desc g j) I := by
  have hrl : Set.range ⇑(coprod.inl : A' ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ V).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact range_coprod_inl_eq_preimage g j _ _ hdisj hgV hjW
  have hrr : Set.range ⇑(coprod.inr : F ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ W).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact range_coprod_inr_eq_preimage g j _ _ hdisj hgV hjW
  obtain ⟨δ, hδ⟩ : ∃ δ : A' ≅ (coprod.desc g j ⁻¹ᵁ V).toScheme,
      δ.hom ≫ (coprod.desc g j ⁻¹ᵁ V).ι = (coprod.inl : A' ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ hrl, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : F ≅ (coprod.desc g j ⁻¹ᵁ W).toScheme,
      ε.hom ≫ (coprod.desc g j ⁻¹ᵁ W).ι = (coprod.inr : F ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ hrr, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrr⟩
  have key1 : δ.hom ≫ (coprod.desc g j ∣_ V) = gV := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hδ,
      coprod.inl_desc, hgv]
  have key2 : ε.hom ≫ (coprod.desc g j ∣_ W) = e.hom := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hε,
      coprod.inr_desc, he]
  have hV : IsBlowup (coprod.desc g j ∣_ V) (I.comap V.ι) := by
    have hb := hblow.comp_iso δ.symm
    rw [← key1, Iso.symm_hom, Iso.inv_hom_id_assoc] at hb
    exact hb
  have hisoW : IsIso (coprod.desc g j ∣_ W) := by
    have hw : (coprod.desc g j ∣_ W) = ε.inv ≫ e.hom := by
      rw [← key2, Iso.inv_hom_id_assoc]
    rw [hw]
    infer_instance
  have hW : IsBlowup (coprod.desc g j ∣_ W) (I.comap W.ι) := by
    rw [hIW]
    exact IsBlowup.of_isIso _
  have hoi : ∀ b : Bool,
      IsOpenImmersion (Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) := by
    intro b
    cases b
    · exact (inferInstance : IsOpenImmersion V.ι)
    · exact (inferInstance : IsOpenImmersion W.ι)
  refine IsBlowup.of_isOpenImmersion_family (coprod.desc g j) I
      (fun b : Bool => Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b)
      (fun b : Bool => Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) ?_ ?_
  · intro x
    by_cases hx : x ∈ (V : Set ↥A)
    · refine ⟨false, ?_⟩
      show x ∈ Set.range ⇑V.ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    · refine ⟨true, ?_⟩
      show x ∈ Set.range ⇑W.ι.base
      rw [Scheme.Opens.range_ι]
      have hxu : x ∈ (V : Set ↥A) ∪ (W : Set ↥A) := by rw [hcov]; trivial
      exact hxu.resolve_left hx
  · intro b
    cases b
    · show IsBlowup (pullback.snd (coprod.desc g j) V.ι) (I.comap V.ι)
      have hb := hV.comp_iso (pullbackRestrictIsoRestrict (coprod.desc g j) V)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb
    · show IsBlowup (pullback.snd (coprod.desc g j) W.ι) (I.comap W.ι)
      have hb := hW.comp_iso (pullbackRestrictIsoRestrict (coprod.desc g j) W)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb

theorem resolution_lemma40 [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.QuasiCompact pY] (i : ℕ) (hi : i < S.len)
    (h : IsOpen (S.frozenLocus i))
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j)) :
    IsBlowup (coprod.desc (S.resolutionDef14 i) (S.frozenι i)) (S.resolutionDef9 i) := by
  have hn0 : AlgebraicGeometry.IsNoetherian (S.level i) := hN i hi.le
  have hn1 : AlgebraicGeometry.IsNoetherian (S.level (i + 1)) := hN (i + 1) hi
  have hns0 : TopologicalSpace.NoetherianSpace ↥(S.level i) := inferInstance
  have hns1 : TopologicalSpace.NoetherianSpace ↥(S.level (i + 1)) := inferInstance
  have hnsA : TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 i) :=
    S.noetherianSpace_aliveScheme i hns0
  have hnsA1 : TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 (i + 1)) :=
    S.noetherianSpace_aliveScheme (i + 1) hns1
  have hred : AlgebraicGeometry.IsReduced (S.resolutionDef17 i) :=
    S.isReduced_aliveScheme hN i hi.le
  have hqcst : AlgebraicGeometry.QuasiCompact
      (strictTransformMorphism (S.blowdown i) (S.ambientCenter i) (S.resolutionDef11 i)) :=
    S.quasiCompact_strictTransformMorphism_alive i hns1
  have hUc : IsClosed ((S.frozenOpen i h : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)) := by
    rw [S.frozenOpen_coe i h]
    exact S.isClosed_frozenLocus i
  have hFI : S.frozenIdeal i
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨((S.frozenOpen i h : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)), hUc⟩ :
            TopologicalSpace.Closeds ↥(S.resolutionDef17 i)) := by
    rw [S.frozenIdeal_eq i]
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    show ((S.frozenClosed i : TopologicalSpace.Closeds ↥(S.resolutionDef17 i)) :
        Set ↥(S.resolutionDef17 i)) =
      ((S.frozenOpen i h : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i))
    rw [S.frozenClosed_coe i, S.frozenOpen_coe i h]
  obtain ⟨e, he⟩ := exists_iso_subscheme_of_eq_vanishingIdeal (S.frozenOpen i h) hUc
    (S.frozenIdeal i) hFI
  have hblowA : IsBlowup (S.resolutionDef14 i) (S.ambientCenterTrace i) := by
    have hln : AlgebraicGeometry.IsLocallyNoetherian (S.level (i + 1)) := inferInstance
    have hmono : Mono (S.resolutionDef21 i) := inferInstance
    exact isBlowup_lift_of_comp_eq (S.resolutionDef21 i) (S.blowdown i) (S.ambientCenter i)
      (S.ambientSeq.isBlowup_blowupMap i hi) (S.resolutionDef11 i) (by simp) (S.resolutionDef14 i)
      (S.aliveMap_comp i)
  have hAV : ∀ x : ↥(S.resolutionDef17 (i + 1)),
      (S.resolutionDef14 i).base x ∈
        ((S.frozenCompl i : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)) := by
    have hVcl : IsClosed ((S.frozenCompl i : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)) :=
      S.isClosed_frozenCompl i hnsA h
    have himV : IsClosed (⇑(S.resolutionDef21 i).base ''
        ((S.frozenCompl i : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i))) :=
      (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.resolutionDef21 i)).isClosedMap _ hVcl
    have hsub : (((S.resolutionDef11 i).support : Set ↥(S.level i)) \
          ((S.ambientCenter i).support : Set ↥(S.level i)))
        ⊆ ⇑(S.resolutionDef21 i).base ''
            ((S.frozenCompl i : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)) := by
      rintro y ⟨hy, hy2⟩
      rw [← Scheme.IdealSheafData.range_subschemeι] at hy
      obtain ⟨z, rfl⟩ := hy
      refine ⟨z, ?_, rfl⟩
      by_contra hz
      refine absurd (S.image_frozenLocus_subset_support i ⟨z, ?_, rfl⟩) hy2
      have hz' : z ∈ ((S.frozenClosed i : TopologicalSpace.Closeds ↥(S.resolutionDef17 i)) :
          Set ↥(S.resolutionDef17 i)) := by
        by_contra hz2
        exact hz (by rw [S.frozenCompl_coe i]; exact hz2)
      rw [S.frozenClosed_coe i] at hz'
      exact hz'
    intro x
    have h1 : (S.resolutionDef21 (i + 1)).base x ∈
        ((S.resolutionDef11 (i + 1)).support : Set ↥(S.level (i + 1))) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨x, rfl⟩
    rw [S.aliveIdeal_succ i,
      support_strictTransform (S.blowdown i) (S.ambientCenter i) (S.resolutionDef11 i)] at h1
    have h2 : closure (⇑(S.blowdown i).base ⁻¹'
          (((S.resolutionDef11 i).support : Set ↥(S.level i)) \
            ((S.ambientCenter i).support : Set ↥(S.level i))))
        ⊆ ⇑(S.blowdown i).base ⁻¹' (⇑(S.resolutionDef21 i).base ''
            ((S.frozenCompl i : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i))) :=
      closure_minimal (Set.preimage_mono hsub)
        (himV.preimage (S.blowdown i).base.hom.continuous)
    obtain ⟨v, hv, hveq⟩ := h2 h1
    have h3 : (S.resolutionDef21 i).base ((S.resolutionDef14 i).base x)
        = (S.blowdown i).base ((S.resolutionDef21 (i + 1)).base x) := by
      have hc := congrArg (fun f : S.resolutionDef17 (i + 1) ⟶ S.level i => f.base x)
        (S.aliveMap_comp i)
      simpa using hc
    have h4 : (S.resolutionDef21 i).base v = (S.resolutionDef21 i).base ((S.resolutionDef14 i).base x) := by
      rw [h3, hveq]
    have h5 := (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.resolutionDef21 i)).injective h4
    rw [← h5]
    exact hv
  have hζr : Set.range ⇑(𝟙 (S.resolutionDef17 (i + 1))).base
      = Set.range ⇑(S.resolutionDef14 i ⁻¹ᵁ (S.frozenCompl i)).ι.base := by
    rw [Scheme.Opens.range_ι]
    have hA : Set.range ⇑(𝟙 (S.resolutionDef17 (i + 1))).base = Set.univ := by simp
    rw [hA]
    symm
    rw [Set.eq_univ_iff_forall]
    intro z
    exact hAV z
  obtain ⟨ζ, hζ⟩ : ∃ ζ : S.resolutionDef17 (i + 1) ≅ (S.resolutionDef14 i ⁻¹ᵁ (S.frozenCompl i)).toScheme,
      ζ.hom ≫ (S.resolutionDef14 i ⁻¹ᵁ (S.frozenCompl i)).ι = 𝟙 (S.resolutionDef17 (i + 1)) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ hζr, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hζr⟩
  have hgv : (ζ.hom ≫ (S.resolutionDef14 i ∣_ (S.frozenCompl i))) ≫ (S.frozenCompl i).ι
      = S.resolutionDef14 i := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hζ, Category.id_comp]
  have hnU : TopologicalSpace.NoetherianSpace ↥((S.frozenCompl i).toScheme) :=
    ((S.frozenCompl i).ι.isOpenEmbedding).toIsEmbedding.toIsInducing.noetherianSpace
  have hnW : TopologicalSpace.NoetherianSpace
      ↥(((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).subscheme) :=
    noetherianSpace_of_isClosedImmersion
      ((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).subschemeι hnU
  have hq1 : AlgebraicGeometry.QuasiCompact
      (((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).subschemeι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hq2 : AlgebraicGeometry.QuasiCompact
      ((((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).subschemeι) ≫
        (S.frozenCompl i).ι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hWeq : (S.resolutionDef9 i).comap (S.frozenCompl i).ι
      = (S.ambientCenterTrace i).comap (S.frozenCompl i).ι := by
    rw [S.aliveCenter_eq i]
    exact comap_ker_subschemeι_comp _ _
  have hblowV : IsBlowup (ζ.hom ≫ (S.resolutionDef14 i ∣_ (S.frozenCompl i)))
      ((S.resolutionDef9 i).comap (S.frozenCompl i).ι) := by
    rw [hWeq]
    exact (hblowA.restrict (S.frozenCompl i)).comp_iso ζ
  have hIW : (S.resolutionDef9 i).comap (S.frozenOpen i h).ι = ⊤ := by
    refine comap_eq_top_of_notMem_support _ _ ?_
    intro x hx
    have h1 : (S.frozenOpen i h).ι.base x ∈
        ((S.frozenCompl i : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)) :=
      S.resolution_lemma65 i hnsA h hx
    have h2 : (S.frozenOpen i h).ι.base x ∈
        ((S.frozenOpen i h : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)) := by
      rw [← Scheme.Opens.range_ι]
      exact ⟨x, rfl⟩
    exact Set.disjoint_left.mp (S.disjoint_frozenOpen_frozenCompl i h hnsA) h2 h1
  refine isBlowup_coprod_desc_of_split (S.resolutionDef14 i) (S.frozenι i) (S.resolutionDef9 i)
      (S.frozenCompl i) (S.frozenOpen i h) ((S.disjoint_frozenOpen_frozenCompl i h hnsA).symm)
      ?_ hAV ?_ e he hIW (ζ.hom ≫ (S.resolutionDef14 i ∣_ (S.frozenCompl i))) hgv hblowV
  · rw [Set.union_comm]
    exact S.union_frozenOpen_frozenCompl i h hnsA
  · intro y
    have hy : (S.frozenι i).base y ∈ Set.range ⇑(S.frozenOpen i h).ι.base := by
      refine ⟨e.hom.base y, ?_⟩
      have hc := congrArg (fun f : (S.frozenIdeal i).subscheme ⟶ S.resolutionDef17 i => f.base y) he
      simpa using hc
    rwa [Scheme.Opens.range_ι] at hy

private def coprodRotateHom (A F T : Scheme.{u}) : A ⨿ (T ⨿ F) ⟶ (A ⨿ F) ⨿ T :=
  coprod.desc ((coprod.inl : A ⟶ A ⨿ F) ≫ (coprod.inl : A ⨿ F ⟶ (A ⨿ F) ⨿ T))
    (coprod.desc (coprod.inr : T ⟶ (A ⨿ F) ⨿ T)
      ((coprod.inr : F ⟶ A ⨿ F) ≫ (coprod.inl : A ⨿ F ⟶ (A ⨿ F) ⨿ T)))

private def coprodRotateInv (A F T : Scheme.{u}) : (A ⨿ F) ⨿ T ⟶ A ⨿ (T ⨿ F) :=
  coprod.desc
    (coprod.desc (coprod.inl : A ⟶ A ⨿ (T ⨿ F))
      ((coprod.inr : F ⟶ T ⨿ F) ≫ (coprod.inr : T ⨿ F ⟶ A ⨿ (T ⨿ F))))
    ((coprod.inl : T ⟶ T ⨿ F) ≫ (coprod.inr : T ⨿ F ⟶ A ⨿ (T ⨿ F)))

private def coprodRotateIso (A F T : Scheme.{u}) : A ⨿ (T ⨿ F) ≅ (A ⨿ F) ⨿ T where
  hom := coprodRotateHom A F T
  inv := coprodRotateInv A F T
  hom_inv_id := by
    refine coprod.hom_ext ?_ ?_
    · simp [coprodRotateHom, coprodRotateInv, coprod.inl_desc, coprod.inr_desc]
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [coprodRotateHom, coprodRotateInv, coprod.inl_desc, coprod.inr_desc]
  inv_hom_id := by
    refine coprod.hom_ext ?_ ?_
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [coprodRotateHom, coprodRotateInv, coprod.inl_desc, coprod.inr_desc]
    · simp [coprodRotateHom, coprodRotateInv, coprod.inl_desc, coprod.inr_desc]

private theorem coprodRotateIso_hom (A F T : Scheme.{u}) :
    (coprodRotateIso A F T).hom = coprodRotateHom A F T := rfl

theorem resolution_lemma42 (i : ℕ)
    (h : IsBlowup (coprod.desc (S.resolutionDef14 i) (S.frozenι i)) (S.resolutionDef9 i)) :
    IsBlowup (S.transition i) (S.totalCenter i) := by
  have hq1 : AlgebraicGeometry.QuasiCompact (S.resolutionDef9 i).subschemeι := inferInstance
  have hq2 : AlgebraicGeometry.QuasiCompact
      ((S.resolutionDef9 i).subschemeι ≫
        (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i)) := inferInstance
  have hker : Scheme.Hom.ker (S.resolutionDef9 i).subschemeι = S.resolutionDef9 i := by simp
  have hl : (S.totalCenter i).comap (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i)
      = S.resolutionDef9 i := by
    rw [S.totalCenter_eq i,
      ker_comp_coprod_inl_comap_inl (Y := S.frozenTotal i) (S.resolutionDef9 i).subschemeι, hker]
  have hr : (S.totalCenter i).comap (coprod.inr : S.frozenTotal i ⟶ S.totalSpace i) = ⊤ := by
    rw [S.totalCenter_eq i,
      ker_comp_coprod_inl_comap_inr (Y := S.frozenTotal i) (S.resolutionDef9 i).subschemeι]
  have h₁ : IsBlowup (coprod.desc (S.resolutionDef14 i) (S.frozenι i))
      ((S.totalCenter i).comap (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i)) := by
    rw [hl]; exact h
  have h₂ : IsBlowup (𝟙 (S.frozenTotal i))
      ((S.totalCenter i).comap (coprod.inr : S.frozenTotal i ⟶ S.totalSpace i)) := by
    rw [hr]; exact isBlowup_id _
  have hmap := IsBlowup.coprod h₁ h₂
  have hcomp :
      (coprodRotateIso (S.resolutionDef17 (i + 1)) (S.frozenScheme i) (S.frozenTotal i)).hom ≫
          coprod.map (coprod.desc (S.resolutionDef14 i) (S.frozenι i)) (𝟙 (S.frozenTotal i)) =
        S.transition i := by
    refine coprod.hom_ext ?_ ?_
    · simp [coprodRotateIso_hom, coprodRotateHom, ChartSetup.transition,
        coprod.inl_desc, coprod.inr_desc]
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [coprodRotateIso_hom, coprodRotateHom, ChartSetup.transition,
          coprod.inl_desc, coprod.inr_desc]
  have hfin := hmap.comp_iso
    (coprodRotateIso (S.resolutionDef17 (i + 1)) (S.frozenScheme i) (S.frozenTotal i))
  rw [hcomp] at hfin
  exact hfin

end ChartSetup

def ChartSetup.FrozenLociOpen {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ChartSetup k Y pY) : Prop :=
  ∀ i < S.len, IsOpen (S.frozenLocus i)

def ChartSetup.LevelsNoetherian {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ChartSetup k Y pY) : Prop :=
  ∀ i ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level i)

theorem isExtractionBlowup_of_isolated {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (S : ChartSetup k Y pY)
    (hiso : ChartSetup.FrozenLociOpen S) (hnoeth : ChartSetup.LevelsNoetherian S) :
    S.IsExtractionBlowup := by
  intro i hi
  rw [S.totalTower_map_succ i]
  exact ChartSetup.resolution_lemma42 S i
    (ChartSetup.resolution_lemma40 S i hi (hiso i hi) hnoeth)

def ChartIsolation (A : PrincAlg.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : EmbeddingDatum k Y pY),
    ChartSetup.FrozenLociOpen (D.toChartSetup A)

theorem chartSetupNoetherian_toChartSetup (A : PrincAlg.{u}) (k : Type u) [Field k] [CharZero k]
    (Y : Scheme.{u}) (pY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pY] [AlgebraicGeometry.QuasiCompact pY]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    (D : EmbeddingDatum k Y pY) :
    ChartSetup.LevelsNoetherian (D.toChartSetup A) := by
  intro i hi
  exact ChartSetup.isNoetherian_level (D.toChartSetup A) i hi

theorem chartExtractionWorks_of_chartIsolation (A : PrincAlg.{u}) (h : ChartIsolation A) :
    ChartExtractionWorks A := by
  intro k _ _ Y pY _ _ _ _ D
  exact isExtractionBlowup_of_isolated (D.toChartSetup A) (h k Y pY D)
    (chartSetupNoetherian_toChartSetup A k Y pY D)

def chartImageIdeal {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X)

theorem chartImageIdeal_eq {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) :
    chartImageIdeal f C =
      Scheme.IdealSheafData.vanishingIdeal
        (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X) := rfl

theorem support_chartImageIdeal {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) :
    ((chartImageIdeal f C).support : Set ↥X) = closure (⇑f.base '' C) := by
  rw [chartImageIdeal_eq]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal
    (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X)

theorem support_chartImageIdeal_of_isClosed {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z)
    (hC : IsClosed (⇑f.base '' C)) :
    ((chartImageIdeal f C).support : Set ↥X) = ⇑f.base '' C := by
  rw [support_chartImageIdeal f C, hC.closure_eq]

theorem isClopen_of_mem_irreducibleComponents_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (C : Set ↥X)
    (hC : C ∈ irreducibleComponents ↥X) : IsClopen C :=
  isClopen_irreducibleComponent_of_smooth p inferInstance hC

theorem smooth_subschemeι_vanishingIdeal_comp_of_isClopen {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (C : Set ↥X) (hC : IsClopen C) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.isClosed⟩ : TopologicalSpace.Closeds ↥X)).subschemeι ≫ p) := by
  have hredX : AlgebraicGeometry.IsReduced X := isReduced_of_smooth p
  obtain ⟨e, he⟩ := exists_iso_subscheme_vanishingIdeal_of_isClosed
    (⟨C, hC.isOpen⟩ : X.Opens) hC.isClosed
  have key : AlgebraicGeometry.Smooth
      ((e.hom ≫ Scheme.Opens.ι (⟨C, hC.isOpen⟩ : X.Opens)) ≫ p) := inferInstance
  rw [he] at key
  exact key

namespace ChartSetup

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]

variable (S : ChartSetup k Y pY)

def levelStruct (i : ℕ) : S.level i ⟶ Spec (CommRingCat.of k) :=
  S.ambientSeq.structMap i ≫ S.ambientStruct

theorem levelStruct_def (i : ℕ) :
    S.levelStruct i = S.ambientSeq.structMap i ≫ S.ambientStruct := rfl

def resolutionDef18 (i : ℕ) : S.resolutionDef17 i ⟶ Spec (CommRingCat.of k) :=
  S.resolutionDef21 i ≫ S.levelStruct i

theorem aliveSchemeStruct_eq (i : ℕ) :
    S.resolutionDef18 i = S.resolutionDef21 i ≫ S.levelStruct i := rfl

theorem locallyOfFiniteType_levelStruct (i : ℕ) (hi : i ≤ S.len) :
    AlgebraicGeometry.LocallyOfFiniteType (S.levelStruct i) := by
  have key : ∀ j : ℕ, j ≤ S.len →
      AlgebraicGeometry.LocallyOfFiniteType (S.ambientSeq.structMap j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [BlowupSeq.structMap_zero]
      infer_instance
    | succ n ih =>
      intro hn
      have hft : AlgebraicGeometry.LocallyOfFiniteType (S.ambientSeq.structMap n) :=
        ih (Nat.le_of_succ_le hn)
      have hno : AlgebraicGeometry.IsNoetherian (S.level n) :=
        S.isNoetherian_level n (Nat.le_of_succ_le hn)
      have hprop : AlgebraicGeometry.IsProper (S.ambientSeq.blowupMap n) :=
        blowupIsProper (S.level n) (S.level (n + 1)) (S.ambientSeq.blowupMap n)
          (S.ambientCenter n) (S.ambientSeq.isBlowup_blowupMap n hn)
      have hftb : AlgebraicGeometry.LocallyOfFiniteType (S.ambientSeq.blowupMap n) :=
        inferInstance
      rw [BlowupSeq.structMap_succ]
      infer_instance
  have := key i hi
  rw [S.levelStruct_def i]
  infer_instance

theorem locallyOfFiniteType_aliveSchemeStruct (i : ℕ) (hi : i ≤ S.len) :
    AlgebraicGeometry.LocallyOfFiniteType (S.resolutionDef18 i) := by
  have hlev : AlgebraicGeometry.LocallyOfFiniteType (S.levelStruct i) :=
    S.locallyOfFiniteType_levelStruct i hi
  have hι : AlgebraicGeometry.LocallyOfFiniteType (S.resolutionDef21 i) := inferInstance
  rw [S.aliveSchemeStruct_eq i]
  infer_instance

end ChartSetup

end Hironaka

end
