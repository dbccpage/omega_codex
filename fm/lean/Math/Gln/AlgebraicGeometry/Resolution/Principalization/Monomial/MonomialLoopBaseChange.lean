import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupFlat
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCases
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackMarkedTransport
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocalCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLoop
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialMoveRules
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialOneStep
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialSmoothCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialTransport
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

def PullbackComparison.congrData {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')} (g : Y ⟶ X)
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    {I' : Y.IdealSheafData} {m' : ℕ} {E' : List Y.IdealSheafData}
    {s₁ s₂ : MarkedBlowupData q I' m' E'} {t₁ t₂ : MarkedBlowupData p I m E}
    (hs : s₁ = s₂) (ht : t₁ = t₂)
    (c : PullbackComparison g s₁.toMarkedSeq.toBlowupSeq t₁.toMarkedSeq.toBlowupSeq) :
    PullbackComparison g s₂.toMarkedSeq.toBlowupSeq t₂.toMarkedSeq.toBlowupSeq := by
  subst hs
  subst ht
  exact c

noncomputable abbrev MarkedTriple.pullbackGenWith (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData) : MarkedTriple.{u} :=
  (T.pullbackGen Y k' q g).withBoundary E'

private theorem false_of_mem_support_top {X : Scheme.{u}} (y : ↥X)
    (h : y ∈ (⊤ : X.IdealSheafData).support) : False := by
  have hb : (⊤ : X.IdealSheafData).support = ⊥ :=
    (Scheme.IdealSheafData.support_eq_bot_iff _).mpr rfl
  rw [hb] at h
  have h' : y ∈ ((⊥ : TopologicalSpace.Closeds ↥X) : Set ↥X) := h
  rw [TopologicalSpace.Closeds.coe_bot] at h'
  simp at h'

private theorem false_of_mem_support_of_comap_eq_top {A B : Scheme.{u}} (u : B ⟶ A)
    (I : A.IdealSheafData) (htop : I.comap u = ⊤) (y : ↥B) (hz : u.base y ∈ I.support) : False := by
  have hmem : y ∈ (I.comap u).support := Scheme.IdealSheafData.mem_support_comap.mpr hz
  rw [htop] at hmem
  exact false_of_mem_support_top y hmem

private theorem flat_topMap_of_pullbackComparison {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Flat φ] {s' : BlowupSeq X'} {s : BlowupSeq X}
    (c : PullbackComparison φ s' s) : AlgebraicGeometry.Flat c.topMap :=
  MorphismProperty.of_isPullback c.topMap_isPullback.flip inferInstance

private theorem isNoetherian_obj_markedBlowupData {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hX : AlgebraicGeometry.IsNoetherian X) (d : MarkedBlowupData p I m E) :
    ∀ i ≤ d.length, AlgebraicGeometry.IsNoetherian (d.obj i) := by
  have : AlgebraicGeometry.IsNoetherian X := hX
  intro i
  induction i with
  | zero =>
      intro _
      exact isNoetherian_of_iso d.toBlowupData.isoZero.symm
  | succ n ih =>
      intro hn
      have : AlgebraicGeometry.IsNoetherian (d.obj n) := ih (le_of_lt hn)
      exact isNoetherian_of_isBlowup (d.toBlowupData.isBlowup n hn)

private theorem topCenter_ne_top_of_stepOK {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupData p I m E) (h : MarkedBlowupData.MonomialDef1 s) : s.topCenter ≠ ⊤ := h.1

private theorem length_monomialApprox_zero (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u}) :
    (monomialApprox hinv T 0).length = 0 := emptyMarkedData_length _ _ _ _

private theorem nonempty_pullbackComparison_of_oneStep {A B : Scheme.{u}} (φ : B ⟶ A)
    (t : BlowupData A) (t' : BlowupData B) (ht : t.length = 1) (ht' : t'.length = 1)
    (ψ : t'.obj 0 ⟶ t.obj 0)
    (hψ : t'.isoZero.hom ≫ φ ≫ t.isoZero.inv = ψ) (hflat : AlgebraicGeometry.Flat ψ)
    (descentField1 : t'.center 0 = (t.center 0).comap ψ) (hne : t'.center 0 ≠ ⊤) :
    Nonempty (PullbackComparison φ t'.toSeq t.toSeq) := by
  have := hflat
  have hlt : (0 : ℕ) < t.length := by rw [ht]; omega
  have hlt' : (0 : ℕ) < t'.length := by rw [ht']; omega
  have hB : IsBlowup (t.map 0) (t.center 0) := t.isBlowup 0 hlt
  have hB' : IsBlowup (t'.map 0) ((t.center 0).comap ψ) := by
    have h := t'.isBlowup 0 hlt'
    rwa [descentField1] at h
  obtain ⟨qq, -, hqq⟩ := hB.exists_isPullback_of_flat ψ hB'
  refine ⟨PullbackComparison.ofOneStep φ t t' ht ht' qq ?_ ?_ hne⟩
  · rw [hψ]
    exact hqq
  · rw [hψ]
    exact descentField1

private theorem nonempty_pullbackComparison_monomialStep_of_comap_eq_top {k₁ k₂ : Type u}
    [Field k₁] [Field k₂] {X₁ X₂ : Scheme.{u}}
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {I₁ : X₁.IdealSheafData} {m₁ : ℕ}
    {E₁ : List X₁.IdealSheafData} {p₂ : X₂ ⟶ Spec (CommRingCat.of k₂)} {I₂ : X₂.IdealSheafData}
    {m₂ : ℕ} {E₂ : List X₂.IdealSheafData} (g : X₂ ⟶ X₁) (hg : AlgebraicGeometry.Flat g)
    (hinv : IsoInvariance.{u}) (S : MarkedBlowupData p₁ I₁ m₁ E₁)
    (S' : MarkedBlowupData p₂ I₂ m₂ E₂) (hS : MarkedBlowupData.MonomialDef1 S)
    (c : PullbackComparison g S'.toSeq S.toSeq)
    (htop : (S.topCenter).comap c.topMap = ⊤) :
    Nonempty (PullbackComparison g S'.toSeq (MarkedBlowupData.monomialStep hinv S).toSeq) := by
  have := hg
  have : AlgebraicGeometry.Flat c.topMap := flat_topMap_of_pullbackComparison c
  have hdead : ∀ i : ℕ, i < (S.monomialOneStep hS).toBlowupData.length →
      ∀ z : ↥((S.monomialOneStep hS).toBlowupData.obj i),
        z ∈ ((S.monomialOneStep hS).toBlowupData.center i).support →
        ∀ y : ↥(S'.obj S'.length),
          c.topMap.base y ≠ ((S.monomialOneStep hS).toBlowupData.proj i).base z := by
    intro i hi z hz y heq
    have hlen : (S.monomialOneStep hS).toBlowupData.length = 1 :=
      MarkedBlowupData.monomialOneStep_length ..
    have hi0 : i = 0 := by omega
    subst hi0
    have hzz : ((S.monomialOneStep hS).toBlowupData.proj 0).base z ∈ S.topCenter.support := hz
    have hz2 : c.topMap.base y ∈ S.topCenter.support := by
      rw [heq]
      exact hzz
    exact false_of_mem_support_of_comap_eq_top c.topMap S.topCenter htop y hz2
  have hE0 : (emptyMarkedData (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toBlowupData.length = 0 := emptyMarkedData_length _ _ _ _
  have e := PullbackComparison.markedOrderReductionDef7 c.topMap (S.monomialOneStep hS).toBlowupData hdead
    (emptyMarkedData (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toBlowupData hE0
  have c2 := PullbackComparison.concat S.toBlowupData (S.monomialOneStep hS).toBlowupData
    S'.toBlowupData
    (emptyMarkedData (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toBlowupData c e
  refine ⟨?_⟩
  rw [MarkedBlowupData.monomialStep_eq_concat hinv S hS, MarkedBlowupData.concat_toBlowupData]
  exact PullbackComparison.ofConcatEmpty g S'.toBlowupData
    (S.concatData (S.monomialOneStep hS)).toSeq
    (emptyMarkedData (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toBlowupData hE0 c2

private theorem nonempty_pullbackComparison_monomialStep {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    {X₁ X₂ : Scheme.{u}}
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {I₁ : X₁.IdealSheafData} {m₁ : ℕ}
    {E₁ : List X₁.IdealSheafData} {p₂ : X₂ ⟶ Spec (CommRingCat.of k₂)} {I₂ : X₂.IdealSheafData}
    {m₂ : ℕ} {E₂ : List X₂.IdealSheafData} (g : X₂ ⟶ X₁) (hg : AlgebraicGeometry.Flat g)
    (hinv : IsoInvariance.{u}) (S : MarkedBlowupData p₁ I₁ m₁ E₁)
    (S' : MarkedBlowupData p₂ I₂ m₂ E₂) (hS : MarkedBlowupData.MonomialDef1 S)
    (hS' : MarkedBlowupData.MonomialDef1 S') (c : PullbackComparison g S'.toSeq S.toSeq)
    (descentField1 : S'.topCenter = (S.topCenter).comap c.topMap) :
    Nonempty (PullbackComparison g (MarkedBlowupData.monomialStep hinv S').toSeq
      (MarkedBlowupData.monomialStep hinv S).toSeq) := by
  have := hg
  have : AlgebraicGeometry.Flat c.topMap := flat_topMap_of_pullbackComparison c
  have h1 : (S'.monomialOneStep hS').toBlowupData.isoZero.hom ≫ c.topMap ≫
      (S.monomialOneStep hS).toBlowupData.isoZero.inv
      = c.topMap ≫ (S.monomialOneStep hS).toBlowupData.isoZero.inv :=
    Category.id_comp _
  have h2 : c.topMap ≫ (S.monomialOneStep hS).toBlowupData.isoZero.inv = c.topMap :=
    Category.comp_id _
  have hconj : (S'.monomialOneStep hS').toBlowupData.isoZero.hom ≫ c.topMap ≫
      (S.monomialOneStep hS).toBlowupData.isoZero.inv = c.topMap := h1.trans h2
  obtain ⟨e⟩ := nonempty_pullbackComparison_of_oneStep c.topMap
    (S.monomialOneStep hS).toBlowupData
    (S'.monomialOneStep hS').toBlowupData (MarkedBlowupData.monomialOneStep_length ..)
    (MarkedBlowupData.monomialOneStep_length ..) c.topMap hconj
    (flat_topMap_of_pullbackComparison c) descentField1 (topCenter_ne_top_of_stepOK S' hS')
  refine ⟨?_⟩
  rw [MarkedBlowupData.monomialStep_eq_concat hinv S hS,
    MarkedBlowupData.monomialStep_eq_concat hinv S' hS',
    MarkedBlowupData.concat_toBlowupData, MarkedBlowupData.concat_toBlowupData]
  exact PullbackComparison.concat S.toBlowupData (S.monomialOneStep hS).toBlowupData
    S'.toBlowupData (S'.monomialOneStep hS').toBlowupData c e

private theorem minLevel_centerIdeal_comap_cases (hGeom : MonomialGeomInputs.{u})
    (Tn : MarkedTriple.{u})
    (Yj : Scheme.{u}) (k' : Type u) [instk' : Field k'] (qj : Yj ⟶ Spec (CommRingCat.of k'))
    (φ : Yj ⟶ Tn.scheme) (hφ : AlgebraicGeometry.Flat φ)
    (I' : Yj.IdealSheafData) (E2 : List Yj.IdealSheafData)
    (hTn : MonomialStep.IsLocallyMonomialTriple Tn)
    (hTj : MonomialStep.IsLocallyMonomialTriple (@MarkedTriple.mk k' instk' Yj qj I' Tn.mult E2))
    (hI' : I' = Tn.ideal.comap φ)
    (hE2 : MarkedTriple.BoundaryEquiv E2 (Tn.boundary.map fun D => D.comap φ))
    (hordφ : ∀ (A : Tn.scheme.IdealSheafData) (y : ↥Yj),
      orderAt (A.comap φ) y = orderAt A (φ y)) :
    (minLevel I' Tn.mult E2 ≠ 0 → minLevel Tn.ideal Tn.mult Tn.boundary ≠ 0) ∧
      (minLevel Tn.ideal Tn.mult Tn.boundary ≠ 0 →
        ((centerIdeal Tn.ideal Tn.mult Tn.boundary).comap φ = ⊤ ∨
          (minLevel I' Tn.mult E2 ≠ 0 ∧
            centerIdeal I' Tn.mult E2 = (centerIdeal Tn.ideal Tn.mult Tn.boundary).comap φ))) := by
  classical
  have := hφ
  subst hI'
  have htrip : (@MarkedTriple.mk k' instk' Yj qj (Tn.ideal.comap φ) Tn.mult E2).withBoundary
      (Tn.boundary.map fun D => D.comap φ) = Tn.pullbackGen Yj k' qj φ :=
    MarkedTriple.mk_eq_mk Yj Tn.mult rfl rfl rfl
  have hTpb : MonomialStep.IsLocallyMonomialTriple (Tn.pullbackGen Yj k' qj φ) := by
    rw [← htrip]
    exact MonomialStep.isLocallyMonomialTriple_withBoundary hGeom _ hTj _ hE2
  have hP : MonomialStep.TransportPackage Tn Yj k' qj φ :=
    MonomialStep.TransportPackage.of_flat hGeom Tn hTn.valid Yj k' qj φ hTpb.valid hordφ
  have hmin : minLevel (Tn.pullbackGen Yj k' qj φ).ideal (Tn.pullbackGen Yj k' qj φ).mult
      (Tn.pullbackGen Yj k' qj φ).boundary = minLevel (Tn.ideal.comap φ) Tn.mult E2 :=
    (MonomialStep.minLevel_eq_of_boundaryEquiv (Tn.ideal.comap φ) Tn.mult hE2).symm
  have hcenpb : centerIdeal (Tn.pullbackGen Yj k' qj φ).ideal (Tn.pullbackGen Yj k' qj φ).mult
      (Tn.pullbackGen Yj k' qj φ).boundary = centerIdeal (Tn.ideal.comap φ) Tn.mult E2 :=
    (MonomialStep.centerIdeal_eq_of_boundaryEquiv (Tn.ideal.comap φ) Tn.mult hE2).symm
  refine ⟨?_, ?_⟩
  · intro hne
    have hne' : minLevel (Tn.pullbackGen Yj k' qj φ).ideal (Tn.pullbackGen Yj k' qj φ).mult
        (Tn.pullbackGen Yj k' qj φ).boundary ≠ 0 := by
      rw [hmin]
      exact hne
    exact (MonomialStep.minLevel_ne_zero_and_le hGeom Tn Yj k' qj φ hTn hTpb hP hne').1
  · intro h0
    by_cases hz : minLevel (Tn.pullbackGen Yj k' qj φ).ideal (Tn.pullbackGen Yj k' qj φ).mult
        (Tn.pullbackGen Yj k' qj φ).boundary = 0
    · exact Or.inl (MonomialStep.comap_centerIdeal_eq_top hGeom Tn Yj k' qj φ hTn hTpb hP h0
        (Or.inl hz))
    · have hle := (MonomialStep.minLevel_eq_zero_or_key_le hGeom Tn Yj k' qj φ hTn hTpb
        hP).resolve_left hz
      rw [MonomialStep.key_le_iff] at hle
      rcases hle with hlt | ⟨hm, hx, hs⟩
      · exact Or.inl (MonomialStep.comap_centerIdeal_eq_top hGeom Tn Yj k' qj φ hTn hTpb hP h0
          (Or.inr hlt))
      · refine Or.inr ⟨?_, ?_⟩
        · rw [← hmin]
          exact hz
        · rw [← hcenpb]
          exact MonomialStep.centerIdeal_pullbackGen_eq_comap hGeom Tn Yj k' qj φ hTn hTpb hP
            hm.symm hx.symm
            (MonomialStep.chosenIndices_pullbackGen_eq_image Tn Yj k' qj φ hs)

private theorem monomialStep_pullback_cases
    (hGeom : MonomialGeomInputs.{u}) (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hg : AlgebraicGeometry.Flat g) (E' : List Y.IdealSheafData)
    (hT : MonomialStep.IsLocallyMonomialTriple T)
    (hE : MarkedTriple.BoundaryEquiv E' (T.boundary.map fun D => D.comap g))
    (hT' : MonomialStep.IsLocallyMonomialTriple (T.pullbackGenWith Y k' q g E'))
    (hord : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structMap = pB →
      ∀ (IB : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@MarkedTriple.mk T.base T.instField B pB IB T.mult EB).Valid →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), orderAt (A.comap a) z = orderAt A (a z))
    (S : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (S' : MarkedBlowupData (T.pullbackGenWith Y k' q g E').structMap
      (T.pullbackGenWith Y k' q g E').ideal (T.pullbackGenWith Y k' q g E').mult
      (T.pullbackGenWith Y k' q g E').boundary)
    (hTn : MonomialStep.IsLocallyMonomialTriple (monomialTopTriple T S))
    (hTj : MonomialStep.IsLocallyMonomialTriple
      (monomialTopTriple (T.pullbackGenWith Y k' q g E') S'))
    (c : PullbackComparison g S'.toSeq S.toSeq) :
    (MarkedBlowupData.MonomialDef1 S' →
        minLevel (monomialTopTriple T S).ideal (monomialTopTriple T S).mult
          (monomialTopTriple T S).boundary ≠ 0) ∧
      (MarkedBlowupData.MonomialDef1 S →
        Nonempty (PullbackComparison g S'.toSeq
            (MarkedBlowupData.monomialStep hinv S).toSeq) ∨
          (MarkedBlowupData.MonomialDef1 S' ∧
            Nonempty (PullbackComparison g
              (MarkedBlowupData.monomialStep hinv S').toSeq
              (MarkedBlowupData.monomialStep hinv S).toSeq))) := by
  classical
  have hfl1 : AlgebraicGeometry.Flat g := hg
  have hfl2 : @AlgebraicGeometry.Flat (T.pullbackGenWith Y k' q g E').scheme T.scheme g := hg
  have hflt : AlgebraicGeometry.Flat c.topMap := flat_topMap_of_pullbackComparison c
  have hN : ∀ i : ℕ, i ≤ S.length → AlgebraicGeometry.IsNoetherian (S.obj i) :=
    isNoetherian_obj_markedBlowupData hT.valid.isNoetherian S
  have hN' : ∀ i : ℕ, i ≤ S'.length → AlgebraicGeometry.IsNoetherian (S'.obj i) :=
    isNoetherian_obj_markedBlowupData hT'.valid.isNoetherian S'
  obtain ⟨hIdeal, hBdry⟩ := PullbackComparison.topTransport_data S S' c rfl hE hN hN'
  have hsq : IsPullback c.topMap (S'.proj S'.length) (S.proj S.length) g := by
    rw [MarkedBlowupData.proj_eq_structMap S S.length,
      MarkedBlowupData.proj_eq_structMap S' S'.length]
    exact c.topMap_isPullback
  have hordφ : ∀ (A : (S.obj S.length).IdealSheafData) (y : ↥(S'.obj S'.length)),
      orderAt (A.comap c.topMap) y = orderAt A (c.topMap y) :=
    fun A y => hord (S.obj S.length) (S.proj S.length) (S.proj S.length ≫ T.structMap) rfl
      (S.ideal S.length) (S.boundary S.length) hTn.valid (S'.obj S'.length) c.topMap
      (S'.proj S'.length) hsq A y
  have hcore := minLevel_centerIdeal_comap_cases hGeom (monomialTopTriple T S)
    (S'.obj S'.length) k' (S'.proj S'.length ≫ q) c.topMap
    (flat_topMap_of_pullbackComparison c) (S'.ideal S'.length) (S'.boundary S'.length)
    hTn hTj hIdeal hBdry hordφ
  refine ⟨fun hok' => hcore.1
    (minLevel_monomialTopTriple_ne_zero_of_stepOK (T.pullbackGenWith Y k' q g E') S' hok'), ?_⟩
  intro hok
  have h0 := minLevel_monomialTopTriple_ne_zero_of_stepOK T S hok
  rcases hcore.2 h0 with hdead | ⟨hne', hcenEq⟩
  · exact Or.inl
      (nonempty_pullbackComparison_monomialStep_of_comap_eq_top g hg hinv S S' hok c hdead)
  · have hok' : MarkedBlowupData.MonomialDef1 S' :=
      stepOK_of_minLevel_monomialTopTriple_ne_zero hGeom (T.pullbackGenWith Y k' q g E') S'
        hTj hne'
    exact Or.inr ⟨hok', nonempty_pullbackComparison_monomialStep g hg hinv S S' hok hok' c hcenEq⟩

private theorem exists_pullbackComparison_monomialApprox
    (hGeom : MonomialGeomInputs.{u}) (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hg : AlgebraicGeometry.Flat g) (E' : List Y.IdealSheafData)
    (hT : MonomialStep.IsLocallyMonomialTriple T)
    (hE : MarkedTriple.BoundaryEquiv E' (T.boundary.map fun D => D.comap g))
    (hT' : MonomialStep.IsLocallyMonomialTriple (T.pullbackGenWith Y k' q g E'))
    (hord : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structMap = pB →
      ∀ (IB : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@MarkedTriple.mk T.base T.instField B pB IB T.mult EB).Valid →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), orderAt (A.comap a) z = orderAt A (a z))
    (n : ℕ) :
    n ≤ monomialStop hinv T →
    ∃ j : ℕ,
      (∀ j' : ℕ, j' < j →
        MarkedBlowupData.MonomialDef1 (monomialApprox hinv (T.pullbackGenWith Y k' q g E') j')) ∧
      Nonempty (PullbackComparison g
        (monomialApprox hinv (T.pullbackGenWith Y k' q g E') j).toSeq
        (monomialApprox hinv T n).toSeq) := by
  have := hg
  induction n with
  | zero =>
    intro _
    refine ⟨0, fun j' hj' => absurd hj' (Nat.not_lt_zero j'), ⟨?_⟩⟩
    refine PullbackComparison.markedOrderReductionDef7 g (monomialApprox hinv T 0).toBlowupData ?_
      (monomialApprox hinv (T.pullbackGenWith Y k' q g E') 0).toBlowupData
      (length_monomialApprox_zero hinv (T.pullbackGenWith Y k' q g E'))
    intro i hi
    exact absurd hi (by rw [length_monomialApprox_zero hinv T]; exact Nat.not_lt_zero i)
  | succ n ih =>
    intro hn
    have hn' : n < monomialStop hinv T := lt_of_lt_of_le (Nat.lt_succ_self n) hn
    obtain ⟨j, hjstep, hc⟩ := ih (le_of_lt hn')
    obtain ⟨c⟩ := hc
    have hok : MarkedBlowupData.MonomialDef1 (monomialApprox hinv T n) :=
      stepOK_of_lt_monomialStopIndex hinv T.structMap T.ideal T.mult T.boundary n hn'
    rcases (monomialStep_pullback_cases hGeom hinv T Y k' q g hg E' hT hE hT' hord
      (monomialApprox hinv T n)
      (monomialApprox hinv (T.pullbackGenWith Y k' q g E') j)
      (isLocallyMonomialTriple_monomialTopTriple_monomialApprox hGeom hinv T hT n)
      (isLocallyMonomialTriple_monomialTopTriple_monomialApprox hGeom hinv
        (T.pullbackGenWith Y k' q g E') hT' j) c).2 hok with h | ⟨hok', h⟩
    · exact ⟨j, hjstep, h⟩
    · refine ⟨j + 1, ?_, h⟩
      intro j' hj'
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with h1 | h1
      · exact hjstep j' h1
      · rw [h1]
        exact hok'

theorem monomialPrincipalization_isPullbackSeq_of_flat
    (hGeom : MonomialGeomInputs.{u}) (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g] (E' : List Y.IdealSheafData)
    (hT : MonomialStep.IsLocallyMonomialTriple T)
    (hE : MarkedTriple.BoundaryEquiv E' (T.boundary.map fun D => D.comap g))
    (hT' : MonomialStep.IsLocallyMonomialTriple (T.pullbackGenWith Y k' q g E'))
    (hord : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structMap = pB →
      ∀ (IB : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@MarkedTriple.mk T.base T.instField B pB IB T.mult EB).Valid →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), orderAt (A.comap a) z = orderAt A (a z)) :
    IsPullbackSeq g
      (monomialPrincipalization hinv (T.pullbackGenWith Y k' q g E')).toBlowupSeq
      (monomialPrincipalization hinv T).toBlowupSeq := by
  classical
  have hg : AlgebraicGeometry.Flat g := inferInstance
  obtain ⟨j, hjstep, hc⟩ := exists_pullbackComparison_monomialApprox hGeom hinv T Y k' q g hg E'
    hT hE hT' hord (monomialStop hinv T) le_rfl
  obtain ⟨c⟩ := hc
  have hstall : ¬ MarkedBlowupData.MonomialDef1
      (monomialApprox hinv (T.pullbackGenWith Y k' q g E') j) := by
    intro hok'
    refine (monomialStep_pullback_cases hGeom hinv T Y k' q g hg E' hT hE hT' hord
      (monomialApprox hinv T (monomialStop hinv T))
      (monomialApprox hinv (T.pullbackGenWith Y k' q g E') j)
      (isLocallyMonomialTriple_monomialTopTriple_monomialApprox hGeom hinv T hT
        (monomialStop hinv T))
      (isLocallyMonomialTriple_monomialTopTriple_monomialApprox hGeom hinv
        (T.pullbackGenWith Y k' q g E') hT' j) c).1 hok' ?_
    exact minLevel_monomialTopTriple_monomialApprox_stop_eq_zero hGeom hinv T hT
  have hjeq : monomialStopIndex hinv (T.pullbackGenWith Y k' q g E').structMap
      (T.pullbackGenWith Y k' q g E').ideal (T.pullbackGenWith Y k' q g E').mult
      (T.pullbackGenWith Y k' q g E').boundary = j :=
    monomialStopIndex_eq_of_stalls hinv (T.pullbackGenWith Y k' q g E').structMap
      (T.pullbackGenWith Y k' q g E').ideal (T.pullbackGenWith Y k' q g E').mult
      (T.pullbackGenWith Y k' q g E').boundary j
      ((MarkedBlowupData.monomial_lemma12 hinv
        (emptyMarkedData (T.pullbackGenWith Y k' q g E').structMap
          (T.pullbackGenWith Y k' q g E').ideal (T.pullbackGenWith Y k' q g E').mult
          (T.pullbackGenWith Y k' q g E').boundary) j).mpr hstall) hjstep
  rw [monomialPrincipalization_apply, monomialPrincipalization_apply, monomialSeq_eq_iterate,
    monomialSeq_eq_iterate, hjeq]
  exact PullbackComparison.isPullbackSeq c

private theorem smooth_of_isPullback_of_smooth {X Y B Q : Scheme.{u}} {hm : Y ⟶ X}
    [AlgebraicGeometry.Smooth hm] {b : B ⟶ X} {a : Q ⟶ B} {b' : Q ⟶ Y}
    (hsq : IsPullback a b' b hm) : AlgebraicGeometry.Smooth a :=
  MorphismProperty.of_isPullback hsq.flip inferInstance

theorem monomialPrincipalization_isPullbackSeq_of_smooth
    (hGeom : MonomialGeomInputs.{u}) (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (hT : MonomialStep.IsLocallyMonomialTriple T)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (_hq : h ≫ T.structMap = q) (E' : List Y.IdealSheafData)
    (hE : MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
    (hT' : MonomialStep.IsLocallyMonomialTriple ((T.pullbackAlong Y q h).withBoundary E')) :
    IsPullbackSeq h
      (monomialPrincipalization hinv ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq
      (monomialPrincipalization hinv T).toBlowupSeq := by
  have : AlgebraicGeometry.Flat h := inferInstance
  have hE2 : MarkedTriple.BoundaryEquiv E' (T.boundary.map fun D => D.comap h) := hE.symm
  have hT2 : MonomialStep.IsLocallyMonomialTriple (T.pullbackGenWith Y T.base q h E') := hT'
  have hord : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structMap = pB →
      ∀ (IB : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@MarkedTriple.mk T.base T.instField B pB IB T.mult EB).Valid →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b h →
          ∀ (A : B.IdealSheafData) (z : ↥Q), orderAt (A.comap a) z = orderAt A (a z) := by
    intro B b pB hbp IB EB hvalid Q a b' hsq A z
    have : CharZero T.base := hvalid.charZero
    have : AlgebraicGeometry.Smooth pB := hvalid.smooth
    have : AlgebraicGeometry.Smooth a := smooth_of_isPullback_of_smooth hsq
    exact orderAt_comap T.base pB a A z
  exact monomialPrincipalization_isPullbackSeq_of_flat hGeom hinv T Y T.base q h E' hT hE2 hT2 hord

end Hironaka

end
