import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Coordinates.ChartGeom
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCEmpty
import Gln.AlgebraicGeometry.Resolution.Derivations.DivisorLocal
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.ForMathlib.Topology
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.ClosedEmbeddingBasic
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.CoverEmbedding
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.CoverGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

private def topChart {Y : Scheme.{u}} {k : Type u} [Field k] {q : Y ⟶ Spec (CommRingCat.of k)}
    {V : Y.Opens} {m : ℕ} (c : EtaleChart q V m)
    (hEt : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ c.map)) :
    EtaleChart (V.ι ≫ q) (⊤ : V.toScheme.Opens) m where
  map := (⊤ : V.toScheme.Opens).ι ≫ c.map
  comp_struct := by rw [Category.assoc, c.comp_struct]
  isEtale := hEt

private theorem topChart_coordIdeal {Y : Scheme.{u}} {k : Type u} [Field k]
    {q : Y ⟶ Spec (CommRingCat.of k)} {V : Y.Opens} {m : ℕ} (c : EtaleChart q V m)
    (hEt : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ c.map))
    (S : Finset (Fin m)) :
    restrictIdeal (c.coordIdeal S) (⊤ : V.toScheme.Opens) = (topChart c hEt).coordIdeal S := by
  simp only [restrictIdeal_eq, EtaleChart.coordIdeal_eq]
  exact (Scheme.IdealSheafData.comap_comp _ _ _).symm

private theorem false_of_chart_support {Z : Scheme.{u}} {k : Type u} [Field k]
    (p : Z ⟶ Spec (CommRingCat.of k)) (hZ : IsAffineOpen (⊤ : Z.Opens)) {m : ℕ}
    (c : EtaleChart p (⊤ : Z.Opens) m) (j : Fin m) (D : Z.IdealSheafData)
    (hD : restrictIdeal D (⊤ : Z.Opens) = c.coordIdeal {j})
    (hsupp : ∀ y : ↥Z, y ∈ D.support) (y₀ : ↥Z) : False := by
  have hnzd := coord_mem_nonZeroDivisors hZ c j
  have hno : ∀ y : ↥Z, y ∉ Z.basicOpen (c.coord j) := by
    intro y hy
    have hu := (Z.mem_basicOpen (c.coord j) y trivial).mp hy
    have h1 : stalkIdeal D y ≠ ⊤ := (mem_support_iff_stalkIdeal_ne_top D y).mp (hsupp y)
    apply h1
    rw [stalkIdeal_eq_span_germ_coord p hZ c j D hD y trivial, Ideal.span_singleton_eq_top]
    exact hu
  have hnil : IsNilpotent (c.coord j) := by
    rw [Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact hZ.isCompact]
    refine le_antisymm ?_ bot_le
    intro y hy
    exact absurd hy (hno y)
  obtain ⟨n, hn⟩ := hnil
  have hone : (1 : ↑(Z.presheaf.obj (Opposite.op (⊤ : Z.Opens)))) = 0 :=
    (mem_nonZeroDivisors_iff.mp (pow_mem hnzd n)).2 1 (by rw [one_mul, hn])
  have h1 : stalkIdeal D y₀ ≠ ⊤ := (mem_support_iff_stalkIdeal_ne_top D y₀).mp (hsupp y₀)
  apply h1
  rw [stalkIdeal_eq_span_germ_coord p hZ c j D hD y₀ trivial, Ideal.eq_top_iff_one]
  have hstalk1 : (1 : ↑(Z.presheaf.stalk y₀)) = 0 := by
    have h := congrArg (CommRingCat.Hom.hom (Z.presheaf.germ (⊤ : Z.Opens) y₀ trivial)) hone
    simp at h
  rw [hstalk1]
  exact Submodule.zero_mem _

theorem nonzeroOnComponents_of_etaleChartAt {Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (K : Y.IdealSheafData)
    (hfin : (irreducibleComponents ↥Y).Finite)
    (hloc : ∀ y : ↥Y, y ∈ K.support → ∃ (U : Y.Opens) (_ : y ∈ U) (m : ℕ)
      (ch : EtaleChart q U m) (S : Finset (Fin m)),
      S.Nonempty ∧ restrictIdeal K U = ch.coordIdeal S) :
    NonzeroOnComponents K := by
  rw [nonzeroOnComponents_iff]
  intro T hT hTsub
  have hTirr : IsIrreducible T := hT.1
  have hOfin : (irreducibleComponents ↥Y \ {T}).Finite := hfin.subset Set.sdiff_subset
  have hOclosed : IsClosed (⋃₀ (irreducibleComponents ↥Y \ {T})) := by
    rw [Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion hOfin
      (fun s hs => isClosed_of_mem_irreducibleComponents s hs.1)
  have hOsub : ∀ z : ↥Y, z ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) → z ∈ T := by
    intro z hz
    by_cases hEq : irreducibleComponent z = T
    · rw [← hEq]
      exact mem_irreducibleComponent
    · exact (hz (Set.mem_sUnion.mpr ⟨irreducibleComponent z,
        ⟨irreducibleComponent_mem_irreducibleComponents z,
          fun hmem => hEq (Set.mem_singleton_iff.mp hmem)⟩,
        mem_irreducibleComponent⟩)).elim
  obtain ⟨x, hxT, hxO⟩ :
      ∃ x : ↥Y, x ∈ T ∧ x ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) := by
    by_contra hcon
    push Not at hcon
    have hsub : T ⊆ ⋃₀ ((hOfin.toFinset : Finset (Set ↥Y)) : Set (Set ↥Y)) := by
      intro t ht
      rw [Set.Finite.coe_toFinset]
      exact hcon t ht
    obtain ⟨C, hCmem, hTC⟩ := isIrreducible_iff_sUnion_isClosed.mp hTirr hOfin.toFinset
      (fun C hC => isClosed_of_mem_irreducibleComponents C (hOfin.mem_toFinset.mp hC).1) hsub
    have hC := hOfin.mem_toFinset.mp hCmem
    exact hC.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm (hT.2 hC.1.1 hTC) hTC))
  obtain ⟨U, hxU, m, ch, S, hSne, hKU⟩ := hloc x (hTsub hxT)
  obtain ⟨j, hjS⟩ := hSne
  have hWopen : IsOpen ((U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ) :=
    U.isOpen.inter hOclosed.isOpen_compl
  obtain ⟨V, hVaff, hxV, hVle⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⟨(U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ, hWopen⟩ : Y.Opens) from
      ⟨hxU, hxO⟩)
  have hVsub : (V : Set ↥Y) ⊆ ((U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ) := hVle
  have hVU : V ≤ U := fun z hz => (hVsub hz).1
  have hVO : ∀ z : ↥Y, z ∈ V → z ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) :=
    fun z hz => (hVsub hz).2
  have hKV : restrictIdeal K V = (ch.restrict hVU).coordIdeal S :=
    restrictIdeal_coordIdeal_of_le hVU ch K S hKU
  have : IsAffine V.toScheme := hVaff
  have hTopAff : IsAffineOpen (⊤ : V.toScheme.Opens) := isAffineOpen_top V.toScheme
  have hEt : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ (ch.restrict hVU).map) := by
    have : AlgebraicGeometry.Etale (ch.restrict hVU).map := (ch.restrict hVU).isEtale
    infer_instance
  have hmemV : ∀ y : ↥V.toScheme, (V.ι).base y ∈ V := by
    intro y
    have h : ((V.ι).base y) ∈ (V : Set ↥Y) := by
      rw [← Scheme.Opens.range_ι V]
      exact ⟨y, rfl⟩
    exact h
  have hsupp : ∀ y : ↥V.toScheme,
      y ∈ ((ch.restrict hVU).coordIdeal ({j} : Finset (Fin m))).support := by
    intro y
    have hyV : (V.ι).base y ∈ V := hmemV y
    have hyT : (V.ι).base y ∈ T := hOsub _ (hVO _ hyV)
    have hmem : (V.ι).base y ∈ (K.support : Set ↥Y) := hTsub hyT
    have h2 : y ∈ ((K.comap V.ι).support : Set ↥V.toScheme) := by
      rw [support_comap_eq V.ι K]
      exact hmem
    have h3 : y ∈ ((ch.restrict hVU).coordIdeal S).support := by
      rw [← hKV, restrictIdeal_eq]
      exact h2
    rw [← one_le_orderAt_iff_mem_support] at h3 ⊢
    exact le_trans h3 (orderAt_le_of_le
      ((ch.restrict hVU).coordIdeal_mono (Finset.singleton_subset_iff.mpr hjS)) y)
  have y₀ : ↥V.toScheme := (⟨x, hxV⟩ : ↥V)
  exact false_of_chart_support (V.ι ≫ q) hTopAff (topChart (ch.restrict hVU) hEt) j
    ((ch.restrict hVU).coordIdeal ({j} : Finset (Fin m)))
    (topChart_coordIdeal (ch.restrict hVU) hEt ({j} : Finset (Fin m))) hsupp y₀

namespace CoverDatum

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

abbrev hypScheme (C : CoverDatum p τ I c) : Scheme.{u} :=
  C.toCoverData.glueIdeal.subscheme

abbrev hypStructMap (C : CoverDatum p τ I c) :
    C.hypScheme ⟶ Spec (CommRingCat.of k) :=
  C.toCoverData.glueIdeal.subschemeι ≫ C.proj ≫ p

theorem smooth_hypStructMap (C : CoverDatum p τ I c) :
    AlgebraicGeometry.Smooth C.hypStructMap :=
  ((isSmoothDivisor_iff (C.proj ≫ p) C.toCoverData.glueIdeal).mp
    C.isSmoothDivisor_glueIdeal).2

theorem closedEmbedding_lemma3 (C : CoverDatum p τ I c) :
    CoordinatesDef2 C.hypStructMap ([] : List C.hypScheme.IdealSheafData) := by
  have : AlgebraicGeometry.Smooth C.hypStructMap := C.smooth_hypStructMap
  exact coordinates_lemma29 C.hypStructMap

theorem isAffine_hypScheme (C : CoverDatum p τ I c) : IsAffine C.hypScheme := by
  have : IsAffine C.toCoverData.total := C.isAffine_total
  exact isAffine_of_isAffineHom C.toCoverData.glueIdeal.subschemeι

instance instIsAffineHypScheme (C : CoverDatum p τ I c) : IsAffine C.hypScheme :=
  C.isAffine_hypScheme

theorem isAffine_starFiber (C : CoverDatum p τ I c) [IsClosedImmersion τ] :
    IsAffine C.starFiber := by
  have : IsAffine C.toCoverData.total := C.isAffine_total
  have := C.isClosedImmersion_starEmb
  exact isAffine_of_isAffineHom C.starEmb

instance instIsAffineStarFiber (C : CoverDatum p τ I c) [IsClosedImmersion τ] :
    IsAffine C.starFiber :=
  C.isAffine_starFiber

theorem nonzeroOnComponents_glueIdeal (C : CoverDatum p τ I c)
    [TopologicalSpace.NoetherianSpace ↥C.toCoverData.total] :
    NonzeroOnComponents C.toCoverData.glueIdeal := by
  refine nonzeroOnComponents_of_etaleChartAt (C.proj ≫ p) C.toCoverData.glueIdeal
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  obtain ⟨i, hi⟩ := C.toCoverData.exists_mem_summandOpen y
  rcases C.hypersurface i with htop | ⟨n, ch, j, hch⟩
  · exfalso
    have h1 : restrictIdeal C.toCoverData.glueIdeal (C.toCoverData.summandOpen i) = ⊤ := by
      rw [MaxContactBody.CoverData.restrictIdeal_glueIdeal_summandOpen, htop]
      simp
    exact not_mem_support_of_restrictIdeal_eq_top _ _ h1 y hi hy
  · refine ⟨C.toCoverData.summandOpen i, hi, n, C.toCoverData.summandChart i ch, {j},
      ⟨j, Finset.mem_singleton_self j⟩, ?_⟩
    rw [MaxContactBody.CoverData.restrictIdeal_glueIdeal_summandOpen, hch,
      MaxContactBody.CoverData.summandChart_coordIdeal]

theorem ker_starFactor_le_contactIdeal (C : CoverDatum p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.starFactor ≤ C.contactIdeal := by
  rw [C.contactIdeal_eq_imageIdeal_starFactor]
  exact ker_le_map_idealSheaf C.starFactor (I.comap C.starToBase)

theorem support_contactIdeal_subset_support_ker (C : CoverDatum p τ I c)
    [IsClosedImmersion τ] :
    (C.contactIdeal.support : Set ↥C.hypScheme) ⊆
      ((Scheme.Hom.ker C.starFactor).support : Set ↥C.hypScheme) := by
  intro x hx
  have hx' : x ∈ C.contactIdeal.support := hx
  rw [mem_support_iff_stalkIdeal_ne_top] at hx'
  show x ∈ (Scheme.Hom.ker C.starFactor).support
  rw [mem_support_iff_stalkIdeal_ne_top]
  intro hker
  have h1 := stalkIdeal_mono (ker_starFactor_le_contactIdeal C) x
  rw [hker, top_le_iff] at h1
  exact hx' h1

theorem nonzeroOnComponents_ker_starFactor (C : CoverDatum p τ I c) [IsClosedImmersion τ]
    [TopologicalSpace.NoetherianSpace ↥C.hypScheme]
    (hloc : ∀ x : ↥C.starFiber, ∃ (W : C.hypScheme.Opens)
      (_ : C.starFactor.base x ∈ W) (m : ℕ) (ch : EtaleChart C.hypStructMap W m)
      (S : Finset (Fin m)),
      S.Nonempty ∧ restrictIdeal (Scheme.Hom.ker C.starFactor) W = ch.coordIdeal S) :
    NonzeroOnComponents (Scheme.Hom.ker C.starFactor) := by
  refine nonzeroOnComponents_of_etaleChartAt C.hypStructMap (Scheme.Hom.ker C.starFactor)
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  obtain ⟨x, hx⟩ : ∃ x : ↥C.starFiber, C.starFactor.base x = y := by
    have hr : ((Scheme.Hom.ker C.starFactor).support : Set ↥C.hypScheme)
        = Set.range (⇑C.starFactor) := by
      rw [Scheme.Hom.support_ker]
      exact (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
        C.starFactor).isClosed_range.closure_eq
    have hy' : y ∈ Set.range (⇑C.starFactor) := by
      rw [← hr]; exact hy
    exact hy'
  obtain ⟨W, hW, m, ch, S, hS, hres⟩ := hloc x
  exact ⟨W, hx ▸ hW, m, ch, S, hS, hres⟩

theorem nonzeroOnComponents_contactIdeal (C : CoverDatum p τ I c) [IsClosedImmersion τ]
    [TopologicalSpace.NoetherianSpace ↥C.hypScheme]
    (hloc : ∀ x : ↥C.starFiber, ∃ (W : C.hypScheme.Opens)
      (_ : C.starFactor.base x ∈ W) (m : ℕ) (ch : EtaleChart C.hypStructMap W m)
      (S : Finset (Fin m)),
      S.Nonempty ∧ restrictIdeal (Scheme.Hom.ker C.starFactor) W = ch.coordIdeal S) :
    NonzeroOnComponents C.contactIdeal := by
  have hker := C.nonzeroOnComponents_ker_starFactor hloc
  rw [nonzeroOnComponents_iff] at hker ⊢
  intro T hT hTsub
  exact hker T hT (hTsub.trans (C.support_contactIdeal_subset_support_ker))

theorem schemeDim_hypScheme_lt (C : CoverDatum p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p]
    [TopologicalSpace.NoetherianSpace ↥C.toCoverData.total]
    [Nonempty ↥C.hypScheme] :
    schemeDim C.hypScheme < schemeDim C.toCoverData.total := by
  have : AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) := C.locallyOfFiniteType_proj_comp
  have : AlgebraicGeometry.QuasiCompact (C.proj ≫ p) := C.quasiCompact_proj_comp
  have hker : NonzeroOnComponents (Scheme.Hom.ker C.toCoverData.glueIdeal.subschemeι) := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact C.nonzeroOnComponents_glueIdeal
  exact schemeDim_lt_of_isClosedImmersion_of_nonzeroOnComponents (C.proj ≫ p)
    C.toCoverData.glueIdeal.subschemeι hker

end CoverDatum

end Hironaka

end
