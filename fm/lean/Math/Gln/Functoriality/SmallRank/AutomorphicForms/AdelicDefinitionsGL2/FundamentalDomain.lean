import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.DefinitionProperties
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.AdditiveCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
open NumberField IsDedekindDomain MeasureTheory Matrix
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion NumberField.mixedEmbedding
set_option linter.unusedSectionVars false
noncomputable section
namespace GT
namespace San
open AutomorphicRepresentationsGL hiding IsCusp
variable {K : Type} [Field K] [NumberField K]
open scoped Classical in
def bk (y : mixedSpace K) : InfiniteAdeleRing K := fun w =>
  if h : w.IsReal then (ringEquivRealOfIsReal h).symm (y.1 ⟨w, h⟩)
  else (ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.1 h)).symm (y.2 ⟨w, not_isReal_iff_isComplex.1 h⟩)
theorem continuous_toInfiniteAdele₃ : Continuous (bk : _ → InfiniteAdeleRing K) := by
  refine continuous_pi fun w => ?_
  by_cases h : w.IsReal
  · have : (fun y => bk (K := K) y w) = fun y => (isometryEquivRealOfIsReal h).symm (y.1 ⟨w, h⟩) :=
      funext fun y => dif_pos h
    exact this ▸ (isometryEquivRealOfIsReal h).symm.continuous.comp
      ((continuous_apply (⟨w, h⟩ : {w : InfinitePlace K // w.IsReal})).comp continuous_fst)
  · have c := not_isReal_iff_isComplex.1 h
    have : (fun y => bk (K := K) y w) = fun y => (isometryEquivComplexOfIsComplex c).symm (y.2 ⟨w, c⟩) :=
      funext fun y => dif_neg h
    exact this ▸ (isometryEquivComplexOfIsComplex c).symm.continuous.comp
      ((continuous_apply (⟨w, c⟩ : {w : InfinitePlace K // w.IsComplex})).comp continuous_snd)
theorem continuous_ringEquiv_mixedSpace₂ : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace K) := by
  show Continuous fun x : InfiniteAdeleRing K =>
    ((fun v : {w : InfinitePlace K // w.IsReal} => extensionEmbeddingOfIsReal v.2 (x v.1)),
      fun v : {w : InfinitePlace K // w.IsComplex} => extensionEmbedding v.1 (x v.1))
  exact (continuous_pi fun v => (isometry_extensionEmbeddingOfIsReal v.2).continuous.comp
    (continuous_apply (A := fun w : InfinitePlace K => w.Completion) v.1)).prodMk
    (continuous_pi fun v => (isometry_extensionEmbedding v.1).continuous.comp
      (continuous_apply (A := fun w : InfinitePlace K => w.Completion) v.1))
theorem bk_ringEquiv_mixedSpace (x : InfiniteAdeleRing K) : bk (InfiniteAdeleRing.ringEquiv_mixedSpace K x) = x := by
  funext w
  by_cases h : w.IsReal
  · exact (dif_pos h).trans ((ringEquivRealOfIsReal h).symm_apply_apply (x w))
  · exact (dif_neg h).trans ((ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.1 h)).symm_apply_apply (x w))
theorem ringEquiv_mixedSpace_bk (y : mixedSpace K) : InfiniteAdeleRing.ringEquiv_mixedSpace K (bk y) = y := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · show ringEquivRealOfIsReal w.2 (bk y w.1) = _
    rw [show bk y w.1 = (ringEquivRealOfIsReal w.2).symm (y.1 w) from dif_pos w.2, RingEquiv.apply_symm_apply]
  · have h : ¬ w.1.IsReal := not_isReal_iff_isComplex.2 w.2
    show ringEquivComplexOfIsComplex w.2 (bk y w.1) = _
    rw [show bk y w.1 = (ringEquivComplexOfIsComplex w.2).symm (y.2 w) from dif_neg h, RingEquiv.apply_symm_apply]
def Xi : Ad K ≃ₜ mixedSpace K × FiniteAdeles₄ K where
  toFun a := (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1, a.2)
  invFun y := ((bk y.1, y.2) : InfiniteAdeleRing K × FiniteAdeles₄ K)
  left_inv a := Prod.ext (bk_ringEquiv_mixedSpace a.1) rfl
  right_inv y := Prod.ext (ringEquiv_mixedSpace_bk y.1) rfl
  continuous_toFun := (continuous_ringEquiv_mixedSpace₂.comp (continuous_fst (X := InfiniteAdeleRing K) (Y := FiniteAdeles₄ K))).prodMk
    (continuous_snd (X := InfiniteAdeleRing K) (Y := FiniteAdeles₄ K))
  continuous_invFun := (continuous_toInfiniteAdele₃.comp continuous_fst).prodMk continuous_snd
theorem Xi_add (a b : Ad K) : (Xi (a + b)).1 = (Xi a).1 + (Xi b).1 :=
  map_add (InfiniteAdeleRing.ringEquiv_mixedSpace K) a.1 b.1
theorem Xi_alg (c : K) : (Xi (algebraMap K (Ad K) c)).1 = mixedEmbedding K c :=
  (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K).symm
instance : BorelSpace (Ad K) := ⟨rfl⟩
instance : LocallyCompactSpace (Ad K) := inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing K × FiniteAdeles₄ K))
instance : SecondCountableTopology (Ad K) := (Xi (K := K)).secondCountableTopology
instance : T2Space (Ad K) := (Xi (K := K)).symm.t2Space
instance instCountableSubtypeAdeleRingRingOfIntegersMemAddSubgroupPrincipalSubgroup : Countable (AdeleRing.principalSubgroup (𝓞 K) K) :=
  (Set.countable_range (algebraMap K (Ad K))).to_subtype
variable (K) in
def D0 : Set (Ad K) := {a | (Xi a).1 ∈ ZSpan.fundamentalDomain (latticeBasis K) ∧ a.2 ∈ IntegralFiniteAdeles₃ K}
theorem D0_meas : MeasurableSet (D0 K) := by
  have h1 : Measurable fun a : Ad K => (Xi a).1 := (continuous_fst.comp Xi.continuous).measurable
  have h2 : IsOpen {a : Ad K | a.2 ∈ IntegralFiniteAdeles₃ K} :=
    isOpen_integralFiniteAdeles₄.preimage (continuous_snd (X := InfiniteAdeleRing K) (Y := FiniteAdeles₄ K))
  exact (h1 (ZSpan.fundamentalDomain_measurableSet _)).inter h2.measurableSet
theorem algebraMap_integer_mem_Ohat (o : 𝓞 K) : algebraMap K (FiniteAdeles₄ K) (o : K) ∈ IntegralFiniteAdeles₃ K := fun v => by
  rw [ev_alg]; exact (LocalHarmonicAnalysis.WeilRepresentationPresentation.norm_toV_le_one_iff v _).2 (v.valuation_le_one o)
theorem exists_rep (x : Ad K) : ∃ c : K, algebraMap K (Ad K) c + x ∈ D0 K := by
  obtain ⟨q, hq⟩ := strongApproximation_finiteAdeles.exists_mem_open (s := {y | y - x.2 ∈ IntegralFiniteAdeles₃ K})
    (isOpen_integralFiniteAdeles₄.preimage (by fun_prop)) ⟨x.2, by simp [zero_mem]⟩
  set z := (Xi (algebraMap K (Ad K) (-q) + x)).1 with hz
  obtain ⟨o, ho⟩ := (mem_span_latticeBasis K).1 (SetLike.coe_mem (ZSpan.floor (latticeBasis K) z))
  have ho' : mixedEmbedding K (o : K) = ZSpan.floor (latticeBasis K) z := ho
  refine ⟨-q - o, ?_, ?_⟩
  · have : (Xi (algebraMap K (Ad K) (-q - o) + x)).1 = ZSpan.fract (latticeBasis K) z := by
      have e : algebraMap K (Ad K) (-q - o) + x = algebraMap K (Ad K) (-(o : K)) + (algebraMap K (Ad K) (-q) + x) := by
        rw [sub_eq_neg_add (-q), map_add]; ring
      rw [e, Xi_add, Xi_alg, ZSpan.fract_apply, ← ho', map_neg, ← hz]; abel
    rw [this]; exact ZSpan.fract_mem_fundamentalDomain _ _
  · have : (algebraMap K (Ad K) (-q - o) + x).2 =
        -(algebraMap K (FiniteAdeles₄ K) q - x.2) - algebraMap K (FiniteAdeles₄ K) (o : K) := by
      show algebraMap K (FiniteAdeles₄ K) (-q - o) + x.2 = _
      rw [map_sub, map_neg]; ring
    rw [this]
    exact sub_mem (neg_mem hq) (algebraMap_integer_mem_Ohat o)
theorem rep_unique {x : Ad K} {c c' : K} (h : algebraMap K (Ad K) c + x ∈ D0 K)
    (h' : algebraMap K (Ad K) c' + x ∈ D0 K) : c = c' := by
  have e : algebraMap K (Ad K) c' + x = algebraMap K (Ad K) (c' - c) + (algebraMap K (Ad K) c + x) := by
    rw [map_sub]; ring
  have h2 : algebraMap K (FiniteAdeles₄ K) (c' - c) ∈ IntegralFiniteAdeles₃ K := by
    have := sub_mem h'.2 h.2
    rwa [show (algebraMap K (Ad K) c' + x).2 - (algebraMap K (Ad K) c + x).2 = algebraMap K (FiniteAdeles₄ K) (c' - c) by
      show (algebraMap K (FiniteAdeles₄ K) c' + x.2) - (algebraMap K (FiniteAdeles₄ K) c + x.2) = _
      rw [map_sub]; ring] at this
  obtain ⟨o, ho⟩ := LocalHarmonicAnalysis.WeilRepresentationPresentation.int_of (q := c' - c) fun v => by simpa [ev_alg] using h2 v
  have hm : mixedEmbedding K (c' - c) ∈ Submodule.span ℤ (Set.range (latticeBasis K)) :=
    (mem_span_latticeBasis K).2 ⟨o, by rw [← ho]; rfl⟩
  have f1 := ZSpan.fract_eq_self.2 h.1
  have f2 := ZSpan.fract_eq_self.2 h'.1
  rw [e, Xi_add, Xi_alg, ZSpan.fract_zSpan_add _ _ hm, f1] at f2
  have : mixedEmbedding K (c' - c) = 0 := by simpa using f2
  have := (mixedEmbedding_injective K) (this.trans (map_zero _).symm)
  exact (sub_eq_zero.1 this).symm
theorem fd (μ : Measure (Ad K)) : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 K) K) (D0 K) μ := by
  refine IsAddFundamentalDomain.mk' D0_meas.nullMeasurableSet fun x => ?_
  obtain ⟨c, hc⟩ := exists_rep x
  have m : algebraMap K (Ad K) c ∈ AdeleRing.principalSubgroup (𝓞 K) K := ⟨c, rfl⟩
  refine ⟨⟨_, m⟩, hc, ?_⟩
  rintro ⟨y, c', rfl⟩ h
  have h' : algebraMap K (Ad K) c' + x ∈ D0 K := h
  exact Subtype.ext (congrArg (algebraMap K (Ad K)) (rep_unique h' hc))
theorem D0_compact : ∃ C : Set (Ad K), IsCompact C ∧ D0 K ⊆ C := by
  refine ⟨Xi.symm '' (closure (ZSpan.fundamentalDomain (latticeBasis K)) ×ˢ (IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K))),
    (((ZSpan.fundamentalDomain_isBounded _).isCompact_closure).prod isCompact_integralFiniteAdeles₄).image Xi.symm.continuous, ?_⟩
  intro a ha
  exact ⟨Xi a, ⟨subset_closure ha.1, ha.2⟩, Xi.symm_apply_apply a⟩
end San
end GT
