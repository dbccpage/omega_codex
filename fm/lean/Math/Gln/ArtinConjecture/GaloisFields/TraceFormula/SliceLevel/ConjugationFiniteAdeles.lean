import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.BlockEmbedding
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AutomorphicAnalyticInputs DworkFamily.St
open NumberField.InfinitePlace.Completion

variable {k : Fld} [NumberField k] [IsCMField k]

theorem isPreconnected_infiniteAdeleRing : IsPreconnected (Set.univ : Set (InfiniteAdeleRing k)) := by
  have : (Set.univ : Set (InfiniteAdeleRing k)) = Set.pi Set.univ fun _ => Set.univ := (Set.pi_univ Set.univ).symm
  rw [this]
  refine isPreconnected_univ_pi fun v => ?_
  have hv := IsTotallyComplex.isComplex v
  have e : (Set.univ : Set v.Completion) = (isometryEquivComplexOfIsComplex hv).symm '' Set.univ := by
    simp
  rw [e]
  exact isPreconnected_univ.image _ (isometryEquivComplexOfIsComplex hv).symm.continuous.continuousOn

instance instPreconnectedSpaceInfiniteAdeleRingSubtypeQbMemFld : PreconnectedSpace (InfiniteAdeleRing k) := ⟨isPreconnected_infiniteAdeleRing⟩

def infiniteAdeleInclusion (y : InfiniteAdeleRing k) : RamanujanSelberg.Ad k := ((y, 0) : InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k)

theorem continuous_infiniteAdeleInclusion : Continuous (infiniteAdeleInclusion (k := k)) := by
  unfold infiniteAdeleInclusion
  exact continuous_id.prodMk continuous_const

theorem step1 (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : Continuous c) (y : InfiniteAdeleRing k) : (c (infiniteAdeleInclusion y)).2 = 0 := by
  apply FiniteAdeleRing.ext
  intro v
  set gv : InfiniteAdeleRing k → v.adicCompletion k := fun z => (c (infiniteAdeleInclusion z)).2 v with hgv
  have hcont : Continuous gv := by
    have h1 : Continuous fun z => (c (infiniteAdeleInclusion z)).2 := continuous_snd.comp (hc.comp continuous_infiniteAdeleInclusion)
    exact (RestrictedProduct.continuous_eval v).comp h1
  have h0 : gv 0 = 0 := by
    simp only [hgv]
    have : infiniteAdeleInclusion (0 : InfiniteAdeleRing k) = 0 := rfl
    rw [this, map_zero]; rfl
  by_contra hne
  have hpos : 0 < ‖gv y‖ := norm_pos_iff.2 hne
  have hB : IsClopen (Metric.ball (0 : v.adicCompletion k) ‖gv y‖) := IsUltrametricDist.isClopen_ball _ _
  have hpre : IsClopen (gv ⁻¹' Metric.ball 0 ‖gv y‖) := hB.preimage hcont
  have huniv := hpre.eq_univ ⟨0, by simp [h0, hpos]⟩
  have hy : y ∈ gv ⁻¹' Metric.ball 0 ‖gv y‖ := by rw [huniv]; trivial
  simp at hy

theorem conj_fin (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : IsConj c) (hcc : ∀ x, c (c x) = x) (x : RamanujanSelberg.Ad k) (hx : x.1 = 0) :
    (c x).1 = 0 := by
  have hct := hc.1
  set e := c (infiniteAdeleInclusion 1) with he
  have he2 : e.2 = 0 := step1 c hct 1
  have hce : c e = infiniteAdeleInclusion 1 := hcc _
  have hmul : infiniteAdeleInclusion (1 : InfiniteAdeleRing k) * e = e := by
    apply Prod.ext
    · show 1 * e.1 = e.1; rw [one_mul]
    · show 0 * e.2 = e.2; rw [he2, mul_zero]
  have hmul2 : e * infiniteAdeleInclusion (1 : InfiniteAdeleRing k) = e := by
    apply Prod.ext
    · show e.1 * 1 = e.1; rw [mul_one]
    · show e.2 * 0 = e.2; rw [he2, mul_zero]
  have hE : e = infiniteAdeleInclusion 1 := by
    have := congrArg c hmul
    rw [map_mul, hce, hmul2] at this
    exact this
  have h01 : c (1 - infiniteAdeleInclusion 1) = 1 - infiniteAdeleInclusion 1 := by rw [map_sub, map_one, ← he, hE]
  have hx' : (1 - infiniteAdeleInclusion (1 : InfiniteAdeleRing k)) * x = x := by
    apply Prod.ext
    · show (1 - 1) * x.1 = x.1; rw [hx, mul_zero]
    · show (1 - 0) * x.2 = x.2; rw [sub_zero, one_mul]
  have := congrArg c hx'
  rw [map_mul, h01] at this
  rw [← this]
  show (1 - 1) * (c x).1 = 0
  rw [sub_self, zero_mul]

end ArtinGaloisProofs.SliceLevelBound
