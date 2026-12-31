import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetLocal.StandardData
import Gln.ArtinConjecture.GaloisFields.LFunctions.SchwartzFactorization.LeftStabiliser
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.ZelevinskyTheorems
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ SymplecticTransfer AdelicSymplecticBasics
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalZetaFourier
variable {x : LocalCorrespondence.LF} {n : ℕ}
instance borelSpace_generalLinear : BorelSpace (x.G n) := ⟨rfl⟩

theorem sc : SecondCountableTopology (x.G n) := by
  have : SecondCountableTopology (Fv x.F x.v) := inferInstance
  exact glSecondCountable

theorem fib_eq (J : Subgroup (x.G n)) (c : x.G n ⧸ J) :
    {g : x.G n | (g : x.G n ⧸ J) = c} = (fun g => c.out⁻¹ * g) ⁻¹' (J : Set (x.G n)) := by
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
  constructor
  · intro h; exact QuotientGroup.eq.1 ((QuotientGroup.out_eq' c).trans h.symm)
  · intro h; exact ((QuotientGroup.eq.2 h).symm).trans (QuotientGroup.out_eq' c)

theorem quot_countable (J : Subgroup (x.G n)) (hJ : IsOpen (J : Set (x.G n))) : Countable (x.G n ⧸ J) := by
  have := sc (x := x) (n := n)
  have hu : (Set.univ : Set (x.G n ⧸ J)).Countable := by
    refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun c => {g : x.G n | (g : x.G n ⧸ J) = c}) ?_ ?_ ?_
    · intro c _ d _ hcd
      exact Set.disjoint_left.2 fun g h1 h2 => hcd (h1.symm.trans h2)
    · intro c _
      show IsOpen {g : x.G n | (g : x.G n ⧸ J) = c}
      rw [fib_eq]; exact hJ.preimage (continuous_const_mul _)
    · intro c _; exact ⟨c.out, QuotientGroup.out_eq' c⟩
  exact Set.countable_univ_iff.1 hu

theorem coset_hasSum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure (x.G n)) [μ.IsMulLeftInvariant] (J : Subgroup (x.G n)) (hJ : IsOpen (J : Set (x.G n)))
    (hJ1 : μ J = 1) (F : x.G n → E) (hF : ∀ g, ∀ j ∈ J, F (g * j) = F g) (hi : Integrable F μ) :
    HasSum (fun c : x.G n ⧸ J => F c.out) (∫ g, F g ∂μ) := by
  have := quot_countable J hJ
  let s : x.G n ⧸ J → Set (x.G n) := fun c => {g | (g : x.G n ⧸ J) = c}
  have hs : ∀ c, s c = (fun g => c.out⁻¹ * g) ⁻¹' (J : Set (x.G n)) := fib_eq J
  have hm : ∀ c, MeasurableSet (s c) := fun c => by
    rw [hs]; exact (hJ.preimage (continuous_const_mul _)).measurableSet
  have hd : Pairwise (Function.onFun Disjoint s) := fun c d hcd =>
    Set.disjoint_left.2 fun g h1 h2 => hcd (h1.symm.trans h2)
  have hU : (⋃ c, s c) = Set.univ := Set.eq_univ_of_forall fun g => Set.mem_iUnion.2 ⟨_, rfl⟩
  have h := hasSum_integral_iUnion hm hd (by rw [hU]; exact hi.integrableOn)
  rw [hU, Measure.restrict_univ] at h
  convert h using 1
  funext c
  have hv : Set.EqOn F (fun _ => F c.out) (s c) := fun g hg => by
    have hj : c.out⁻¹ * g ∈ J := by rw [hs] at hg; exact hg
    show F g = F c.out
    rw [← hF c.out _ hj, mul_inv_cancel_left]
  rw [setIntegral_congr_fun (hm c) hv, setIntegral_const]
  have : μ (s c) = 1 := by rw [hs, measure_preimage_mul]; exact hJ1
  simp [Measure.real, this]

theorem exists_haar (J : Subgroup (x.G n)) (hJ : IsOpen (J : Set (x.G n))) (hK : J ≤ RamanujanSelberg.KO x.v n) :
    ∃ μ : Measure (x.G n), μ.IsHaarMeasure ∧ μ J = 1 := by
  let μ0 : Measure (x.G n) := Measure.haar
  have hc : IsCompact (J : Set (x.G n)) :=
    (ArtinGaloisProofs.z6fact2.isCompact_integralGL₆ x n).of_isClosed_subset (Subgroup.isClosed_of_isOpen J hJ) fun g hg => hK hg
  have h0 : μ0 J ≠ 0 := (hJ.measure_pos μ0 ⟨1, J.one_mem⟩).ne'
  have ht : μ0 J ≠ ⊤ := hc.measure_lt_top.ne
  refine ⟨(μ0 J)⁻¹ • μ0, Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.2 ht) (ENNReal.inv_ne_top.2 h0), ?_⟩
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 ht]

theorem measure_J0 (μ : Measure (x.G n)) [μ.IsHaarMeasure] (J J₀ : Subgroup (x.G n)) (hJ : IsOpen (J : Set (x.G n)))
    (hJJ : J ≤ J₀) (hK : J₀ ≤ RamanujanSelberg.KO x.v n) : μ J₀ = J.relIndex J₀ * μ J := by
  have hJ0 : IsOpen (J₀ : Set (x.G n)) := Subgroup.isOpen_mono hJJ hJ
  have oe : Topology.IsOpenEmbedding (J₀.subtype) := hJ0.isOpenEmbedding_subtypeVal
  have hν : (μ.comap J₀.subtype).IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) μ oe
  have hcpt : CompactSpace J₀ := isCompact_iff_compactSpace.1
    ((ArtinGaloisProofs.z6fact2.isCompact_integralGL₆ x n).of_isClosed_subset (Subgroup.isClosed_of_isOpen J₀ hJ0) fun g hg => hK hg)
  have hU : IsOpen ((J.subgroupOf J₀ : Subgroup J₀) : Set J₀) := Subgroup.subgroupOf_isOpen J₀ J hJ
  have : Finite (J₀ ⧸ J.subgroupOf J₀) := Subgroup.quotient_finite_of_isOpen _ hU
  have : (J.subgroupOf J₀).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have key := Subgroup.index_mul_measure (J.subgroupOf J₀) hU.measurableSet (μ.comap J₀.subtype)
  rw [oe.measurableEmbedding.comap_apply, oe.measurableEmbedding.comap_apply, Set.image_univ,
    Subgroup.coe_subgroupOf, Set.image_preimage_eq_inter_range, Subgroup.coe_subtype, Subtype.range_coe_subtype,
    ] at key
  have e : (J : Set (x.G n)) ∩ {g | g ∈ J₀} = J := Set.inter_eq_left.2 fun g hg => hJJ hg
  rw [e] at key
  exact key.symm

end ArtinGaloisProofs.LocalZetaFourier
