import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.InertiaLifting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.GaloisAutomorphisms.Main

namespace AbsoluteGrothendieck.W71.GaussFieldBase

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g) (U : Subgroup (padicInertiaSubgroup p))
  (hU : IsOpen (U : Set (padicInertiaSubgroup p)))

theorem isOpen_stabilizer_of_isAlgebraic {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (H : Subfield CC) {y : CC}
    (hy : IsAlgebraic H y) : @IsOpen _ (isometricAutKrullTopology H) {σ : isometricAutFixing H | σ.1 y = y} := by
  letI := isometricAutKrullTopology H
  have hyL : y ∈ relativeAlgebraicClosure H := mem_algebraicClosure_iff.2 hy
  have h1 : {σ : isometricAutFixing H | σ.1 y = y} = isometricAutRestrict H ⁻¹'
      (MulAction.stabilizer (relativeAlgebraicClosure H ≃ₐ[H] relativeAlgebraicClosure H) (⟨y, hyL⟩ : relativeAlgebraicClosure H) : Set _) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    constructor
    · intro h; exact Subtype.ext ((isometricAutRestrict_apply H σ ⟨y, hyL⟩).trans h)
    · intro h; exact (isometricAutRestrict_apply H σ ⟨y, hyL⟩).symm.trans (congrArg Subtype.val h)
  rw [h1]
  exact (stabilizer_isOpen_of_isIntegral _).preimage continuous_induced_dom

theorem io_mem_arithmeticForm_H_of_mem_fixSet (z : ℂ_[p]) (hz : z ∈ GaussFieldAbelConverse.fixSet U) : G.io z ∈ (gaussArithmeticForm G U hU).H :=
  Subfield.subset_closure (Or.inl (Subfield.le_topologicalClosure _
    (Subfield.subset_closure (Or.inl ⟨z, hz, rfl⟩))))

theorem gaussVariable_mem_gaussArithmeticForm (k : Fin g) : G.θ k ∈ (gaussArithmeticForm G U hU).H :=
  Subfield.subset_closure (Or.inl (Subfield.le_topologicalClosure _
    (Subfield.subset_closure (Or.inr ⟨k, rfl⟩))))

theorem isAlgebraic_arithmeticForm_io_of_isAlgebraic (y : ℂ_[p]) (hy : IsAlgebraic ℚ_[p] y) :
    IsAlgebraic (gaussArithmeticForm G U hU).H (G.io y) := by
  obtain ⟨q, hq0, hq⟩ := hy
  let j : ℚ_[p] →+* (gaussArithmeticForm G U hU).H := (G.io.comp (algebraMap ℚ_[p] ℂ_[p])).codRestrict _
    (fun c => io_mem_arithmeticForm_H_of_mem_fixSet G U hU _ fun u _ => padicAbsGalois_smul_algebraMap (u : padicAbsGaloisGroup p) c)
  refine ⟨q.map j, (Polynomial.map_ne_zero_iff j.injective).2 hq0, ?_⟩
  have hc : (algebraMap (gaussArithmeticForm G U hU).H G.CC).comp j = G.io.comp (algebraMap ℚ_[p] ℂ_[p]) := by
    ext c; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂,
    ← Polynomial.aeval_def, hq, map_zero]

def restrictionToInertia (res : isometricAutFixing (gaussArithmeticForm G U hU).H →* (gaussArithmeticForm G U hU).U) :
    isometricAutFixing (gaussArithmeticForm G U hU).H →* padicInertiaSubgroup p := U.subtype.comp res

theorem continuous_restrictionToInertia (res : isometricAutFixing (gaussArithmeticForm G U hU).H →* (gaussArithmeticForm G U hU).U)
    (hR : GaussFieldAbelConverse.IsRes (gaussArithmeticForm G U hU) res) :
    @Continuous _ _ (isometricAutKrullTopology (gaussArithmeticForm G U hU).H) _ (restrictionToInertia G U hU res) := by
  letI := isometricAutKrullTopology (gaussArithmeticForm G U hU).H
  haveI := isTopologicalGroup_isometricAutFixing (gaussArithmeticForm G U hU).H
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one, tendsto_subtype_rng]
  intro s hs
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) s).1 hs
  let b := Module.finBasis ℚ_[p] E
  have halg : ∀ i, IsAlgebraic (gaussArithmeticForm G U hU).H (G.io ((b i : PadicAlgCl p) : ℂ_[p])) := fun i => by
    refine isAlgebraic_arithmeticForm_io_of_isAlgebraic G U hU _ ?_
    rw [PadicComplex.coe_eq]
    exact (Algebra.IsAlgebraic.isAlgebraic (b i : PadicAlgCl p)).algebraMap
  have hO : (⋂ i, {σ : isometricAutFixing (gaussArithmeticForm G U hU).H | σ.1 (G.io ((b i : PadicAlgCl p) : ℂ_[p])) =
      G.io ((b i : PadicAlgCl p) : ℂ_[p])}) ∈ 𝓝 (1 : isometricAutFixing (gaussArithmeticForm G U hU).H) :=
    (isOpen_iInter_of_finite fun i => isOpen_stabilizer_of_isAlgebraic _ (halg i)).mem_nhds
      (Set.mem_iInter.2 fun i => rfl)
  refine Filter.mem_map.2 ?_
  filter_upwards [hO] with σ hσ
  apply hEs
  rintro ⟨y, hy⟩
  set r : padicAbsGaloisGroup p := ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)
  have hb : ∀ i, r (E.val (b i)) = E.val (b i) := fun i => by
    apply AbsoluteGrothendieck.PadicGaloisTowers.Gal.padicAlgCl_coe_injective
    show ((r (b i : PadicAlgCl p) : PadicAlgCl p) : ℂ_[p]) = ((b i : PadicAlgCl p) : ℂ_[p])
    rw [← padicAbsGalois_smul_coe]
    apply gaussFieldBase_lemma6 G
    exact (hR σ _).symm.trans (Set.mem_iInter.1 hσ i)
  have hyE : E.val ⟨y, hy⟩ =
      ∑ i, algebraMap ℚ_[p] (PadicAlgCl p) (b.repr ⟨y, hy⟩ i) * E.val (b i) := by
    conv_lhs => rw [← b.sum_repr ⟨y, hy⟩]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  show r (E.val ⟨y, hy⟩) = E.val ⟨y, hy⟩
  rw [hyE, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, AlgEquiv.commutes, hb i]

theorem exists_restriction_eq_of_mem (res : isometricAutFixing (gaussArithmeticForm G U hU).H →* (gaussArithmeticForm G U hU).U)
    (hR : GaussFieldAbelConverse.IsRes (gaussArithmeticForm G U hU) res) (u : padicInertiaSubgroup p) (hu : u ∈ U) :
    ∃ γ : isometricAutFixing (gaussArithmeticForm G U hU).H, (res γ : padicInertiaSubgroup p) = u := by
  obtain ⟨σ, hn, hio, hy, -⟩ := AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.exists_inert_lift_fixing_variables (gaussArithmeticForm G U hU) u
  obtain ⟨γ, hγ, -⟩ := exists_isometricAut_lift G U hU res hR σ u hu ⟨hn, hio, hy⟩
  exact ⟨γ, hγ⟩

theorem range_restrictionToInertia (res : isometricAutFixing (gaussArithmeticForm G U hU).H →* (gaussArithmeticForm G U hU).U)
    (hR : GaussFieldAbelConverse.IsRes (gaussArithmeticForm G U hU) res) :
    (((restrictionToInertia G U hU res).range : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) = U := by
  ext u
  constructor
  · rintro ⟨γ, rfl⟩
    exact (res γ).2
  · intro hu
    obtain ⟨γ, hγ⟩ := exists_restriction_eq_of_mem G U hU res hR u hu
    exact ⟨γ, hγ⟩

end

end AbsoluteGrothendieck.W71.GaussFieldBase
