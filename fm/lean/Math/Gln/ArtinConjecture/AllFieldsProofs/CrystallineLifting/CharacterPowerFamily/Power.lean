import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CharacterPowerFamily.LogarithmCharacter
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CharacterPowerFamily.ExponentialSeries
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families

open Filter Topology
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal
open ArtinSoluble.L.Blk (weil mono recip deg weilToGalois)
noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedQuadraticLogarithm
open ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [hp : Fact p.Prime] (C : Const p) {E : PField p} (hE : UnramifiedQuadraticBase C ≤ E)

def elt (z : ℤ_[p] × ℤ_[p]) : IntegerSubring₂ E :=
  ⟨algebraMap ℚ_[p] _ (z.1 : ℚ_[p]) + algebraMap ℚ_[p] _ (z.2 : ℚ_[p]) * rC C,
    add_mem (E.algebraMap_mem _) (mul_mem (E.algebraMap_mem _) (rC_mem C hE)), by
      rw [← norm_algebraMap' ℂ_[p], map_add, map_mul, algMap_coe, algMap_coe]
      have := (rt C).norm_rho ((z.1 : ℚ_[p]), (z.2 : ℚ_[p]))
      rw [rho_apply] at this
      exact this.trans_le (max_le z.1.norm_le_one z.2.norm_le_one)⟩

theorem algebraMap_elt_eq_rho (z : ℤ_[p] × ℤ_[p]) :
    algebraMap (PadicAlgCl p) ℂ_[p] (elt C hE z).1 = rho (algebraMap _ _ (rC C)) ((z.1 : ℚ_[p]), (z.2 : ℚ_[p])) := by
  rw [elt, map_add, map_mul, algMap_coe, algMap_coe, rho_apply]

theorem exists_pow (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (B : Dom E) (w : B) (hw : w ∈ IsLocalRing.maximalIdeal (B : Type))
    (hE : UnramifiedQuadraticBase C ≤ E) : ∃ X : 𝒦.fixingSubgroup → B, IsPow C w X := by
  obtain ⟨φ, hφ⟩ := exists_hom C 𝒦
  let h7 := C.B.seven_le
  refine ⟨fun g => ser B h7 w hw (elt C hE (φ g).toAdd), ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun n t => ?_⟩,
    fun b s l hl e => ?_⟩
  · have c : Continuous fun g => (φ g).toAdd := continuous_toAdd.comp φ.continuous
    filter_upwards [c.continuousAt.eventually (Metric.closedBall_mem_nhds (φ t).toAdd (pow_pos (inv_pos.2 (one_pos.trans (p_gt (p := p)))) n))]
      with t' ht'
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, smul_eq_mul, Ideal.mul_top]
    refine ser_sub B h7 w hw ?_
    rw [AddSubgroupClass.coe_sub, ← norm_algebraMap' ℂ_[p], map_sub, algebraMap_elt_eq_rho, algebraMap_elt_eq_rho, ← map_sub, (rt C).norm_rho]
    rw [dist_eq_norm] at ht'
    exact ht'
  · change algebraMap (PadicAlgCl p) ℂ_[p] (b.f (ser B h7 w hw (elt C hE (φ (weilToGalois s)).toAdd))) =
      NormedSpace.exp (algebraMap (PadicAlgCl p) ℂ_[p] (b.f w) * l)
    rw [ser_pt, algebraMap_elt_eq_rho, hφ s l hl e]
    rfl

end ArtinAllFieldsProofs.UnramifiedQuadraticLogarithm
