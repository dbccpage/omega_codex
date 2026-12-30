import Gln.AbelianVarieties.ThetaFunctions.Reduction.AbelianVarietyDefs

namespace Five.GeneratorExistence

variable {l : ℕ} [hl : Fact l.Prime] (τ : ℤ√2 →+* PadicAlgCl l)
variable {τ}
variable {k : Fld}

theorem exists_generators (M : Fld) [NumberField M] :
    ∃ S : Finset Qb, ∀ g : RingAut Qb, (∀ a ∈ S, g a = a) → g ∈ Gal M := by
  classical
  let b := Module.finBasis ℚ M
  refine ⟨Finset.univ.image fun i => (b i : Qb), fun g hg z hz => ?_⟩
  have e : z = ∑ i, (b.repr ⟨z, hz⟩ i : Qb) * (b i : Qb) := by
    have := congrArg (algebraMap M Qb) (b.sum_repr ⟨z, hz⟩)
    rw [map_sum] at this
    refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Rat.smul_def, map_mul, map_ratCast]; rfl
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_ratCast, hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]

end Five.GeneratorExistence
