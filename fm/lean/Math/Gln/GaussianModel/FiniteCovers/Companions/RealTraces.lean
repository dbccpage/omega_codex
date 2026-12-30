import Gln.GaussianModel.FiniteCovers.Companions.Traces
import Gln.GaussianModel.FiniteCovers.Companions.Residues.Main
import Gln.GaussianModel.FiniteCovers.Companions.VirtualSystems.Main
import Gln.GaussianModel.FiniteCovers.Companions.RamifiedPlaces.Main
import Gln.GaussianModel.FiniteCovers.Averages.Values.AmbientInstances
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Main

namespace FiniteCoverTheory.FrobeniusIntegralMatrices
open GaussianFoundations GaussianFoundations.Motives Filter NumberField

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Stage L Z} {E : Subfield ℝ} {ℓ r a : ℕ} [Fact ℓ.Prime] {f : Z → ℝ}

theorem IsWeilFunction.exists_motives (ex : S.Existence) (h : IsWeilFunction S.T E r a f) (ι : ℚ_[ℓ] →+* ℂ) :
    ∃ χ ∈ motives ι, ∀ᶠ p in cofinite, ∀ z, S.T.InClass p z → ∀ n > 0, f (z ^ (n : ℕ)) = χ (S.T.galois (z ^ n)) := by
  have := h.field
  have := S.ground.readings
  obtain ⟨π, inv⟩ := E.subtype.toAddMonoidHom.toRatLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 E.subtype.injective)
  let φ (i) : ℝ →+ ℚ := ((integralBasis E).coord i ∘ₗ π).toAddMonoidHom
  have coord (i) (g : E) : φ i g = (integralBasis E).repr g i := congr((integralBasis E).repr ($inv g) i)
  have each (i) : ∃ χ ∈ motives ι, ∀ᶠ p in cofinite, ∀ z, S.T.InClass p z → ∀ n : ℕ, χ (S.T.galois (z ^ n)) = φ i (f (z ^ n)) := by
    obtain ⟨χ, res⟩ := h.exists_residue ex (φ i) ℓ
    obtain ⟨B, e, k⟩ := Box.exists_box h (fun {g} m int => ⟨_, (coord i ⟨g, m⟩).trans
      (integralBasis_repr_apply E ⟨⟨g, m⟩, (isIntegral_algHom_iff E.subtype.toIntAlgHom E.subtype.injective).1 int⟩ i)⟩) res
    exact ⟨_, (B.isVirtual B.unramified).mem_motives ι, (B.val_eq B.unramified).mono fun p eq z c n => by
      rw [Function.comp_apply, map_pow, eq z c _ (SlidingFunctions.Packets.isFrobMod_of_inClass c), e, k, map_ratCast]⟩
  choose χ mem eq using each
  refine ⟨∑ i, ((integralBasis E i : ℝ) : ℂ) • χ i, sum_mem fun i _ => Submodule.smul_mem _ _ (mem i), ?_⟩
  filter_upwards [eventually_all.2 eq, h.small] with p eq small z c n pos
  have m := (small z c n pos).mem
  simp only [Finset.sum_apply, Pi.smul_apply, eq _ z c]
  simpa [coord _ ⟨_, m⟩, Rat.smul_def, mul_comm, -map_pow] using congr(((($((integralBasis E).sum_repr ⟨_, m⟩) : E) : ℝ) : ℂ)).symm

end FiniteCoverTheory.FrobeniusIntegralMatrices
