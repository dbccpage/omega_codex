import Gln.GaussianModel.FiniteCovers.Diffusion.SteepMarginals
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Plane

namespace FiniteCoverTheory.Plane
open GaussianFoundations GaussianFoundations.Rules Diffusion MeasureTheory Set

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] (P : Plane L Z)

theorem explicit {S : Zeros.Spectrum Z} (g : S.Gives P.c.square.energy) : Explicit S P.c.κTotal :=
  have ⟨_, H⟩ := Crossings.Arith.solved (c := P.c)
  (steep H).explicit H.crosses g

theorem noDiffusion [P.HasInfinity] : HasNoDiffusionPart P.energy P.ι := by
  refine ⟨P.M.energy_smul, fun b => ?_⟩
  obtain ⟨S, H⟩ := Crossings.Arith.solved (c := P.c)
  obtain ⟨C, p, b', h⟩ := (P.explicit H.gives).energy_le H.crosses H.gives b
  obtain ⟨K, k⟩ := HasInfinity.lintegral_le (P := P) b'
  refine ⟨C * (1 + 2 * K), fun α m o le s v => ?_⟩
  have μ := mass_nonneg o.profile
  have n i : 0 ≤ m i := (integral_nonneg fun _ => abs_nonneg _).trans (v i 1 1 (by simp))
  have t : 0 ≤ ∑' i, m i := tsum_nonneg n
  have i := o.profile.integrable
  have two u : variation α u ≤ mass α + mass α :=
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((i.comp_mul_right u).add i) (.of_forall fun z =>
      (abs_sub _ _).trans (by rw [abs_of_nonneg (o.nonneg _), abs_of_nonneg (o.nonneg _)]; rfl))).trans
        (by rw [integral_add' (i.comp_mul_right u) i, integral_mul_right_eq_self α]; rfl)
  obtain ⟨f, e⟩ := h α (K * (mass α + mass α + ∑' i, m i)) ⟨o.1, o.2, o.3, o.4⟩ (le.trans (indicator_le_self' fun _ _ => zero_le_one))
    (fun z ne => (abs_lt.2 (mem_of_indicator_ne_zero (s := Z.pos ⁻¹' Ioo (-b) b) (((o.nonneg z).lt_of_ne' ne).trans_le (le z)).ne')).le) (by positivity) <|
    (k _ _ _ (fun z _ => ENNReal.ofReal_le_ofReal (two z)) fun i g u l => ENNReal.ofReal_le_ofReal (v i g u l)).trans_eq <| by
      rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_add _ t, ENNReal.ofReal_tsum_of_nonneg n s, ENNReal.ofReal_coe_nnreal]; positivity
  refine (ite_eq_left f).trans_le (ENNReal.ofReal_le_ofReal (e.trans ?_))
  change C * (mass α + _) ≤ _
  linarith [(by positivity : 0 ≤ C * (1 + K) * ∑' i, m i)]

end FiniteCoverTheory.Plane
