import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantCharacterLift
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
theorem cont_C {A T : Type} [CommRing A] [IsLocalRing A] [TopologicalSpace T] {m : ℕ} (h : T → A) (H : IsCont A h) :
    IsCont (MvPowerSeries (Fin m) A) fun t => (MvPowerSeries.C (h t) : MvPowerSeries (Fin m) A) := by
  obtain ⟨N, hN, hm, hc⟩ := H
  have hJ : Ideal.map (MvPowerSeries.C : A →+* MvPowerSeries (Fin m) A) (Ring.jacobson A) ≤ Ring.jacobson (MvPowerSeries (Fin m) A) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, ← Ideal.jacobson_bot, Ideal.mem_jacobson_bot]
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot] at hx
    intro y
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simpa using hx (MvPowerSeries.constantCoeff y)
  refine ⟨Ideal.map (MvPowerSeries.C : A →+* MvPowerSeries (Fin m) A) (N : Ideal A), Ideal.FG.map hN _,
    fun t => Ideal.mem_map_of_mem _ (hm t), fun n t => ?_⟩
  filter_upwards [hc n t] with t' h1
  change _ ∈ (Ring.jacobson A ^ n : Ideal A) • (N : Ideal A) at h1
  change _ ∈ (Ring.jacobson (MvPowerSeries (Fin m) A) ^ n : Ideal _) • (Ideal.map (MvPowerSeries.C : A →+* MvPowerSeries (Fin m) A) (N : Ideal A))
  rw [Ideal.smul_eq_mul] at h1 ⊢
  rw [← map_sub]
  have h2 := Ideal.mem_map_of_mem (MvPowerSeries.C : A →+* MvPowerSeries (Fin m) A) h1
  rw [Ideal.map_mul, Ideal.map_pow] at h2
  exact Ideal.mul_mono_left (Ideal.pow_right_mono hJ n) h2

end ArtinAllFieldsProofs.DeterminantCharacterLift
