import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ}

theorem act_smul {H : Type} [Group H] (c : ℂ) (μ : H →₀ ℂ) (φ : H → ℂ) : act (c • μ) φ = c • act μ φ := by
  funext g
  simp only [act, Pi.smul_apply, smul_eq_mul]
  rw [Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
  simp only [mul_assoc]

theorem deltaMultipleProperties_of_delta {w : Pl k} {h : ℕ} {ν₀ : AdicGeneralLinear w m →₀ ℂ} (H : Delta w h ν₀) (c : ℂ) : DeltaMultipleProperties w h ((c • ν₀).mapDomain (finitePlaceEmbedding w)) := by
  refine ⟨fun y hy => ?_, fun φ hφ x hx g => ?_, fun φ b hb ne n α e κ κ0 κs κh one => ne ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
    exact ⟨x, H.1.det x (Finsupp.support_smul hx), rfl⟩
  · rw [Finsupp.mapDomain_smul, act_smul, Pi.smul_apply, Pi.smul_apply, H.1.fix _ _ φ hφ x hx g]
  · obtain rfl : n = m := by rw [← hb.1, ← e]; simp
    subst e
    by_cases z : φ = 0
    · subst z; funext g; simp [act]
    have nz := Proofs₂.EigenvectorSatakeParameters.sat_ne z hb
    have P : PP h α = 0 := Finset.prod_eq_zero (i := κ) (by
      simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      exact ⟨fun i => abs_le.1 (κh i), κ0, κs⟩) (by rw [one, sub_self])
    rw [Finsupp.mapDomain_smul, act_smul, H.1.eig φ α (fun i c => nz (by simpa using ⟨i, c⟩)) hb, P]
    simp

end GeneralLinearForms.Converse
