import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part39

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology Matrix
open ProPGrothendieck.SenTheoryCharts (galois_smul_zC)
open ProPGrothendieck.SurfaceActionWeightCriterion (isometry_zC)
theorem weight_one_classes_are_coboundaries : TA := by
  intro p _ E _ _ _ r c hp rc ro cc c1 cz fd
  obtain ⟨d, m, k, a, cm, m1, ck, k1, kk, ha, hk⟩ := cocycle_in_coordinates rc cc c1 cz fd
  obtain ⟨β, γ, hs⟩ := sen_extension_weight_zero_by_weight_one rc hp ro m cm m1 k ck k1 kk a ha
  have z0 : ∀ e, zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) ≠ 0 := fun e => ((padicCyclotomicChar (r e)).isUnit.map (zC p)).ne_zero
  obtain ⟨b, hb⟩ : ∃ b, b = β - γ := ⟨_, rfl⟩
  have F : ∀ᶠ e in 𝓝 (1 : E), c e = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * r e • b - b + (zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) - 1) * γ := hs.mono fun e h => by
    rw [hk] at h
    have h0 := cz e e⁻¹
    rw [mul_inv_cancel, c1 1 (map_one r)] at h0
    have zz := mul_inv_cancel₀ (z0 e)
    rw [hb, padicAbsGaloisGroup_smul_sub₂]
    linear_combination (-1 : ℂ_[p]) * h0 - zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * h - β * zz
  obtain ⟨T, sT, oT, uT⟩ := mem_nhds_iff.1 F
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oT uT
  have FU : ∀ e ∈ U, c e = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * r e • b - b + (zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) - 1) * γ := fun e h => sT (hU h)
  have nU : ∀ᶠ e in 𝓝 (1 : E), e ∈ U := U.toOpenSubgroup.isOpen.mem_nhds (one_mem _)
  by_cases h : ∀ t ∈ U, padicCyclotomicChar (r t) = 1
  · refine ⟨b, nU.mono fun e he => ?_⟩
    rw [FU e he, h e he, Units.val_one, map_one, sub_self, zero_mul, add_zero]
  · push Not at h
    obtain ⟨t, tU, ht⟩ := h
    have zt : zC p (padicCyclotomicChar (r t) : ℤ_[p]ˣ) - 1 ≠ 0 := fun q => ht (Units.ext (isometry_zC.injective ((sub_eq_zero.1 q).trans (map_one _).symm)))
    refine ⟨b + γ, nU.mono fun e he => ?_⟩
    have e3 := FU (e * t) (mul_mem he tU)
    rw [cz, FU e he, FU t tU, map_mul, map_mul, Units.val_mul, map_mul, padicAbsGaloisGroup_mul_smul, padicAbsGaloisGroup_smul_add₂, padicAbsGaloisGroup_smul_sub₂, padicAbsGaloisGroup_smul_mul, padicAbsGaloisGroup_smul_mul, padicAbsGaloisGroup_smul_sub₂, galois_smul_zC,
      show r e • (1 : ℂ_[p]) = 1 from smul_one _] at e3
    have q : zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * (zC p (padicCyclotomicChar (r t) : ℤ_[p]ˣ) - 1) * (r e • γ - γ) = 0 := by linear_combination e3
    have g0 : r e • γ = γ := sub_eq_zero.1 ((mul_eq_zero.1 q).resolve_left (mul_ne_zero (z0 e) zt))
    rw [FU e he, padicAbsGaloisGroup_smul_add₂, g0]
    ring
end ProPGrothendieck.MotivicMarkedExtensions.W
