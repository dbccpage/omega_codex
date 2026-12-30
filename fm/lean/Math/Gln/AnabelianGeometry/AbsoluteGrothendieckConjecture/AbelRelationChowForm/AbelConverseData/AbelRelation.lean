import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.Defs

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} {M : Mod X}

theorem inertia_smul_zc₃ (u : padicInertiaSubgroup p) (a : ℤ_[p]) : u • GaussFieldAbelConverse.zc p a = GaussFieldAbelConverse.zc p a := by
  show (u : padicAbsGaloisGroup p) • algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) = _
  exact padicAbsGalois_smul_algebraMap _ _

theorem zc_ne_zero_of_ne_zero (a : ℤ_[p]) (ha : a ≠ 0) : GaussFieldAbelConverse.zc p a ≠ 0 := by
  show algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) ≠ 0
  rw [map_ne_zero]
  exact fun h => ha (Subtype.ext h)

theorem abel_relation_over_fixed_field (hC : InC p) (z : Pt M) (XX : Finset z.G.CC) (hXX : z.Reps XX) {N : ℕ} (hh : ℤ_[p])
    (μ : Fin N → M.B) (U : Subgroup (padicInertiaSubgroup p)) (hh0 : hh ≠ 0) (hμ0 : ∀ c, μ c ≠ 0)
    (hμ : ∀ u ∈ U, ∀ j c, u • form (z.c j) (μ c) = form (z.c j) (μ c))
    (hab : ∀ j k, ∑ x ∈ XX, (z.m x : z.G.CC) * z.E x j k =
        ∑ c, z.G.io (GaussFieldAbelConverse.zc p hh * form (z.c j) (μ c) * form (z.c k) (μ c)) / z.β (μ c))
    (K : Type) [NontriviallyNormedField K] (iK : K →+* ℂ_[p]) (hK : GaussFieldAbelConverse.IsFixedFieldOf U iK) :
    ∃ x : Fin N → Fin (M.d + 1) → K, (∀ c, x c ≠ 0) ∧ (∀ c, ∑ l, z.G.io (iK (x c l)) * z.G.θ l ≠ 0) ∧
      ∀ j k, ∑ x ∈ XX, (z.m x : z.G.CC) * z.E x j k =
        ∑ c, z.G.io (iK (x c j * x c k)) / ∑ l, z.G.io (iK (x c l)) * z.G.θ l := by
  have hf : ∀ c l, ∃ k : K, iK k = form (z.c l) (μ c) := fun c l => (hK.2 _).1 fun u hu => hμ u hu l c
  choose kf hkf using hf
  obtain ⟨kh, hkh⟩ := (hK.2 (GaussFieldAbelConverse.zc p hh)).1 fun u _ => inertia_smul_zc₃ u hh
  have hzh : z.G.io (GaussFieldAbelConverse.zc p hh) ≠ 0 := by
    rw [map_ne_zero]; exact zc_ne_zero_of_ne_zero hh hh0
  obtain ⟨cb, hcb, hβ⟩ := (hC.cl1 X M z).2.1
  have hβ0 : ∀ c, z.β (μ c) ≠ 0 := by
    intro c h
    have h1 := hβ (μ c)
    rw [h, norm_zero] at h1
    have h2 : ‖μ c‖ ≤ 0 := by nlinarith [norm_nonneg (μ c)]
    exact hμ0 c (norm_le_zero_iff.1 h2)
  have hden : ∀ c, ∑ l, z.G.io (iK (kh * kf c l)) * z.G.θ l = z.G.io (GaussFieldAbelConverse.zc p hh) * z.β (μ c) := by
    intro c
    simp only [Pt.β, map_mul, hkh, hkf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  refine ⟨fun c l => kh * kf c l, fun c h0 => ?_, fun c => ?_, fun j k => ?_⟩
  · apply hβ0 c
    have h1 := hden c
    have h2 : ∀ l, kh * kf c l = 0 := fun l => congrFun h0 l
    simp only [h2, map_zero, zero_mul, Finset.sum_const_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hzh
  · rw [hden c]; exact mul_ne_zero hzh (hβ0 c)
  · rw [hab j k]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hden c]
    simp only [map_mul, hkh, hkf]
    field_simp [hzh, hβ0 c]

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
