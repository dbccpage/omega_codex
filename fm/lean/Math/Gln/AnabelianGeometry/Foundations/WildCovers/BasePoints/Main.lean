import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Statement
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.RiemannRochSpace

universe u

namespace PadicSections
namespace Y

open PadicSections.B

theorem one_le_place_deg_of_isUnif {k F : Type u} [Field k] [Field F] [Algebra k F] {g : ℤ}
    (hG : IsGenus k F g) (hRR : RiemannRochSerreDualityForForms k F g)
    (z : HPlace k F) {tz : F} (htz : IsUnif z tz) : 1 ≤ (z.deg : ℤ) := by
  classical
  have h0 := (hRR 0).2
  have h1 := (hRR (Finsupp.single z 1)).2
  have := (hRR (Finsupp.single z 1)).1
  have := (hG.1 0).1
  have hH : Module.finrank k (PadicSections.O.BoundedPoleForms k F 0) ≤
      Module.finrank k (PadicSections.O.BoundedPoleForms k F (Finsupp.single z 1)) :=
    Submodule.finrank_mono (Loc_H0_mono (fun V => by
      rw [Finsupp.zero_apply, Finsupp.single_apply]; split_ifs <;> norm_num))
  have hle : LSp (-Finsupp.single z (1 : ℤ)) ≤ LSp (0 : HDiv k F) :=
    Loc_LSp_mono (fun V => by
      rw [Finsupp.neg_apply, Finsupp.zero_apply, Finsupp.single_apply]; split_ifs <;> norm_num)
  have h1mem : (1 : F) ∈ LSp (0 : HDiv k F) :=
    Submodule.subset_span (inL_one_of_effective₂ (fun V => le_of_eq (Finsupp.zero_apply).symm))
  have h1not : (1 : F) ∉ LSp (-Finsupp.single z (1 : ℤ)) := fun h => by
    have := Loc_inL h z tz htz
    rw [map_one, Finsupp.neg_apply, Finsupp.single_eq_same, neg_neg, zpow_one] at this
    exact absurd htz.1 (not_lt.2 this)
  have hlt : LSp (-Finsupp.single z (1 : ℤ)) < LSp (0 : HDiv k F) :=
    lt_of_le_of_ne hle (fun h => h1not (h ▸ h1mem))
  have hL := Submodule.finrank_lt_finrank_of_lt hlt
  have hd0 : HDiv.deg (0 : HDiv k F) = 0 := by simp [HDiv.deg]
  rw [hd0, neg_zero] at h0
  rw [Loc_deg_single] at h1
  omega

theorem exists_inL_pole_at_place {k F : Type u} [Field k] [Field F] [Algebra k F] {g : ℤ}
    (hG : IsGenus k F g) (hRR : RiemannRochSerreDualityForForms k F g)
    (z : HPlace k F) (hd : 1 ≤ (z.deg : ℤ)) (E : HDiv k F) (hE : E.deg = 0) (hEz : E z = 0)
    (hsub : PadicSections.O.BoundedPoleForms k F E ≤ PadicSections.O.BoundedPoleForms k F (E - Finsupp.single z 1)) :
    ∃ f : F, InL (-(E - Finsupp.single z 1)) f ∧ 1 < z.1.valuation f := by
  classical
  have h0 := (hRR E).2
  have h1 := (hRR (E - Finsupp.single z 1)).2
  have := (hRR (E - Finsupp.single z 1)).1
  have := (hG.1 (-E)).1
  have hH := Submodule.finrank_mono hsub
  have hdeg : (E - Finsupp.single z 1).deg = E.deg - z.deg := by
    have := (degHom k F).map_sub E (Finsupp.single z 1)
    change HDiv.deg (E - _) = HDiv.deg E - HDiv.deg _ at this
    rw [this, Loc_deg_single]
  by_contra hno
  push Not at hno
  have hle : LSp (-(E - Finsupp.single z 1)) ≤ LSp (-E) := by
    apply Submodule.span_le.2
    intro f hf
    apply Submodule.subset_span
    intro V t ht
    by_cases hV : V = z
    · rw [hV, Finsupp.neg_apply, hEz, neg_zero, neg_zero, zpow_zero]
      exact hno f hf
    · have hf' := hf V t ht
      have e : (-(E - Finsupp.single z 1) : HDiv k F) V = (-E : HDiv k F) V := by
        simp [Ne.symm hV]
      rw [e] at hf'
      exact hf'
  have hM := Submodule.finrank_mono hle
  rw [hdeg, hE] at h1
  rw [hE] at h0
  omega

theorem basePointFormExists_holds : PadicSections.Y.BasePointFormExists := by
  intro k F _ _ _ _ g hF hG _ hRR hNH D hD _ z hz
  classical
  obtain ⟨tz, htz⟩ := exists_isUnif_of_isFunField₆ hF z
  have hd := one_le_place_deg_of_isUnif hG hRR z htz
  by_contra hno
  push Not at hno
  have hD0 : HDiv.deg D = 0 := AddMonoidHom.mem_ker.1 hD
  have hDdeg : ∀ j : ℤ, (j • D).deg = 0 := by
    intro j
    have := map_zsmul (degHom k F) j D
    change HDiv.deg (j • D) = j • HDiv.deg D at this
    rw [this, hD0, smul_zero]
  have hDz : ∀ j : ℤ, (j • D) z = 0 := by intro j; simp [hz]
  obtain ⟨f1, hf1, hv1⟩ := exists_inL_pole_at_place hG hRR z hd ((1 : ℤ) • D) (hDdeg 1) (hDz 1)
    (fun ω hω => hno 1 (Or.inl rfl) ω hω)
  obtain ⟨f2, hf2, hv2⟩ := exists_inL_pole_at_place hG hRR z hd ((-1 : ℤ) • D) (hDdeg (-1)) (hDz (-1))
    (fun ω hω => hno (-1) (Or.inr rfl) ω hω)
  have hp := inL_add_mul₄ hf1 hf2
  have hE : -((1 : ℤ) • D - Finsupp.single z 1) + -((-1 : ℤ) • D - Finsupp.single z 1) =
      Finsupp.single z 1 + Finsupp.single z 1 := by
    rw [one_smul, neg_smul, one_smul]; abel
  rw [hE] at hp
  have hnn : ∀ V, 0 ≤ (Finsupp.single z (1 : ℤ) + Finsupp.single z 1 : HDiv k F) V := by
    intro V; rw [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> norm_num
  have h1 := inL_one_of_effective₂ hnn
  have := (hG.1 (Finsupp.single z 1 + Finsupp.single z 1)).1
  obtain ⟨w, hw⟩ := finrank_le_one_iff.1 (hNH z z)
  obtain ⟨c1, hc1⟩ := hw ⟨1, Submodule.subset_span h1⟩
  obtain ⟨c2, hc2⟩ := hw ⟨f1 * f2, Submodule.subset_span hp⟩
  have e1 : c1 • (w : F) = 1 := congrArg Subtype.val hc1
  have e2 : c2 • (w : F) = f1 * f2 := congrArg Subtype.val hc2
  have hc10 : c1 ≠ 0 := by
    rintro rfl; rw [zero_smul] at e1; exact zero_ne_one e1
  have ew : (w : F) = algebraMap k F c1⁻¹ := by
    rw [← mul_one (algebraMap k F c1⁻¹), ← Algebra.smul_def, ← e1, inv_smul_smul₀ hc10]
  have hc : f1 * f2 = algebraMap k F (c2 * c1⁻¹) := by
    rw [← e2, ew, Algebra.smul_def, map_mul]
  have hle : z.1.valuation (f1 * f2) ≤ 1 := by
    rw [hc]; exact (z.1.valuation_le_one_iff _).2 (z.2.1 _)
  rw [map_mul] at hle
  exact absurd hle (not_le.2 (lt_of_lt_of_le hv1 (le_mul_of_one_le_right' hv2.le)))

end Y
end PadicSections
