import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.DimensionStatement
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.SpaceIntersection

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem finrank_map_add_finrank_inf_ker₅ {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (φ : V →ₗ[k] W) (p : Submodule k V) [FiniteDimensional k p] :
    Module.finrank k (p.map φ) + Module.finrank k (p ⊓ LinearMap.ker φ : Submodule k V) =
      Module.finrank k p := by
  have h := LinearMap.finrank_range_add_finrank_ker (φ.comp p.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp] at h
  have e : Submodule.comap p.subtype (LinearMap.ker φ) =
      Submodule.comap p.subtype (p ⊓ LinearMap.ker φ) := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [e, (Submodule.comapSubtypeEquivOfLe (inf_le_left : p ⊓ LinearMap.ker φ ≤ p)).finrank_eq] at h
  exact h

theorem deg_single_of_forall_deg_eq_one {k F : Type} [Field k] [Field F] [Algebra k F]
    (h1 : ∀ V : HPlace k F, V.deg = 1) (P : HPlace k F) (m : ℤ) :
    HDiv.deg (Finsupp.single P m : HDiv k F) = m := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), h1 P]
  simp


open Classical in
theorem finrank_map_dual_cohomology_eq_key {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) {g : ℤ} (hg : IsGenus k F g) {C : Set (HPlace k F)} {D X Y : HDiv k F}
    (hD : 0 < D.deg) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hX : ∀ V, V ∉ C → X V = 0)
    (hY : ∀ V, V ∈ C → Y V = 0) (hdX : 2 * g - 2 < -D.deg + X.deg)
    (hdY : 2 * g - 2 < -D.deg + Y.deg) :
    FiniteDimensional k ((LSp (-D + X + Y)).map (riemannRochAddLocalSubmodule k C (-D)).mkQ) ∧
      (Module.finrank k ((LSp (-D + X + Y)).map (riemannRochAddLocalSubmodule k C (-D)).mkQ) : ℤ) = g - 1 + D.deg := by
  have hb := PadicSections.V.CBaseT_base k F hF
  have h1 := hb.2.2.2.2.2.1
  have : FiniteDimensional k (LSp (-D + X + Y)) := (hg.1 _).1
  have : FiniteDimensional k (LSp (-D + X)) := (hg.1 _).1
  have : FiniteDimensional k (LSp (-D + Y)) := (hg.1 _).1
  have hm := finrank_map_add_finrank_inf_ker₅ (riemannRochAddLocalSubmodule k C (-D)).mkQ (LSp (-D + X + Y))
  rw [Submodule.ker_mkQ] at hm
  have hinf : LSp (-D + X + Y) ⊓ riemannRochAddLocalSubmodule k C (-D) = LSp (-D + X) ⊔ LSp (-D + Y) :=
    le_antisymm (inf_riemannRochAddLocalSubmodule_le_sup hX0 hY0 hX hY)
      (sup_le (LSp_left_le_inf_riemannRochAddLocalSubmodule hX0 hY0 hX) (LSp_right_le_inf_riemannRochAddLocalSubmodule hX0 hY0 hY))
  rw [hinf] at hm
  have hbot : LSp (-D + X) ⊓ LSp (-D + Y) = ⊥ := by
    rw [eq_bot_iff, ← LSp_eq_bot_of_deg_neg₂ hF (X := -D) (by rw [divisor_deg_neg₂]; omega)]
    exact LSp_inf_LSp_le_of_complementary_support hX hY
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (LSp (-D + X)) (LSp (-D + Y))
  rw [hbot, finrank_bot] at hs
  have hYd : 0 ≤ Y.deg := deg_nonneg_of_effective h1 hY0
  have hXd : 0 ≤ X.deg := deg_nonneg_of_effective h1 hX0
  have r1 := finrank_riemannRochSpace_of_large_deg hF hg (-D + X) (by rw [divisor_deg_add₂, divisor_deg_neg₂]; omega)
  have r2 := finrank_riemannRochSpace_of_large_deg hF hg (-D + Y) (by rw [divisor_deg_add₂, divisor_deg_neg₂]; omega)
  have r3 := finrank_riemannRochSpace_of_large_deg hF hg (-D + X + Y) (by rw [divisor_deg_add₂, divisor_deg_add₂, divisor_deg_neg₂]; omega)
  rw [divisor_deg_add₂, divisor_deg_neg₂] at r1 r2
  rw [divisor_deg_add₂, divisor_deg_add₂, divisor_deg_neg₂] at r3
  refine ⟨inferInstance, ?_⟩
  omega

open Classical in
theorem dualCohomologyDimension_holds : DualCohomologyDimension := by
  intro k F _ _ _ _ hF g hg C hCf hCn D hD
  have hb := PadicSections.V.CBaseT_base k F hF
  have h1 := hb.2.2.2.2.2.1
  have hg0 := nonneg_of_isGenus hF hg
  obtain ⟨P, hP⟩ := hCn
  obtain ⟨Q, hQ⟩ : ∃ Q : HPlace k F, Q ∉ C := by
    have := hb.2.2.2.2.1
    by_contra h
    push Not at h
    exact Set.infinite_univ (hCf.subset fun x _ => h x)
  set m : ℤ := 2 * g + D.deg with hmdef
  set X0 : HDiv k F := Finsupp.single P m with hX0
  set Y0 : HDiv k F := Finsupp.single Q m with hY0
  have hPQ : P ≠ Q := fun h => hQ (h ▸ hP)
  have hm0 : 0 ≤ m := by omega
  have hX0n : 0 ≤ X0 := Finsupp.le_def.2 fun V => by
    simp only [hX0, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]; split_ifs <;> omega
  have hY0n : 0 ≤ Y0 := Finsupp.le_def.2 fun V => by
    simp only [hY0, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]; split_ifs <;> omega
  have hX0s : ∀ V, V ∉ C → X0 V = 0 := fun V hV => by
    simp only [hX0, Finsupp.single_apply]; rw [if_neg]; rintro rfl; exact hV hP
  have hY0s : ∀ V, V ∈ C → Y0 V = 0 := fun V hV => by
    simp only [hY0, Finsupp.single_apply]; rw [if_neg]; rintro rfl; exact hQ hV
  have dX0 : X0.deg = m := deg_single_of_forall_deg_eq_one h1 P m
  have dY0 : Y0.deg = m := deg_single_of_forall_deg_eq_one h1 Q m
  obtain ⟨hfin0, hr0⟩ := finrank_map_dual_cohomology_eq_key hF hg hD hX0n hY0n hX0s hY0s (by omega) (by omega)
  have hall : ∀ f : F, (riemannRochAddLocalSubmodule k C (-D)).mkQ f ∈ (LSp (-D + X0 + Y0)).map (riemannRochAddLocalSubmodule k C (-D)).mkQ := by
    intro f
    obtain ⟨E, hE0, hfE⟩ : ∃ E : HDiv k F, 0 ≤ E ∧ f ∈ LSp (-D + E) := by
      by_cases hf0 : f = 0
      · exact ⟨0, le_rfl, hf0 ▸ Submodule.zero_mem _⟩
      obtain ⟨Df, hDf⟩ := hb.2.2.1 f hf0
      refine ⟨(D - Df) ⊔ 0, Finsupp.le_def.2 fun V => ?_, mem_LSp_iff_inL.2 fun V t ht => ?_⟩
      · simp [Finsupp.sup_apply]
      · rw [hDf V t ht]
        refine zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.le ?_
        simp [Finsupp.sup_apply]
        omega
    set X : HDiv k F := E.filter (· ∈ C) + X0 with hXd
    set Y : HDiv k F := E.filter (· ∉ C) + Y0 with hYd
    have hXn : 0 ≤ X := Finsupp.le_def.2 fun V => by
      have a := hE0 V; have b := hX0n V
      simp only [hXd, Finsupp.add_apply, Finsupp.filter_apply, Finsupp.coe_zero, Pi.zero_apply] at *
      split_ifs <;> omega
    have hYn : 0 ≤ Y := Finsupp.le_def.2 fun V => by
      have a := hE0 V; have b := hY0n V
      simp only [hYd, Finsupp.add_apply, Finsupp.filter_apply, Finsupp.coe_zero, Pi.zero_apply] at *
      split_ifs <;> omega
    have hXs : ∀ V, V ∉ C → X V = 0 := fun V hV => by
      simp only [hXd, Finsupp.add_apply, Finsupp.filter_apply, if_neg hV, hX0s V hV, add_zero]
    have hYs : ∀ V, V ∈ C → Y V = 0 := fun V hV => by
      simp only [hYd, Finsupp.add_apply, Finsupp.filter_apply, hV, not_true_eq_false, if_false,
        hY0s V hV, add_zero]
    have hXX0 : 0 ≤ E.filter (· ∈ C) := Finsupp.le_def.2 fun V => by
      have a := hE0 V
      simp only [Finsupp.filter_apply, Finsupp.coe_zero, Pi.zero_apply] at *; split_ifs <;> omega
    have hYY0 : 0 ≤ E.filter (· ∉ C) := Finsupp.le_def.2 fun V => by
      have a := hE0 V
      simp only [Finsupp.filter_apply, Finsupp.coe_zero, Pi.zero_apply] at *; split_ifs <;> omega
    have dX : m ≤ X.deg := by
      rw [hXd, divisor_deg_add₂, dX0]; have := deg_nonneg_of_effective h1 hXX0; omega
    have dY : m ≤ Y.deg := by
      rw [hYd, divisor_deg_add₂, dY0]; have := deg_nonneg_of_effective h1 hYY0; omega
    obtain ⟨hfin, hr⟩ := finrank_map_dual_cohomology_eq_key hF hg hD hXn hYn hXs hYs (by omega) (by omega)
    have hle0 : -D + X0 + Y0 ≤ -D + X + Y := Finsupp.le_def.2 fun V => by
      have a := hXX0 V; have b := hYY0 V
      simp only [hXd, hYd, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at *
      omega
    have hleE : -D + E ≤ -D + X + Y := Finsupp.le_def.2 fun V => by
      have a := hX0n V; have b := hY0n V
      simp only [hXd, hYd, Finsupp.add_apply, Finsupp.filter_apply, Finsupp.coe_zero,
        Pi.zero_apply] at *
      split_ifs <;> omega
    have heq : (LSp (-D + X0 + Y0)).map (riemannRochAddLocalSubmodule k C (-D)).mkQ = (LSp (-D + X + Y)).map (riemannRochAddLocalSubmodule k C (-D)).mkQ :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono (LSp_mono_divisor hle0)) (by omega)
    rw [heq]
    exact Submodule.mem_map_of_mem (LSp_mono_divisor hleE hfE)
  have htop : (LSp (-D + X0 + Y0)).map (riemannRochAddLocalSubmodule k C (-D)).mkQ = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
    exact hall f
  have e : ((LSp (-D + X0 + Y0)).map (riemannRochAddLocalSubmodule k C (-D)).mkQ) ≃ₗ[k] DualCohomologyQuotient k C D :=
    (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
  have := hfin0
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq]
  exact hr0

end G
end PadicSections
