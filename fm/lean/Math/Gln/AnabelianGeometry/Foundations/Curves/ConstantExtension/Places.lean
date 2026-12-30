import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.IntegralApproximation
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Genus
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.ScalingByFunction
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.LowCoefficients
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.DegreeBound
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {X : Ce ka K}

theorem cx1_placeAbove_below (hX : X.IsValidConstantExtension) : FunctionFieldLFunctionRoots₂.Cx1 ka K X.kb X.L X.n fun V => (existsUnique_place_below hX V).choose := by
  refine ⟨card_constants_eq_card_pow hX, hX.2.2.1, fun a => (hX.2.2.2.2.1 a).symm, eq_top_iff.2 fun a _ => ?_,
    fun V => (existsUnique_place_below hX V).choose_spec.1.symm⟩
  have h := mem_span_range_algebraMap hX a
  induction h using Submodule.span_induction with
  | mem a h => exact Subfield.subset_closure (Or.inl h)
  | zero => exact zero_mem _
  | add a b _ _ h h' => exact add_mem (h trivial) (h' trivial)
  | smul c a _ h => rw [Algebra.smul_def]; exact mul_mem (Subfield.subset_closure (Or.inr ⟨c, rfl⟩)) (h trivial)

theorem exists_pullback_deg_eq_and_span (hX : X.IsValidConstantExtension) (D : B.HDiv ka K) :
    ∃ D', IsPullbackDivisor X D D' ∧ D'.deg = D.deg ∧ B.LSp D' = Submodule.span X.kb (algebraMap K X.L '' (B.LSp D : Set K)) := by
  have := constantExtension_finite_base hX
  have hC := cx1_placeAbove_below hX
  obtain ⟨E, hE, hd⟩ := FunctionFieldLFunctionRoots₂.conormExistsSameDegree_holds ka K X.kb X.L X.n _ hX.2.1 hC (one_le_extensionDegree hX) D
  choose t ht using (FunctionFieldLFunctionRoots.base_holds _ _ hX.2.1).1
  have h0 : ∀ V, t V ≠ 0 := fun V h => B.Voc_unif_ne_zero V (ht V) (by rw [h, map_zero])
  refine ⟨E, fun x V h => ?_, hd, le_antisymm (FunctionFieldLFunctionRoots₂.conormSectionsSpanned_holds ka K X.kb X.L X.n _ hX.2.1 hC (one_le_extensionDegree hX) D E hE)
    (FunctionFieldLFunctionRoots₂.span_image_riemannRochSpace_le hC.2.2.1 _ hC.2.2.2.2 (fun V => Units.mk0 _ (h0 V)) ht
      (fun V => isUnif_algebraMap_of_over hX (existsUnique_place_below hX V).choose_spec.1 _ (ht _)) D E hE)⟩
  rw [hE, ← (existsUnique_place_below hX V).choose_spec.2 x h]

theorem divisor_pullback_of_constantExtension : E0 → E1 := fun _ ka K _ _ _ X _ _ _ _ hX _ => by
  refine ⟨exists_pullback_deg_eq_and_span hX, fun g K0 om hW => ?_⟩
  have := constantExtension_finite_base hX
  have := hX.1
  have hC := cx1_placeAbove_below hX
  have hB := FunctionFieldLFunctionRoots.base_holds _ _ hX.2.1
  have hB' := FunctionFieldLFunctionRoots.base_holds _ _ hX.2.2.1
  obtain ⟨K1, hP, hd, hL⟩ := exists_pullback_deg_eq_and_span hX K0
  have := hB.2.1 K0
  have hr := (FunctionFieldLFunctionRoots₂.finrank_riemannRochSpace_conorm_eq hC.2.2.1 (linearIndependent_algebraMap_constant_extension hX) K0 K1 hL).2
  have hg := FunctionFieldLFunctionRoots₂.constantExtension_genus_holds ka K X.kb X.L X.n _ g hX.2.1 hC (one_le_extensionDegree hX) hW.1
  obtain ⟨g', K', om', hW'⟩ := FunctionFieldLFunctionRoots.weilDifferentialExists_holds FunctionFieldLFunctionRoots.base_holds X.kb X.L hX.2.2.1
  obtain rfl : g = g' := by
    obtain ⟨D, hD⟩ := hg.2
    obtain ⟨D', hD'⟩ := hW'.1.2
    have := (hg.1 D').2
    have := (hW'.1.1 D).2
    omega
  have h1 := hW.2.2.2.2.2.2.2 K0
  rw [sub_self, hB.2.2.2.1] at h1
  have h2 := hW'.2.2.2.2.2.2.2 K1
  have h3 : B.LSp (K' - K1) ≠ ⊥ := fun h => by
    rw [h, finrank_bot, hr, hd] at h2
    omega
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  obtain ⟨E, hE⟩ := hB'.2.2.2.2.1 f hf0
  have h4 : 0 ≤ K' + E - K1 := fun V => by
    obtain ⟨t, ht⟩ := hB'.1 V
    have h := PadicSections.K.inL_of_mem_LSp hf V t ht
    rw [hE V t ht, zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1] at h
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h ⊢
    omega
  have hW2 := FunctionFieldLFunctionRoots₂.wDat_comp_lsmul_of_isDivOf hX.2.2.1 hW' hf0 hE
  have h5 : (K' + E - K1).deg = 0 := by
    have h := (B.degHom X.kb X.L).map_sub (K' + E) K1
    change B.HDiv.deg _ = B.HDiv.deg _ - B.HDiv.deg _ at h
    rw [h, hW2.2.1, hd, hW.2.1, sub_self]
  have h6 := sub_eq_zero.1 (FunctionFieldLFunctionRoots.divisor_eq_zero_of_nonneg_of_deg_eq_zero₃ (fun v => (hB'.2.2.2.2.2.2.1 v).1) h4 h5)
  exact ⟨K1, _, hP, h6 ▸ hW2⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
