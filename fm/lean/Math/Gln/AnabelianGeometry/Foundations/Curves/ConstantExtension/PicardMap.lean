import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Lemmas02
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.UniquePlace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections.G.ConstantExtensionPicardMap

open PadicSections.B

variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
  [Algebra K L] [Algebra F L]

omit [Algebra κ F] [Algebra κ K] [Algebra F L] in
theorem unif_eq {V : HPlace K L} {a b : L} (ha : IsUnif V a) (hb : IsUnif V b) :
    V.1.valuation a = V.1.valuation b :=
  le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)

omit [Algebra κ K] in
theorem val_one_of_unit {W : HPlace κ F} {W' : HPlace K L} (hW : W'.1.comap (algebraMap F L) = W.1)
    {u : F} (hu : W.1.valuation u = 1) : W'.1.valuation (algebraMap F L u) = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have h1 : u ∈ W.1 := (W.1.valuation_le_one_iff u).mp hu.le
  have h2 : u⁻¹ ∈ W.1 := (W.1.valuation_le_one_iff _).mp (by rw [map_inv₀, hu, inv_one])
  rw [← hW] at h1 h2
  have a1 := (W'.1.valuation_le_one_iff _).mpr h1
  have a2 := (W'.1.valuation_le_one_iff _).mpr h2
  rw [map_inv₀, map_inv₀] at a2
  have hne : W'.1.valuation (algebraMap F L u) ≠ 0 := by simpa using hu0
  exact le_antisymm a1 (by simpa using (inv_le_one₀ (zero_lt_iff.mpr hne)).mp a2)

omit [Algebra κ K] in
theorem val_of_over {W : HPlace κ F} {W' : HPlace K L} (hW : W'.1.comap (algebraMap F L) = W.1)
    {t : F} (ht : IsUnif W t) {f : F} (hf : f ≠ 0) {n : ℤ} (hn : W.1.valuation f = W.1.valuation t ^ n) :
    W'.1.valuation (algebraMap F L f) = W'.1.valuation (algebraMap F L t) ^ n := by
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero W ht (by rw [h, map_zero])
  have hu : W.1.valuation (f / t ^ n) = 1 := by
    rw [map_div₀, map_zpow₀, hn, div_self (zpow_ne_zero _ (Voc_unif_ne_zero W ht))]
  have e : f = t ^ n * (f / t ^ n) := by field_simp
  rw [e, map_mul, map_mul, val_one_of_unit hW hu, mul_one, map_zpow₀, map_zpow₀]

theorem val_of_none (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    {V : HPlace K L} (hV : ∀ W : HPlace κ F, V.1.comap (algebraMap F L) ≠ W.1) {f : F} (hf : f ≠ 0) :
    V.1.valuation (algebraMap F L f) = 1 := by
  have htop : V.1.comap (algebraMap F L) = ⊤ := by
    by_contra h
    refine hV ⟨V.1.comap (algebraMap F L), fun c => ?_, h⟩ rfl
    rw [ValuationSubring.mem_comap, hc]; exact V.2.1 _
  have h1 : f ∈ V.1.comap (algebraMap F L) := by rw [htop]; trivial
  have h2 : f⁻¹ ∈ V.1.comap (algebraMap F L) := by rw [htop]; trivial
  rw [ValuationSubring.mem_comap] at h1 h2
  have a1 := (V.1.valuation_le_one_iff _).mpr h1
  have a2 := (V.1.valuation_le_one_iff _).mpr h2
  rw [map_inv₀, map_inv₀] at a2
  have hne : V.1.valuation (algebraMap F L f) ≠ 0 := by simpa using hf
  exact le_antisymm a1 (by simpa using (inv_le_one₀ (zero_lt_iff.mpr hne)).mp a2)

section Map
variable [IsAlgClosed κ] (hF : IsFunField κ F) (hE : PadicSections.V.IsConstantFieldExtension κ F K L)
  (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))

noncomputable def psi (W : HPlace κ F) : HPlace K L :=
  (PadicSections.G.LocalCurveModels.constantExtension_xe_holds κ F K L inferInstance hF hE hc W).choose

theorem psi_spec (W : HPlace κ F) : (psi hF hE hc W).1.comap (algebraMap F L) = W.1 :=
  (PadicSections.G.LocalCurveModels.constantExtension_xe_holds κ F K L inferInstance hF hE hc W).choose_spec

theorem psi_eq {W : HPlace κ F} {W' : HPlace K L} (h : W'.1.comap (algebraMap F L) = W.1) :
    W' = psi hF hE hc W :=
  (PadicSections.G.LocalCurveModels.uniquePlaceOver_holds κ F K L inferInstance hF hE hc W).1 W' _ h (psi_spec hF hE hc W)

theorem psi_inj : Function.Injective (psi hF hE hc) := by
  intro W1 W2 h
  apply Subtype.ext
  rw [← psi_spec hF hE hc W1, ← psi_spec hF hE hc W2, h]

theorem psi_unif (W : HPlace κ F) {t : F} (ht : IsUnif W t) : IsUnif (psi hF hE hc W) (algebraMap F L t) :=
  (PadicSections.G.LocalCurveModels.uniquePlaceOver_holds κ F K L inferInstance hF hE hc W).2 _ (psi_spec hF hE hc W) t ht

theorem div_map {f : F} (hf : f ≠ 0) {D : HDiv κ F} (hD : IsDivOf κ F f D) :
    IsDivOf K L (algebraMap F L f) (Finsupp.mapDomain (psi hF hE hc) D) := by
  classical
  intro V t' ht'
  by_cases h : ∃ W, V = psi hF hE hc W
  · obtain ⟨W, rfl⟩ := h
    rw [Finsupp.mapDomain_apply_of_injective (psi_inj hF hE hc)]
    obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base κ F hF).2.1 W
    rw [val_of_over (psi_spec hF hE hc W) ht hf (hD W t ht), unif_eq (psi_unif hF hE hc W ht) ht']
  · have hV : V ∉ Set.range (psi hF hE hc) := fun ⟨W, hW⟩ => h ⟨W, hW.symm⟩
    rw [Finsupp.mapDomain_of_notMem_range _ _ hV, zpow_zero]
    refine val_of_none hc (fun W hW => h ⟨W, psi_eq hF hE hc hW⟩) hf

noncomputable def phi : Pic κ F →+ Pic K L :=
  QuotientAddGroup.map (Prin κ F) (Prin K L) (Finsupp.mapDomain.addMonoidHom (psi hF hE hc)) (by
    rintro D ⟨f, hf, hD⟩
    exact ⟨algebraMap F L f, by simpa using hf, div_map hF hE hc hf hD⟩)

theorem phi_mk (D : HDiv κ F) :
    phi hF hE hc (QuotientAddGroup.mk D) = QuotientAddGroup.mk (Finsupp.mapDomain (psi hF hE hc) D) := rfl

end Map

end PadicSections.G.ConstantExtensionPicardMap
