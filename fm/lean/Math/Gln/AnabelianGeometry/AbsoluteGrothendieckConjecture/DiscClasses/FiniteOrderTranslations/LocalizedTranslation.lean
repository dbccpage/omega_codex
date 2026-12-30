import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.FiniteOrderTranslations.FourierInversion

namespace AbsoluteGrothendieck.DiscClassDeformation.FiniteOrderTranslations
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  {χ : AddChar (Fin (m + 1) → Fin h → ℤ_[p]) CC} {τ : PS m CC →ₗ[CC] PS m CC}

open Classical in
def localizedTranslation (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (τ : PS m CC →ₗ[CC] PS m CC)
    (x : LeafSeriesFractionField m CC) : LeafSeriesFractionField m CC :=
  if H : ∃ u : ℕ × PS m CC, u.2 ∈ HolomorphicFunctions β r ∧ x * sK m CC ^ u.1 = ik u.2 then
    ik (τ H.choose.2) / sK m CC ^ H.choose.1 else 0

omit [IsUltrametricDist CC] [CharZero CC] in
theorem memLocalizationAwayS_iff_exists_mul_s_pow (hR : Rg β r) {x : LeafSeriesFractionField m CC} :
    MemLocalizationAwayS β r x ↔ ∃ (B : ℕ) (f : PS m CC), f ∈ HolomorphicFunctions β r ∧ x * sK m CC ^ B = ik f := by
  constructor
  · rintro ⟨K, B, f, e, hf⟩; exact ⟨B, f, ⟨_, hf⟩, e⟩
  · rintro ⟨B, f, ⟨K, hf⟩, e⟩
    exact ⟨K / r 0 ^ B, B, f, e, by rwa [div_mul_cancel₀ _ (pow_pos (hR.gen 0).1 B).ne']⟩

omit [IsUltrametricDist CC] [CharZero CC] in
theorem radii_nonneg_of_additiveBoundedGenericRadii (hR : Rg β r) : ∀ i, 0 ≤ r i := fun i => (hR.gen i).1.le

omit [CharZero CC] in
theorem X_pow_mul_mem_holomorphic (hR : Rg β r) (k : ℕ) {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r) : X 0 ^ k * f ∈ HolomorphicFunctions β r :=
  hf.elim fun _ hK => ⟨_, HLe_X_pow_mul (radii_nonneg_of_additiveBoundedGenericRadii hR) 0 k hK⟩

theorem add_mem_holomorphic₂ (hR : Rg β r) {f g : PS m CC} (hf : f ∈ HolomorphicFunctions β r) (hg : g ∈ HolomorphicFunctions β r) : f + g ∈ HolomorphicFunctions β r :=
  (thickLeafHolomorphicSubring β r (radii_nonneg_of_additiveBoundedGenericRadii hR) hR.add).add_mem hf hg

theorem sub_mem_holomorphic₂ (hR : Rg β r) {f g : PS m CC} (hf : f ∈ HolomorphicFunctions β r) (hg : g ∈ HolomorphicFunctions β r) : f - g ∈ HolomorphicFunctions β r :=
  (thickLeafHolomorphicSubring β r (radii_nonneg_of_additiveBoundedGenericRadii hR) hR.add).sub_mem hf hg

theorem translation_X_pow_mul (hR : Rg β r) (hτ : isCharacterTranslation β r χ τ) (k : ℕ) {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r) :
    τ (X 0 ^ k * f) = X 0 ^ k * τ f := by
  have h1 := Le_X_pow (CC := CC) (radii_nonneg_of_additiveBoundedGenericRadii hR) 0 k
  rw [characterTranslation_mul hτ hR.add ⟨_, HLe_of_Le (additiveForm_apply_zero hR.add) h1⟩ hf, Tr_restr hτ (additiveForm_apply_zero hR.add) h1.1]

theorem translation_mem_holomorphic (hR : Rg β r) (hτ : isCharacterTranslation β r χ τ) {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r) : τ f ∈ HolomorphicFunctions β r := by
  obtain ⟨K, T, g, rfl, hg⟩ := hf
  rw [characterTranslation_sum hτ T (fun a => a) g fun a ha => (hg a ha).1]
  exact (thickLeafHolomorphicSubring β r (radii_nonneg_of_additiveBoundedGenericRadii hR) hR.add).sum_mem fun a ha =>
    ⟨_, HLe_ex a (gaussLe_mul (radii_nonneg_of_additiveBoundedGenericRadii hR) (gaussLe_C _) (hg a ha))⟩

omit [IsUltrametricDist CC] [CharZero CC] in
theorem toFractionField_X_pow_mul (k : ℕ) (f : PS m CC) : ik (X 0 ^ k * f) = sK m CC ^ k * ik f := by
  rw [map_mul, map_pow, fractionCoord_eq_algebraMap_X]

theorem localizedTranslation_mul_s_pow (hR : Rg β r) (hτ : isCharacterTranslation β r χ τ) {x : LeafSeriesFractionField m CC} {B : ℕ} {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r)
    (e : x * sK m CC ^ B = ik f) : localizedTranslation β r τ x * sK m CC ^ B = ik (τ f) := by
  have H : ∃ u : ℕ × PS m CC, u.2 ∈ HolomorphicFunctions β r ∧ x * sK m CC ^ u.1 = ik u.2 := ⟨(B, f), hf, e⟩
  rw [localizedTranslation, dif_pos H]
  obtain ⟨h1, h2⟩ := H.choose_spec
  generalize H.choose = u at h1 h2
  have e1 : X 0 ^ B * u.2 = X 0 ^ u.1 * f := toFraction_injective₂ (by rw [toFractionField_X_pow_mul, toFractionField_X_pow_mul, ← e, ← h2]; ring)
  have e2 := congrArg (fun z => (ik (τ z) : LeafSeriesFractionField m CC)) e1
  simp only [translation_X_pow_mul hR hτ _ hf, translation_X_pow_mul hR hτ _ h1, toFractionField_X_pow_mul] at e2
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ fractionCoord_ne_zero)]
  linear_combination e2

theorem localizedTranslation_powerSeries (hR : Rg β r) (hτ : isCharacterTranslation β r χ τ) {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r) :
    localizedTranslation β r τ (ik f) = ik (τ f) := by
  simpa using localizedTranslation_mul_s_pow hR hτ (x := ik f) (B := 0) hf (by simp)

theorem localizedTranslation_add (hR : Rg β r) (hτ : isCharacterTranslation β r χ τ) {x y : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) (hy : MemLocalizationAwayS β r y) :
    localizedTranslation β r τ (x + y) = localizedTranslation β r τ x + localizedTranslation β r τ y := by
  obtain ⟨A, f, hf, e⟩ := (memLocalizationAwayS_iff_exists_mul_s_pow hR).mp hx
  obtain ⟨B, g, hg, e'⟩ := (memLocalizationAwayS_iff_exists_mul_s_pow hR).mp hy
  have h1 := localizedTranslation_mul_s_pow hR hτ (x := x + y) (B := A + B) (add_mem_holomorphic₂ hR (X_pow_mul_mem_holomorphic hR B hf) (X_pow_mul_mem_holomorphic hR A hg))
    (by rw [map_add, toFractionField_X_pow_mul, toFractionField_X_pow_mul, ← e, ← e']; ring)
  rw [map_add, translation_X_pow_mul hR hτ _ hf, translation_X_pow_mul hR hτ _ hg, map_add, toFractionField_X_pow_mul, toFractionField_X_pow_mul, ← localizedTranslation_mul_s_pow hR hτ hf e,
    ← localizedTranslation_mul_s_pow hR hτ hg e'] at h1
  exact mul_right_cancel₀ (pow_ne_zero (A + B) fractionCoord_ne_zero) (by rw [h1]; ring)

theorem localizedTranslation_mul (hR : Rg β r) (hτ : isCharacterTranslation β r χ τ) {x y : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) (hy : MemLocalizationAwayS β r y) :
    localizedTranslation β r τ (x * y) = localizedTranslation β r τ x * localizedTranslation β r τ y := by
  obtain ⟨A, f, hf, e⟩ := (memLocalizationAwayS_iff_exists_mul_s_pow hR).mp hx
  obtain ⟨B, g, hg, e'⟩ := (memLocalizationAwayS_iff_exists_mul_s_pow hR).mp hy
  have h1 := localizedTranslation_mul_s_pow hR hτ (x := x * y) (B := A + B) (f := f * g)
    ((thickLeafHolomorphicSubring β r (radii_nonneg_of_additiveBoundedGenericRadii hR) hR.add).mul_mem hf hg) (by rw [map_mul, ← e, ← e']; ring)
  rw [characterTranslation_mul hτ hR.add hf hg, map_mul, ← localizedTranslation_mul_s_pow hR hτ hf e, ← localizedTranslation_mul_s_pow hR hτ hg e'] at h1
  exact mul_right_cancel₀ (pow_ne_zero (A + B) fractionCoord_ne_zero) (by rw [h1]; ring)

omit [IsUltrametricDist CC] [CharZero CC] in
theorem euler_mul_s_pow₂ (w : Fin (m + 1) → ℤ) {x : LeafSeriesFractionField m CC} {B : ℕ} {f : PS m CC} (e : x * sK m CC ^ B = ik f) :
    EulerDerivationFractionField w x * sK m CC ^ B = ik (WeightedEulerOperator w f - ((B * w 0 : ℤ) : CC) • f) := by
  have h1 : ∀ n : ℕ, EulerDerivationFractionField w (sK m CC ^ n) = ((n * w 0 : ℤ) : LeafSeriesFractionField m CC) * sK m CC ^ n := fun n => by
    induction n with
    | zero => simp [fractionEuler_one]
    | succ n ih =>
      rw [pow_succ, fractionEuler_mul, ih, fractionCoord_eq_algebraMap_X, fractionEuler_toFraction, seriesEuler_X, map_mul, map_intCast]; push_cast; ring
  have h2 := congrArg (EulerDerivationFractionField w) e
  rw [fractionEuler_mul, h1, fractionEuler_toFraction] at h2
  rw [map_sub, smul_eq_C_mul, map_mul, map_intCast, map_intCast, ← h2, ← e]; ring

theorem euler_mem_holomorphic₂ (hR : Rg β r) (w : Fin (m + 1) → ℤ) {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r) : WeightedEulerOperator w f ∈ HolomorphicFunctions β r := by
  obtain ⟨C0, hC⟩ := hR.bdd
  obtain ⟨K, hK⟩ := hf
  refine ⟨_, hle_seriesEuler_max_mul (radii_nonneg_of_additiveBoundedGenericRadii hR) w (B := |C0| * ∑ j, r j) (fun i a => ?_) hK⟩
  refine mul_le_mul ?_ (Finset.single_le_sum (fun j _ => radii_nonneg_of_additiveBoundedGenericRadii hR j) (Finset.mem_univ i)) (radii_nonneg_of_additiveBoundedGenericRadii hR i)
    (abs_nonneg _)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one CC _)).trans
    ((hC i a).trans (le_abs_self _))

theorem localizedTranslation_euler (hR : Rg β r) (hτ : isCharacterTranslation β r χ τ) (w : Fin (m + 1) → ℤ) {x : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) :
    localizedTranslation β r τ (EulerDerivationFractionField w x) = EulerDerivationFractionField w (localizedTranslation β r τ x) := by
  obtain ⟨A, f, hf, e⟩ := (memLocalizationAwayS_iff_exists_mul_s_pow hR).mp hx
  have h0 : ∀ c : CC, c • f ∈ HolomorphicFunctions β r := fun c => by
    rw [smul_eq_C_mul]; exact hf.elim fun _ hK => ⟨_, HLe_C_mul (radii_nonneg_of_additiveBoundedGenericRadii hR) c hK⟩
  have h1 := localizedTranslation_mul_s_pow hR hτ (sub_mem_holomorphic₂ hR (euler_mem_holomorphic₂ hR w hf) (h0 _)) (euler_mul_s_pow₂ w e)
  rw [map_sub, map_smul, ← seriesEuler_translation_comm hτ (radii_nonneg_of_additiveBoundedGenericRadii hR) w hf, ← euler_mul_s_pow₂ w (localizedTranslation_mul_s_pow hR hτ hf e)] at h1
  exact mul_right_cancel₀ (pow_ne_zero A fractionCoord_ne_zero) h1
end
end AbsoluteGrothendieck.DiscClassDeformation.FiniteOrderTranslations
