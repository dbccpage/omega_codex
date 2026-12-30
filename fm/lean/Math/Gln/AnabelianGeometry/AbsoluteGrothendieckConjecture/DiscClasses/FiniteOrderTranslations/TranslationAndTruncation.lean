import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.FiniteOrderTranslations.TruncationIdeals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.FiniteOrderTranslations.QuotientCharacters

namespace AbsoluteGrothendieck.DiscClassDeformation.FiniteOrderTranslations
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

theorem exists_translation_of_addChar (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (S : Sys β r Ξ)
    (hex : ∀ a : Fin (m + 1) → Fin h → ℤ_[p], (∀ i, r i * ‖β i (a i)‖ < expConvergenceRadius p) → IsRestricted r (br β a))
    (huq : ∀ g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC, (∀ a ∈ Fintype.piFinset Ξ, IsRestricted r (g a)) →
        ∑ a ∈ Fintype.piFinset Ξ, br β a * g a = 0 → ∀ a ∈ Fintype.piFinset Ξ, g a = 0)
    (χ : AddChar (Fin (m + 1) → Fin h → ℤ_[p]) CC)
    (hχ : ∀ a, (∀ i, r i * ‖β i (a i)‖ < expConvergenceRadius p) → χ a = 1) : ∃ τ, isCharacterTranslation β r χ τ := by
  classical
  let Φ : ((Fin (m + 1) → Fin h → ℤ_[p]) → CC) → (Fintype.piFinset Ξ → restrictedSeriesSubmodule CC r) →ₗ[CC] PS m CC := fun c =>
    { toFun := fun u => ∑ q : Fintype.piFinset Ξ, ex (fun i => β i (q.1 i)) * (C (c q) * (u q : PS m CC))
      map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [Finset.smul_sum] }
  have hΦ : LinearMap.ker (Φ 1) = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun u hu => funext fun q => Subtype.ext ?_
    have := huq (fun q => if hq : q ∈ Fintype.piFinset Ξ then (u ⟨q, hq⟩ : PS m CC) else 0)
      (fun q hq => by simp only [dif_pos hq]; exact (u ⟨q, hq⟩).2)
      (by rw [← Finset.sum_coe_sort]; refine Eq.trans ?_ hu; simp [Φ]) q.1 q.2
    simpa using this
  obtain ⟨Ψ, hΨ⟩ := (Φ 1).exists_leftInverse_of_injective hΦ
  refine ⟨Φ χ ∘ₗ Ψ, fun a g hg => ?_⟩
  choose π hπ _ using S
  have hπ2 : ∀ i a, r i * ‖β i (a - π i a)‖ < expConvergenceRadius p := fun i a => by
    rw [thickLeaf_beta_sub hβ]; exact (hπ i a).2
  have hmem : (fun i => π i (a i)) ∈ Fintype.piFinset Ξ := Fintype.mem_piFinset.mpr fun i => (hπ i (a i)).1
  have hw : ex (fun i => β i (a i - π i (a i))) * g ∈ restrictedSeriesSubmodule CC r := isRestricted.mul r
    (hex (fun i => a i - π i (a i)) fun i => hπ2 i (a i)) hg
  have e : ∀ c, Φ c (Pi.single ⟨_, hmem⟩ ⟨_, hw⟩) =
      ex (fun i => β i (a i)) * (C (c fun i => π i (a i)) * g) := fun c => by
    show ∑ q : Fintype.piFinset Ξ, _ = _
    rw [Finset.sum_eq_single ⟨_, hmem⟩ (fun q _ hq => by simp [hq]) (fun hq => absurd (Finset.mem_univ _) hq),
      Pi.single_eq_same, show (fun i => β i (a i)) = (fun i => β i (π i (a i))) + fun i => β i (a i - π i (a i)) from
        funext fun i => by simp [thickLeaf_beta_sub hβ], ← expSeries_mul_expSeries]
    ring
  have e1 := e 1
  rw [Pi.one_apply, map_one, one_mul] at e1
  have e2 := LinearMap.congr_fun hΨ (Pi.single ⟨_, hmem⟩ ⟨_, hw⟩)
  rw [LinearMap.comp_apply, LinearMap.id_apply] at e2
  have e3 : χ a = χ fun i => π i (a i) := by
    rw [show a = (fun i => π i (a i)) + (a - fun i => π i (a i)) by simp, AddChar.map_add_eq_mul,
      hχ (a - fun i => π i (a i)) fun i => hπ2 i (a i)]
    simp
  rw [LinearMap.comp_apply, ← e1, e2, e, e3]

abbrev firstBracket (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (c : Fin h → ℤ_[p]) : PS m CC := br β (Pi.single 0 c)

theorem bracket_add_eq_mul (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (a b : Fin (m + 1) → Fin h → ℤ_[p]) :
    br β (a + b) = br β a * br β b := by
  rw [expSeries_mul_expSeries]; exact congrArg ex (funext fun i => hβ i _ _)

theorem firstBracket_add (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (a b : Fin h → ℤ_[p]) :
    firstBracket β (a + b) = firstBracket β a * firstBracket β b := by
  rw [← bracket_add_eq_mul hβ, ← Pi.single_add]

theorem firstBracket_neg_mul_self (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (a : Fin h → ℤ_[p]) :
    firstBracket β (-a) * firstBracket β a = 1 := by
  rw [← firstBracket_add hβ, neg_add_cancel, ← expSeries_zero_eq_one]
  exact congrArg ex (funext fun i => by simp [additiveForm_apply_zero hβ])

theorem coeff_firstBracket_eq_zero (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (c : Fin h → ℤ_[p]) (I : Fin (m + 1) →₀ ℕ)
    (hI : dg I ≠ 0) : coeff I (firstBracket β c) = 0 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hI
  rw [coeff_expSeries]
  refine Finset.prod_eq_zero (Finset.mem_univ j.succ) ?_
  simp [Fin.succ_ne_zero, additiveForm_apply_zero hβ, hj]

theorem transverseDegreeTruncation_bracket_mul (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (i : ℕ) (a : Fin (m + 1) → Fin h → ℤ_[p])
    {g : PS m CC} (hg : IsRestricted r g) : ∃ k, IsRestricted r k ∧
      ∀ c : CC, transverseDegreeTruncation i (br β a * (C c * g)) = firstBracket β (a 0) * (C c * k) := by
  set u : PS m CC := br β (a - Pi.single 0 (a 0)) with hu
  have e : br β a = firstBracket β (a 0) * u := by rw [hu, ← bracket_add_eq_mul hβ, add_sub_cancel]
  have h1 : IsRestricted r (transverseDegreeTruncation i u) := isRestricted_of_bounded_support 1 i fun I hI => by
    rw [transverseDegreeTruncation, coeff_termsWithExponentsIn] at hI
    split_ifs at hI with h2
    · refine ⟨h2, ?_⟩
      by_contra h3
      refine hI ?_
      rw [hu, coeff_expSeries]
      refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
      simp [additiveForm_apply_zero hβ, show I 0 ≠ 0 by omega]
    · exact absurd rfl hI
  refine ⟨transverseDegreeTruncation i (transverseDegreeTruncation i u * g), isRestricted_termsWithExponentsIn _ (isRestricted.mul r h1 hg), fun c => ?_⟩
  have hC : ∀ I : Fin (m + 1) →₀ ℕ, dg I ≠ 0 → coeff I (C c : PS m CC) = 0 := fun I hI => by
    classical
    rw [coeff_C, if_neg]; rintro rfl; exact hI (by simp [dg])
  rw [e, mul_assoc, transverseDegreeTruncation_mul i (coeff_firstBracket_eq_zero hβ _), mul_left_comm u, transverseDegreeTruncation_mul i hC,
    transverseDegreeTruncation_congr (f := u * g) (g := transverseDegreeTruncation i u * g) fun N => by
      rw [← sub_mul, mul_comm]; exact memTruncationIdeal_mul_left g (memTruncationIdeal_sub_transverseDegreeTruncation N i u)]

theorem transverseDegreeTruncation_holomorphic_translation_comm (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (i : ℕ) {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r) :
    (∃ (T : Finset (Fin (m + 1) → Fin h → ℤ_[p])) (k : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC),
      (∀ a ∈ T, IsRestricted r (k a)) ∧ transverseDegreeTruncation i f = ∑ a ∈ T, firstBracket β (a 0) * k a) ∧
    ∀ (ψ : AddChar (Fin h → ℤ_[p]) CC) (τ : PS m CC →ₗ[CC] PS m CC), isCharacterTranslation β r (coordinateAddChar 0 ψ) τ →
      τ (transverseDegreeTruncation i f) = transverseDegreeTruncation i (τ f) := by
  obtain ⟨K, T, g, rfl, hg⟩ := hf
  have H := fun a (ha : a ∈ T) => transverseDegreeTruncation_bracket_mul hβ i a (hg a ha).1
  choose! k hk hk' using H
  have e : transverseDegreeTruncation i (∑ a ∈ T, ex (fun i => β i (a i)) * g a) = ∑ a ∈ T, firstBracket β (a 0) * k a := by
    rw [transverseDegreeTruncation_sum]; exact Finset.sum_congr rfl fun a ha => by simpa using hk' a ha 1
  refine ⟨⟨T, k, hk, e⟩, fun ψ τ hτ => ?_⟩
  rw [e, characterTranslation_sum hτ T (fun a => a) g fun a ha => (hg a ha).1, transverseDegreeTruncation_sum,
    characterTranslation_sum hτ T (fun a => Pi.single 0 (a 0)) k hk]
  exact Finset.sum_congr rfl fun a ha => by rw [hk' a ha]; simp [coordinateAddChar_apply]
end
end AbsoluteGrothendieck.DiscClassDeformation.FiniteOrderTranslations
