import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.Statement
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem divisor_div₂ {k L : Type} [Field k] [Field L] [Algebra k L] {a c : L} {D E : HDiv k L}
    (ha : IsPrincipalDivisorOf a D) (hc : IsPrincipalDivisorOf c E) : IsPrincipalDivisorOf (a / c) (D - E) := by
  refine ⟨div_ne_zero ha.1 hc.1, fun V t ht => ?_⟩
  rw [map_div₀, ha.2 V t ht, hc.2 V t ht, Finsupp.sub_apply, zpow_sub₀ (PadicSections.B.Voc_unif_ne_zero V ht)]

theorem hasDivisibleDivisor_div {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {p : ℕ} {f f' : F}
    (hf : HasDivisibleDivisor₂ Ω p f) (hf' : HasDivisibleDivisor₂ Ω p f') : HasDivisibleDivisor₂ Ω p (f / f') := by
  obtain ⟨E, hE⟩ := hf
  obtain ⟨E', hE'⟩ := hf'
  refine ⟨E - E', ?_⟩
  rw [smul_sub]
  exact divisor_div₂ hE hE'

theorem exists_fibre_card_le_mul {α β : Type} [DecidableEq α] [DecidableEq β] (R : Finset α) (σ : α → β) (N : ℕ)
    (hN : (R.image σ).card ≤ N) : ∃ T ⊆ R, (∀ f ∈ T, ∀ f' ∈ T, σ f = σ f') ∧ R.card ≤ N * T.card := by
  rcases R.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp, by simp⟩
  obtain ⟨y, -, hmax⟩ := Finset.exists_max_image (R.image σ) (fun y => (R.filter fun f => σ f = y).card) (hne.image σ)
  refine ⟨R.filter fun f => σ f = y, Finset.filter_subset _ _, ?_, ?_⟩
  · intro f hf f' hf'
    rw [(Finset.mem_filter.1 hf).2, (Finset.mem_filter.1 hf').2]
  · calc R.card = ∑ y' ∈ R.image σ, (R.filter fun f => σ f = y').card := Finset.card_eq_sum_card_image σ R
      _ ≤ ∑ _y' ∈ R.image σ, (R.filter fun f => σ f = y).card := Finset.sum_le_sum fun y' hy' => hmax y' hy'
      _ = (R.image σ).card * (R.filter fun f => σ f = y).card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N * (R.filter fun f => σ f = y).card := Nat.mul_le_mul_right _ hN

theorem powerInequivalent_image_div {F : Type} [Field F] (p : ℕ) (R T : Finset F) (hR : PowerInequivalent p R) (hT : T ⊆ R)
    (f0 : F) (h0 : f0 ≠ 0) : PowerInequivalent p (T.image (· / f0)) ∧ (T.image (· / f0)).card = T.card := by
  have hinj : Function.Injective (· / f0 : F → F) := fun a c h => (div_left_inj' h0).1 h
  refine ⟨?_, Finset.card_image_of_injective _ hinj⟩
  intro g hg g' hg' hpe
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
  obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 hg'
  obtain ⟨x, hx0, hx⟩ := hpe
  rw [div_mul_eq_mul_div, div_left_inj' h0] at hx
  rw [hR f (hT hf) f' (hT hf') ⟨x, hx0, hx⟩]

section R
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem valuation_eq_one_of_red_ne_zero₂ (i : Fin M.n) (a : F) (h : M.red i a ≠ 0) : (M.V i).valuation a = 1 := by
  have := (M.rd i).2.1
  unfold GaussModel.red at h
  split_ifs at h with ha
  · have hu : IsUnit (⟨a, ha⟩ : M.V i) := isUnit_of_map_unit (M.R i) _ (isUnit_iff_ne_zero.2 h)
    exact (ValuationSubring.valuation_eq_one_iff _ _).1 hu
  · exact absurd rfl h

theorem red_ne_zero_of_valuation_eq_one₂ (i : Fin M.n) (a : F) (h : (M.V i).valuation a = 1) : M.red i a ≠ 0 := by
  have ha : a ∈ M.V i := (ValuationSubring.valuation_le_one_iff _ _).1 h.le
  have hu : IsUnit (⟨a, ha⟩ : M.V i) := (ValuationSubring.valuation_eq_one_iff _ _).2 h
  unfold GaussModel.red
  rw [dif_pos ha]
  exact (hu.map (M.R i)).ne_zero

theorem gaussModel_red_mul₂ (i : Fin M.n) (a c : F) (ha : a ∈ M.V i) (hc : c ∈ M.V i) :
    M.red i (a * c) = M.red i a * M.red i c := by
  unfold GaussModel.red
  rw [dif_pos (mul_mem ha hc), dif_pos ha, dif_pos hc, ← map_mul]
  rfl

end R
end PadicSections.G.LocalCurveModels
