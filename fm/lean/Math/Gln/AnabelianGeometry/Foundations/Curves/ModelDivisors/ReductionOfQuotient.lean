import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelDivisors.OrdersAtBadPlaces
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac)

section D
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
variable {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem model_red_mul {i : Fin M.n} {a c : F} (ha : a ∈ M.V i) (hc : c ∈ M.V i) :
    M.red i (a * c) = M.red i a * M.red i c := by
  unfold GaussModel.red
  rw [dif_pos (mul_mem ha hc), dif_pos ha, dif_pos hc, ← map_mul]
  rfl

theorem mem_and_red_mul_red_inv_of_valuation_eq_one {i : Fin M.n} {u : F} (hu : (M.V i).valuation u = 1) :
    u ∈ M.V i ∧ u⁻¹ ∈ M.V i ∧ M.red i u * M.red i u⁻¹ = 1 := by
  have hu0 : u ≠ 0 := by
    intro h; rw [h, map_zero] at hu; exact zero_ne_one hu
  have h1 : u ∈ M.V i := ((M.V i).valuation_le_one_iff u).1 hu.le
  have h2 : u⁻¹ ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])
  refine ⟨h1, h2, ?_⟩
  rw [← model_red_mul M h1 h2, mul_inv_cancel₀ hu0]
  unfold GaussModel.red
  rw [dif_pos (one_mem _)]
  change M.R i 1 = 1
  exact map_one _

theorem exists_divisor_red_quotient_zero_at_fixed (hM1 : M1) (hBase : PadicSections.V.CurveBasicProperties.{0}) (s : ConstantPreservingAut₃ Ω F)
    (he : PreservesIntegralConstants b M.t s.σ) {h0 : F} (hh0 : h0 ≠ 0) (i : Fin M.n) :
    ∃ (c : Ω) (E' : HDiv κ (M.Fb i)), IsPrincipalDivisorOf (M.red i (algebraMap Ω F c * (s.σ h0 / h0))) E' ∧
      ((∀ z, z ∈ M.V i ↔ s.σ.symm z ∈ M.V i) → ∀ W : HPlace κ (M.Fb i),
        (∀ x, M.red i (s.σ x) ∈ W.1 ↔ M.red i x ∈ W.1) → E' W = 0) := by
  have : IsAlgClosed κ := b.ok.1.2.1
  have hff : IsFunField κ (M.Fb i) := (M.rd i).1
  have hB := hBase κ (M.Fb i) hff
  have hsc := (hM1 l Ω κ F b M M.t (Or.inl rfl)).2.1 i
  by_cases hfix : ∀ z, z ∈ M.V i ↔ s.σ.symm z ∈ M.V i
  · obtain ⟨c0, hc0⟩ := hsc h0 hh0
    obtain ⟨c0', hc0', -⟩ := he.1 c0
    have hc00 : c0 ≠ 0 := by
      rintro rfl; rw [map_zero, zero_mul, map_zero] at hc0; exact zero_ne_one hc0
    have hac0 : algebraMap Ω F c0 ≠ 0 := by
      rw [_root_.Ne, map_eq_zero_iff _ (algebraMap Ω F).injective]; exact hc00
    set u := algebraMap Ω F c0 * h0 with hu
    obtain ⟨hu1, hu2, hu3⟩ := mem_and_red_mul_red_inv_of_valuation_eq_one M hc0
    have hsu : s.σ u ∈ M.V i := (hfix _).2 (by simpa using hu1)
    have hkey : algebraMap Ω F (c0' / c0) * (s.σ h0 / h0) = s.σ u * u⁻¹ := by
      rw [hu, map_mul, hc0', map_div₀]
      field_simp
    set ph := ComponentResidueFieldEquiv M s.σ i i hfix
    have hred : M.red i (s.σ u * u⁻¹) = ph (M.red i u) * M.red i u⁻¹ := by
      rw [model_red_mul M hsu hu2, red_map_eq_componentResidueFieldEquiv M s.σ i i hfix u]
    have hy : M.red i u ≠ 0 := left_ne_zero_of_mul_eq_one hu3
    have hyi : M.red i u⁻¹ = (M.red i u)⁻¹ := eq_inv_of_mul_eq_one_right hu3
    have hf : ph (M.red i u) * M.red i u⁻¹ ≠ 0 := by
      rw [hyi]; exact mul_ne_zero (by simpa using hy) (inv_ne_zero hy)
    obtain ⟨E', hE'⟩ := hB.2.2.1 _ hf
    refine ⟨c0' / c0, E', ⟨by rw [hkey, hred]; exact hf, by rw [hkey, hred]; exact hE'⟩, fun _ W hW => ?_⟩
    have hsurj : ∀ z : M.Fb i, ∃ x, M.red i x = z := fun z => by
      obtain ⟨⟨x, hx⟩, rfl⟩ := (M.rd i).2.2.1 z
      exact ⟨x, by unfold GaussModel.red; rw [dif_pos hx]⟩
    have hph1 : ∀ z, ph z ∈ W.1 ↔ z ∈ W.1 := fun z => by
      obtain ⟨x, rfl⟩ := hsurj z
      rw [← red_map_eq_componentResidueFieldEquiv M s.σ i i hfix x]
      exact hW x
    have hph : ∀ z, z ∈ W.1 ↔ ph.symm z ∈ W.1 := fun z => by
      rw [← hph1 (ph.symm z), RingEquiv.apply_symm_apply]
    obtain ⟨t, ht⟩ := hB.2.1 W
    have hpt := LtL_Tr_unif ph W.1 W.1 hph t ht
    have hvt : W.1.valuation (ph t) = W.1.valuation t := le_antisymm (ht.2 _ hpt.1) (hpt.2 _ ht.1)
    obtain ⟨Dy, hDy⟩ := hB.2.2.1 _ hy
    have hvy := hDy W t ht
    have hvpy : W.1.valuation (ph (M.red i u)) = W.1.valuation (M.red i u) := by
      have e1 := LtL_Tr_le ph W.1 W.1 hph (ph (M.red i u)) (ph t ^ Dy W)
      have e2 := LtL_Tr_le ph W.1 W.1 hph (ph t ^ Dy W) (ph (M.red i u))
      simp only [RingEquiv.symm_apply_apply, map_zpow₀] at e1 e2
      rw [← hvy] at e1 e2
      have := le_antisymm (e1.2 le_rfl) (e2.2 le_rfl)
      rw [this, hvt, hvy]
    have ht0 : W.1.valuation t ≠ 0 := Voc_unif_ne_zero W ht
    have hv1 : W.1.valuation (ph (M.red i u) * M.red i u⁻¹) = 1 := by
      rw [map_mul, hyi, map_inv₀, hvpy, mul_inv_cancel₀]
      rw [_root_.Ne, Valuation.zero_iff]; exact hy
    have := hE' W t ht
    rw [hv1] at this
    have h1 : W.1.valuation t ^ (0 : ℤ) = W.1.valuation t ^ (E' W) := by rw [zpow_zero]; exact this
    exact (zpow_right_injective₀ (zero_lt_iff.2 ht0) (ne_of_lt ht.1) h1).symm
  · have hh : s.σ h0 / h0 ≠ 0 := div_ne_zero (by simpa using hh0) hh0
    obtain ⟨c1, hc1⟩ := hsc _ hh
    obtain ⟨hu1, hu2, hu3⟩ := mem_and_red_mul_red_inv_of_valuation_eq_one M hc1
    have hy := left_ne_zero_of_mul_eq_one hu3
    obtain ⟨E', hE'⟩ := hB.2.2.1 _ hy
    exact ⟨c1, E', ⟨hy, hE'⟩, fun h => absurd h hfix⟩

end D
end PadicSections.G.LocalCurveModels
