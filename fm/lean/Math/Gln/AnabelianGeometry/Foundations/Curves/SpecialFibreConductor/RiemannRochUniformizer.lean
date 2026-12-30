import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.Part01
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
namespace ZeroSetFiniteness
section P
variable {κ L : Type} [Field κ] [Field L] [Algebra κ L] [IsAlgClosed κ] (hF : IsFunField κ L)
include hF
theorem valuation_uniformizer_zpow_le_one₂ {V : HPlace κ L} {s : L} (hs : IsUnif V s) {k : ℤ} (hk : 0 ≤ k) : V.1.valuation s ^ k ≤ 1 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [zpow_natCast]; exact pow_le_one₀ zero_le hs.1.le
theorem valuation_uniformizer_zpow_le_self {V : HPlace κ L} {s : L} (hs : IsUnif V s) {k : ℤ} (hk : 1 ≤ k) : V.1.valuation s ^ k ≤ V.1.valuation s := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 1)
  have : k = ((n + 1 : ℕ) : ℤ) := by push_cast; omega
  rw [this, zpow_natCast, pow_succ]
  calc _ ≤ 1 * V.1.valuation s := mul_le_mul' (pow_le_one₀ zero_le hs.1.le) (le_refl _)
    _ = _ := one_mul _
theorem pole_ex {x : L} (hx : ∀ c : κ, x ≠ algebraMap κ L c) : ∃ P : HPlace κ L, x ∉ P.1 := by
  by_contra hall
  push Not at hall
  have h1 := (PadicSections.V.CBaseT_base κ L hF).2.2.2.1
  have hin : ∀ f : L, (∀ P : HPlace κ L, f ∈ P.1) → f ∈ LSp (0 : HDiv κ L) := fun f hf =>
    Submodule.subset_span (fun V t _ => by simpa using vle (hf V))
  have h10 : (⟨1, hin 1 fun P => one_mem _⟩ : LSp (0 : HDiv κ L)) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h10).1 h1 ⟨x, hin x hall⟩
  apply hx c
  have := congrArg Subtype.val hc
  simp only [SetLike.mk_smul_mk, Algebra.smul_def, mul_one] at this
  exact this.symm
theorem riemannRoch_exists_unit_with_zero {P0 V W' : HPlace κ L} (hV : V ≠ P0) (hVW : V ≠ W') (hW' : W' ≠ P0) :
    ∃ f : L, (∀ Q : HPlace κ L, Q ≠ P0 → f ∈ Q.1) ∧ V.1.valuation f = 1 ∧ W'.1.valuation f < 1 := by
  obtain ⟨g, -, hsec⟩ := riemannRoch_exists_section_basePointFree (K := κ) (F := L) hF
  have hdeg1 := (PadicSections.V.CBaseT_base κ L hF).2.2.2.2.2.1
  set D : HDiv κ L := Finsupp.single P0 ((2 * g + 1 : ℕ) : ℤ) - Finsupp.single W' 1
  have hD : 2 * (g : ℤ) ≤ D.deg := by
    simp only [D, divisor_deg_sub₄, divisor_deg_single₃, hdeg1]; push_cast; omega
  obtain ⟨f, E, ⟨hf0, hE⟩, hle, hEV⟩ := hsec D hD V
  refine ⟨f, fun Q hQ => ?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := unif_ex hF Q
    apply (Q.1.valuation_le_one_iff _).1
    rw [hE Q s hs]
    refine valuation_uniformizer_zpow_le_one₂ hF hs ?_
    have := hle Q
    simp only [D, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_eq_of_ne hQ] at this
    by_cases hQW : Q = W'
    · subst hQW; simp at this; omega
    · rw [Finsupp.single_eq_of_ne hQW] at this; omega
  · obtain ⟨s, hs⟩ := unif_ex hF V
    rw [hE V s hs]
    simp only [D, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_eq_of_ne hV, Finsupp.single_eq_of_ne hVW] at hEV
    have : E V = 0 := by omega
    rw [this, zpow_zero]
  · obtain ⟨s, hs⟩ := unif_ex hF W'
    rw [hE W' s hs]
    have := hle W'
    simp only [D, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_eq_of_ne hW', Finsupp.single_eq_same] at this
    exact lt_of_le_of_lt (valuation_uniformizer_zpow_le_self hF hs (by omega)) hs.1
theorem exists_uniformizer_regular_off_place {P0 V : HPlace κ L} (hV : V ≠ P0) :
    ∃ f : L, (∀ Q : HPlace κ L, Q ≠ P0 → f ∈ Q.1) ∧ IsUnif V f := by
  obtain ⟨g, -, hsec⟩ := riemannRoch_exists_section_basePointFree (K := κ) (F := L) hF
  have hdeg1 := (PadicSections.V.CBaseT_base κ L hF).2.2.2.2.2.1
  set D : HDiv κ L := Finsupp.single P0 ((2 * g + 1 : ℕ) : ℤ) - Finsupp.single V 1
  have hD : 2 * (g : ℤ) ≤ D.deg := by
    simp only [D, divisor_deg_sub₄, divisor_deg_single₃, hdeg1]; push_cast; omega
  obtain ⟨f, E, ⟨hf0, hE⟩, hle, hEV⟩ := hsec D hD V
  refine ⟨f, fun Q hQ => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := unif_ex hF Q
    apply (Q.1.valuation_le_one_iff _).1
    rw [hE Q s hs]
    refine valuation_uniformizer_zpow_le_one₂ hF hs ?_
    have := hle Q
    simp only [D, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_eq_of_ne hQ] at this
    by_cases hQV : Q = V
    · subst hQV; simp at this; omega
    · rw [Finsupp.single_eq_of_ne hQV] at this; omega
  · obtain ⟨s, hs⟩ := unif_ex hF V
    simp only [D, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_eq_of_ne hV, Finsupp.single_eq_same] at hEV
    have h1 : E V = 1 := by omega
    have hv : V.1.valuation f = V.1.valuation s := by rw [hE V s hs, h1, zpow_one]
    exact ⟨hv ▸ hs.1, fun a ha => hv ▸ hs.2 a ha⟩
end P
end ZeroSetFiniteness
end PadicSections.G.LocalCurveModels
