import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.DivisorArithmetic

namespace PadicSections
namespace G

open PadicSections.B HE

variable {K : Type} [Field K] {L : Subfield (Cl K)} {k : Type} [Field k] [Algebra k L]

def IsCharKummerDatum (k : Type) [Field k] [Algebra k L] (n : ℕ) (χ : GK K → Cl K) (f : L) (α : Cl K)
    (D : HDiv k L) : Prop :=
  f ≠ 0 ∧ α ^ n = (f : Cl K) ∧ (∀ g ∈ GeometricGroupOfSubfield L, g α = χ g * α) ∧ IsDivOf k L f (n • D)

theorem isCharKummerDatum_ne {n : ℕ} (hn : 1 ≤ n) {χ : GK K → Cl K} {f : L} {α : Cl K} {D : HDiv k L}
    (h : IsCharKummerDatum k n χ f α D) : α ≠ 0 := by
  intro h0
  apply h.1
  have := h.2.1
  rw [h0, zero_pow (by omega)] at this
  exact Subtype.ext (by simpa using this.symm)

theorem isCharKummerDatum_wd {n : ℕ} (hn : 1 ≤ n)
    (hdiv : ∀ f : L, f ≠ 0 → ∃ D : HDiv k L, IsDivOf k L f D)
    (huniq : ∀ (f : L) (D D' : HDiv k L), f ≠ 0 → IsDivOf k L f D → IsDivOf k L f D' → D = D')
    (hfix : ∀ β : Cl K, (∀ g ∈ GeometricGroupOfSubfield L, g β = β) → β ^ n ∈ L → β ∈ L)
    {χ χ' : GK K → Cl K} {f f' : L} {α α' : Cl K} {D D' : HDiv k L}
    (h : IsCharKummerDatum k n χ f α D) (h' : IsCharKummerDatum k n χ' f' α' D')
    (hag : ∀ g ∈ GeometricGroupOfSubfield L, χ g = χ' g) : D' - D ∈ Prin k L := by
  have ha := isCharKummerDatum_ne hn h
  have ha' := isCharKummerDatum_ne hn h'
  set β := α' * α⁻¹ with hβ
  have hfixβ : ∀ g ∈ GeometricGroupOfSubfield L, g β = β := by
    intro g hg
    rw [hβ, map_mul, map_inv₀, h.2.2.1 g hg, h'.2.2.1 g hg, hag g hg]
    have hc : χ' g ≠ 0 := by
      intro h0
      have := h'.2.2.1 g hg
      rw [h0, zero_mul] at this
      exact ha' ((map_eq_zero_iff g (g.injective)).mp this)
    field_simp
  have hf0 : (f : Cl K) ≠ 0 := fun h0 => h.1 (Subtype.ext (by simpa using h0))
  have hpow : β ^ n = (f' : Cl K) * (f : Cl K)⁻¹ := by
    rw [hβ, mul_pow, inv_pow, h.2.1, h'.2.1]
  have hmem : β ^ n ∈ L := by
    rw [hpow]
    exact L.mul_mem f'.2 (L.inv_mem f.2)
  have hβL := hfix β hfixβ hmem
  set b : L := ⟨β, hβL⟩ with hb
  have hb0 : b ≠ 0 := by
    intro h0
    have : β = 0 := by simpa [hb] using congrArg Subtype.val h0
    rw [hβ] at this
    exact mul_ne_zero ha' (inv_ne_zero ha) this
  obtain ⟨E, hE⟩ := hdiv b hb0
  have hbf : b ^ n * f = f' := by
    apply Subtype.ext
    simp only [Subfield.coe_mul, SubmonoidClass.coe_pow]
    rw [show ((b : L) : Cl K) = β from rfl, hpow, mul_assoc, inv_mul_cancel₀ hf0, mul_one]
  have h1 : IsDivOf k L f' (n • E + n • D) := by
    rw [← hbf]
    exact isDivOf_mul_add₆ (isDivOf_pow_nsmul₄ hE n) h.2.2.2
  have h2 := huniq f' _ _ h'.1 h1 h'.2.2.2
  have h3 : n • (E + D) = n • D' := by rw [smul_add]; exact h2
  have h4 := divisor_eq_of_nsmul_eq hn h3
  refine ⟨b, hb0, ?_⟩
  rw [← h4, add_sub_cancel_right]
  exact hE

end G
end PadicSections
