import Gln.AnabelianGeometry.Foundations.Curves.GeometricFunctionField.FrobeniusRoots

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem uniformizer_ne_zero₅ {k L : Type} [Field k] [Field L] [Algebra k L] (V : B.HPlace k L) (s : L)
    (hs : B.IsUnif V s) : s ≠ 0 := by
  rintro rfl
  apply V.2.2
  rw [eq_top_iff]
  intro b _
  by_contra hb
  have hb0 : b ≠ 0 := fun h => hb (h ▸ V.1.zero_mem)
  have h1 : 1 < V.1.valuation b := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hb
  have h2 : V.1.valuation b⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have h3 := hs.2 b⁻¹ h2
  rw [map_zero, le_zero_iff, map_eq_zero, inv_eq_zero] at h3
  exact hb0 h3

theorem geometricFunctionField_frobenius_holds : CzL := by
  intro ka K k L _ _ _ _ _ _ _ _ _ _ _ c g K0 om pi hK hW hpi hOK
  obtain ⟨hLf, -, hcl, hφ, hfr, hbij, hWL, -, hadj⟩ := hOK
  have : Nonempty (B.HPlace k L) := @Infinite.nonempty _ (PadicSections.V.CBaseT_base k L hLf).2.2.2.2.1
  obtain ⟨hs, hsur⟩ := exists_pow_card_eq_frobenius_and_frobenius_eq_pow (ka := ka) (K := K) c.φ hcl hφ
  refine ⟨fun h f => ?_, fun x f n hf => ?_⟩
  · rw [← sub_eq_zero]
    refine eq_zero_of_differential_smul_eq_zero hWL _ (fun ξ hξ => ?_)
    rw [sub_smul, map_sub, hadj _ ξ hξ, show (h * c.C f) • ξ = c.C f • (h • ξ) by rw [mul_comm, mul_smul],
      hadj _ _ (Submodule.smul_mem _ h hξ), sub_eq_zero]
    congr 1
    funext x'
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  · by_contra hno
    simp only [Og, not_forall] at hno
    obtain ⟨t, ht, hlt⟩ := hno
    rw [not_le] at hlt
    have ht0 : t ≠ 0 := uniformizer_ne_zero₅ _ t ht
    have hvt : 0 < (c.fr x).1.valuation t := by
      rw [zero_lt_iff, ne_eq, map_eq_zero]; exact ht0
    have hvC : 0 < (c.fr x).1.valuation (c.C f) :=
      lt_of_le_of_lt zero_le hlt
    have hC0 : c.C f ≠ 0 := by
      rintro h0; rw [h0, map_zero] at hvC; exact lt_irrefl _ hvC
    set m : ℤ := -c.K0 (c.fr x) - n with hm
    have hge : (c.fr x).1.valuation t ^ (m - 1) ≤ (c.fr x).1.valuation (c.C f) := by
      have hu : (c.fr x).1.valuation (t ^ m * (c.C f)⁻¹) < 1 := by
        rw [map_mul, map_zpow₀, map_inv₀, mul_inv_lt_iff₀ hvC, one_mul]; exact hlt
      have hu2 := ht.2 _ hu
      rw [map_mul, map_zpow₀, map_inv₀, mul_inv_le_iff₀ hvC] at hu2
      rw [zpow_sub_one₀ hvt.ne', mul_inv_le_iff₀ hvt, mul_comm]
      exact hu2
    obtain ⟨e, he, hom⟩ := exists_differential_update_ne_zero hWL (c.fr x)
    set a : L := e * (c.C f)⁻¹ with ha
    have haOg : Og (c.fr x) a n := by
      intro s hs
      rw [valuation_eq_of_isUnif₁₄ hs ht, ha, map_mul, map_inv₀]
      calc (c.fr x).1.valuation e * ((c.fr x).1.valuation (c.C f))⁻¹
          ≤ (c.fr x).1.valuation t ^ (-c.K0 (c.fr x) - 1) * ((c.fr x).1.valuation t ^ (m - 1))⁻¹ :=
            mul_le_mul' (he t ht) (inv_anti₀ (zpow_pos hvt _) hge)
        _ = (c.fr x).1.valuation t ^ n := by
            rw [← zpow_neg, ← zpow_add₀ hvt.ne']
            congr 1
            rw [hm]; ring
    have hφa := order_ge_frobenius_mul (c.φ : L →+* L) (Nat.card ka) Nat.card_pos (fun f => hs f)
      (fun g => hsur g) x (c.fr x) (hfr x).1 a n haOg
    have hξ := update_mem_repartitions (K0 := Finsupp.single (c.fr x) (-n - 1)) (c.fr x) a
      (fun s hs => by
        rw [Finsupp.single_eq_same, show -(-n - 1) - 1 = n by ring]; exact haOg s hs)
    have hadj' := hadj f _ hξ
    have hL : c.C f • Function.update (0 : B.HPlace k L → L) (c.fr x) a =
        Function.update (0 : B.HPlace k L → L) (c.fr x) e := by
      funext V
      by_cases hV : V = c.fr x
      · rw [hV]
        simp only [Pi.smul_apply, Function.update_self, smul_eq_mul, ha]
        field_simp
      · simp [Function.update_of_ne hV]
    have hR : (fun x' => c.φ (Function.update (0 : B.HPlace k L → L) (c.fr x) a (c.fr x'))) =
        Function.update (0 : B.HPlace k L → L) x (c.φ a) := by
      funext x'
      by_cases hx' : x' = x
      · rw [hx']; simp
      · have : c.fr x' ≠ c.fr x := fun h => hx' (hbij.1 h)
        simp [Function.update_of_ne this, Function.update_of_ne hx']
    rw [hL, hR] at hadj'
    apply hom
    rw [hadj']
    obtain ⟨-, -, -, -, -, hA, -, -⟩ := hWL
    refine (hA c.K0).2 le_rfl _ ?_
    intro V s hs
    by_cases hV : V = x
    · rw [hV] at hs ⊢
      have hs0 : 0 < x.1.valuation s := by
        rw [zero_lt_iff, ne_eq, map_eq_zero]; exact uniformizer_ne_zero₅ _ s hs
      simp only [Pi.smul_apply, Function.update_self, smul_eq_mul, map_mul]
      calc x.1.valuation f * x.1.valuation (c.φ a)
          ≤ x.1.valuation s ^ (-c.K0 x - (Nat.card ka : ℤ) * n) *
              x.1.valuation s ^ ((Nat.card ka : ℤ) * n) :=
            mul_le_mul' (hf s hs) (hφa s hs)
        _ = x.1.valuation s ^ (-(c.K0 x)) := by
            rw [← zpow_add₀ hs0.ne']; congr 1; ring
    · simp [Function.update_of_ne hV]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
