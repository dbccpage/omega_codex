import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem valuation_lt_one_iff_mem_and_inv_not_mem {K : Type} [Field K] (V : ValuationSubring K) (x : K) :
    V.valuation x < 1 ↔ x ∈ V ∧ (x = 0 ∨ x⁻¹ ∉ V) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h0 : V.valuation x ≠ 0 := by simpa using hx
    rw [← V.valuation_le_one_iff x, ← V.valuation_le_one_iff x⁻¹, map_inv₀]
    simp only [hx, false_or]
    rw [inv_le_one₀ (zero_lt_iff.mpr h0)]
    exact ⟨fun h => ⟨h.le, not_le.mpr h⟩, fun ⟨_, h⟩ => not_le.mp h⟩


section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
  [IsScalarTower k L A]

theorem valuation_apply_lt_one_iff_of_stabilizes (O : ValuationSubring A) (si : A ≃ₐ[L] A) (hsi : ∀ b, si b ∈ O ↔ b ∈ O)
    (x : A) : O.valuation (si x) < 1 ↔ O.valuation x < 1 := by
  rw [valuation_lt_one_iff_mem_and_inv_not_mem, valuation_lt_one_iff_mem_and_inv_not_mem, hsi, ← map_inv₀, hsi]
  simp

theorem valuation_apply_sub_lt_one_of_stabilizes (O : ValuationSubring A)
    (hres : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k A c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b)
    (si : A ≃ₐ[L] A) (hsi : ∀ b, si b ∈ O ↔ b ∈ O) (a : A) (ha : a ∈ O) :
    O.valuation (si a - a) < 1 := by
  obtain ⟨c, hc, hcr⟩ := hres (IsLocalRing.residue O ⟨a, ha⟩)
  have hmem : (⟨a, ha⟩ - ⟨_, hc⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hcr, sub_self]
  have h1 : O.valuation (a - algebraMap k A c) < 1 := (O.valuation_lt_one_iff _).mp hmem
  have h2 : O.valuation (si (a - algebraMap k A c)) < 1 :=
    (valuation_apply_lt_one_iff_of_stabilizes O si hsi _).mpr h1
  have hsc : si (algebraMap k A c) = algebraMap k A c := by
    rw [IsScalarTower.algebraMap_apply k L A, si.commutes]
  have e : si a - a = si (a - algebraMap k A c) - (a - algebraMap k A c) := by
    rw [map_sub, hsc]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 h1)

theorem stabiliser_trivial_on_tower (l : ℕ) (S : Set (HPlace k L)) (O : ValuationSubring A)
    (hres : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k A c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b)
    (z : HPlace k L) (hz : z ∉ S) (hO : O.comap (algebraMap L A) = z.1)
    (si : A ≃ₐ[L] A) (hsi : ∀ b, si b ∈ O ↔ b ∈ O) (y : twT k L A l S) : si y = y := by
  let Fx : IntermediateField L A :=
    { toSubalgebra := AlgHom.equalizer (si : A →ₐ[L] A) (AlgHom.id L A)
      inv_mem' := fun x hx => by
        change si x⁻¹ = x⁻¹
        rw [map_inv₀]; exact congrArg (·⁻¹) hx }
  have hle : twT k L A l S ≤ Fx := by
    apply iSup_le
    rintro ⟨E, hfin, hgal, -, hun⟩
    intro x hx
    have := hfin; have := hgal
    let σ : E ≃ₐ[L] E := si.restrictNormal E
    have hσ : ∀ e : E, ((σ e : E) : A) = si (e : A) := fun e => AlgEquiv.restrictNormal_commutes si E e
    let W : ValuationSubring E := O.comap (algebraMap E A)
    have hWL : W.comap (algebraMap L E) = z.1 := by
      rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, hO]
    have hW : W ≠ ⊤ := by
      intro h; apply z.2.2; rw [← hWL, h]; rfl
    have hk : ∀ c : k, algebraMap L E (algebraMap k L c) ∈ W := by
      intro c
      have : algebraMap k L c ∈ W.comap (algebraMap L E) := by rw [hWL]; exact z.2.1 c
      exact this
    have hnS : ¬ twOverSet k L S E W := by
      rintro ⟨V, hV, hVe⟩
      apply hz
      have : V = z := Subtype.ext (by rw [← hVe, hWL])
      exact this ▸ hV
    have hin : σ ∈ galoisInertiaSet L E W := by
      refine ⟨fun e => ?_, fun e he => ?_⟩
      · change algebraMap E A (σ e) ∈ O ↔ algebraMap E A e ∈ O
        change ((σ e : E) : A) ∈ O ↔ (e : A) ∈ O
        rw [hσ]; exact hsi _
      · rw [valuation_lt_one_iff_mem_and_inv_not_mem] at ⊢
        have h := valuation_apply_sub_lt_one_of_stabilizes O hres si hsi (e : A) he
        rw [valuation_lt_one_iff_mem_and_inv_not_mem] at h
        refine ⟨?_, ?_⟩
        · change ((σ e - e : E) : A) ∈ O; push_cast; rw [hσ]; exact h.1
        · rcases h.2 with h0 | h0
          · left; apply Subtype.ext; push_cast; rw [hσ, h0]
          · right; intro h'; apply h0
            change ((σ e - e : E)⁻¹ : A) ∈ O at h'
            push_cast at h'; rwa [hσ] at h'
    have h1 : σ = 1 := by
      have := hun W hW hk hnS
      rw [this] at hin; exact hin
    have := hσ ⟨x, hx⟩
    rw [h1] at this
    exact this.symm
  exact hle y.2
end

end G
end PadicSections
