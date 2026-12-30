import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.FundamentalEquality

noncomputable section

open Classical

namespace PadicSections.G.RamificationTower

open PadicSections.B PadicSections.V

variable {k F E N : Type} [Field k] [Field F] [Field E] [Field N] [Algebra k F] [Algebra k E]
  [Algebra k N] [Algebra F E] [Algebra F N] [Algebra E N] [IsScalarTower F E N]

theorem ram_tower (hunifF : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hunifE : ∀ V : HPlace k E, ∃ t : E, IsUnif V t) (hunifN : ∀ V : HPlace k N, ∃ t : N, IsUnif V t)
    {q : HPlace k F} {W : HPlace k E} {U : HPlace k N} {e₁ e₂ e₃ : ℕ} (h1 : LiesOverWithRamificationIndex U q e₁)
    (h2 : LiesOverWithRamificationIndex U W e₂) (h3 : LiesOverWithRamificationIndex W q e₃) : e₁ = e₂ * e₃ := by
  obtain ⟨t, ht⟩ := hunifF q
  obtain ⟨u, hu⟩ := hunifE W
  obtain ⟨π, hπ⟩ := hunifN U
  have A := h1.2 t π ht hπ
  have B := h3.2 t u ht hu
  have C := h2.2 u π hu hπ
  have hu0 : u ≠ 0 := fun h0 => PadicSections.B.Voc_unif_ne_zero W hu (by simp [h0])
  have D := PadicSections.G.RamificationValuationTransfer.val_transfer (E := N) h2.1 (pow_ne_zero e₃ hu0)
    (a := algebraMap F E t) (by rw [map_pow]; exact B)
  rw [← IsScalarTower.algebraMap_apply, A, map_pow, map_pow, C, ← pow_mul] at D
  have := PadicSections.G.PlaceRestriction₂.exp_inj hπ (n := (e₁ : ℤ)) (n' := ((e₂ * e₃ : ℕ) : ℤ))
    (by rw [zpow_natCast, zpow_natCast]; exact D)
  exact_mod_cast this

end PadicSections.G.RamificationTower
