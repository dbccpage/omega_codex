import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Models.DivisorStatements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_padicInt_matrix_of_addMonoidHom (hMX : MX) {A : Type} [AddCommGroup A] {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n]
    (ι₀ : (n → ℚ_[l]) →+ A) (h0 : ∀ v, ι₀ v = 0 ↔ ∀ i, ‖v i‖ ≤ 1)
    (hr : ∀ y, y ∈ ι₀.range ↔ ∃ j : ℕ, l ^ j • y = 0) (φ : A →+ A) :
    ∃ Mt : Matrix n n ℤ_[l], ∀ v, φ (ι₀ v) = ι₀ (Matrix.mulVec (Mt.map (fun x : ℤ_[l] => (x : ℚ_[l]))) v) := by
  have hle : (φ.comp ι₀.range.subtype).range ≤ ι₀.range := by
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨j, hj⟩ := (hr y).mp hy
    refine (hr _).mpr ⟨j, ?_⟩
    simp only [AddMonoidHom.coe_comp, AddSubgroup.coe_subtype, Function.comp_apply]
    rw [← map_nsmul, hj, map_zero]
  obtain ⟨Mt, hMt, -⟩ := hMX A A l n n ι₀ ι₀ (φ.comp ι₀.range.subtype) h0 h0 hle
  exact ⟨Mt, fun v => hMt v⟩

end PadicSections.G.Mv
