import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionCosetCover.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

section Fin1

variable {l : ℕ} [Fact l.Prime] {G : Type} [AddCommGroup G] {n : Type} [Fintype n]

theorem exists_finset_torsion_range_card_le (ι₀ : (n → ℚ_[l]) →+ G) (hker : ∀ x, ι₀ x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) (E : ℕ) :
    ∃ P : Finset G, P.card ≤ (l ^ E) ^ Fintype.card n ∧ ∀ t ∈ ι₀.range, l ^ E • t = 0 → t ∈ P := by
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hlE : (l : ℚ_[l]) ^ E ≠ 0 := pow_ne_zero _ hl0
  refine ⟨Finset.univ.image (fun a : n → Fin (l ^ E) =>
    ι₀ (fun i => ((a i : ℕ) : ℚ_[l]) / (l : ℚ_[l]) ^ E)), ?_, ?_⟩
  · refine (Finset.card_image_le).trans ?_
    simp [Finset.card_univ, Fintype.card_fin]
  · rintro t ⟨v, rfl⟩ ht
    have h0 : ι₀ ((l ^ E : ℕ) • v) = 0 := by rw [map_nsmul]; exact ht
    have hw : ∀ i, ‖(l : ℚ_[l]) ^ E * v i‖ ≤ 1 := by
      intro i
      have := (hker _).1 h0 i
      simpa [nsmul_eq_mul, Nat.cast_pow] using this
    let w : n → ℤ_[l] := fun i => ⟨(l : ℚ_[l]) ^ E * v i, hw i⟩
    refine Finset.mem_image.2 ⟨fun i => ⟨(w i).appr E, (w i).appr_lt E⟩, Finset.mem_univ _, ?_⟩
    rw [← sub_eq_zero, ← map_sub, hker]
    intro i
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ((w i).appr_spec E)
    have hc' : ((c : ℤ_[l]) : ℚ_[l]) * (l : ℚ_[l]) ^ E = (l : ℚ_[l]) ^ E * v i - ((w i).appr E : ℚ_[l]) := by
      have := congrArg (fun x : ℤ_[l] => (x : ℚ_[l])) hc
      simp only [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_natCast] at this
      exact this
    simp only [Pi.sub_apply]
    have e : (((w i).appr E : ℕ) : ℚ_[l]) / (l : ℚ_[l]) ^ E - v i = -((c : ℤ_[l]) : ℚ_[l]) := by
      field_simp
      linear_combination hc'
    rw [e, norm_neg]
    exact c.norm_le_one

end Fin1

end PadicSections.G.Mv
