import Gln.AnabelianGeometry.CoveringTowers.Example.Definitions
import Gln.AnabelianGeometry.CoveringTowers.Example.Transvections
import Gln.AnabelianGeometry.CoveringTowers.Example.Lifting

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Example

open Matrix hiding transvection
open Symplectic

variable {l : Type*} [Fintype l] [DecidableEq l]

theorem commutator_mem_symplecticGroup {G R : Type*} [Group G] [CommRing R]
    (r : G →* Matrix (l ⊕ l) (l ⊕ l) R) (hr : ∀ γ, ∃ m : R, r γ * J l R * (r γ)ᵀ = m • J l R) (γ δ : G) :
    r (γ * δ * (δ * γ)⁻¹) ∈ symplecticGroup l R := by
  choose m hm using hr
  have h (a b c : G) : r (a * b * c) * J l R * (r (a * b * c))ᵀ = (m c * (m b * m a)) • J l R := by
    trans r a * (r b * (r c * J l R * (r c)ᵀ) * (r b)ᵀ) * (r a)ᵀ
    · simp only [map_mul, transpose_mul, mul_assoc]
    · simp only [hm, mul_smul_comm, smul_mul_assoc, mul_smul]
  rw [SymplecticGroup.mem_iff, h, mul_comm (m δ), ← h, mul_inv_cancel]
  simp

theorem isDirection_of_transvection_mem {p : ℕ} [Fact p.Prime]
    {H : Submonoid (Matrix (l ⊕ l) (l ⊕ l) (ZMod p))} {v : l ⊕ l → ZMod p} {c : ZMod p} (hc : c ≠ 0)
    (h : transvection v c ∈ H) : IsDirection H v := fun a => by
  simpa [transvection_pow, hc] using pow_mem h (a / c).val

theorem fullImageStep : FullImageStep := by
  intro p g n _ G r v _ h5 hr hspan hform hv A hA
  have h2 : (2 : ZMod p) ≠ 0 := natCast_ne_zero_of_lt two_pos (by omega : 2 < p)
  have h3 : (3 : ZMod p) ≠ 0 := natCast_ne_zero_of_lt three_pos (by omega : 3 < p)
  let ρ := (reduce p (Fin g)).toMonoidHom.comp r.toMonoidHom
  have hρ : symplecticGroup (Fin g) (ZMod p) ≤ MonoidHom.mrange ρ := by
    refine symplecticGroup_le_of_isDirection (isDirection_of_span_eq_top h2 hspan hform fun i => ?_)
    obtain ⟨γ, c, hc, h⟩ := hv i
    refine isDirection_of_transvection_mem (neg_ne_zero.2 hc) ⟨γ, h.trans ?_⟩
    simp [transvection, ← mulVec_transpose, neg_mulVec]
  refine (symplecticGroup_le_of_le_map (H := MonoidHom.mrange r ⊓ symplecticGroup _ _) h5 inf_le_right
    ((isCompact_range (map_continuous r)).isClosed.inter (isClosed_eq (by fun_prop) continuous_const))
    (symplecticGroup_le_of_isDirection fun w a => ?_) hA).1
  obtain ⟨B, hB, C, hC, h⟩ := exists_mul_eq_transvection_mul h2 h3 w a
  obtain ⟨γ, rfl⟩ := hρ hB
  obtain ⟨δ, rfl⟩ := hρ hC
  refine ⟨r (γ * δ * (δ * γ)⁻¹), ⟨⟨_, rfl⟩, commutator_mem_symplecticGroup r.toMonoidHom hr γ δ⟩, ?_⟩
  change ρ _ = _
  rw [map_mul, map_mul, h, mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, map_one, mul_one]

end MainClauses.AnabelianReciprocity.Tower.Example
