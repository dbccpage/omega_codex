import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.NontrivialCharacter

namespace PadicSections
namespace G

theorem cgA1Chain_holds : PadicSections.G.KernelDescentThroughCharacters := by
  intro l F P _ _ _ hl hP ψ Q hQ hstep
  suffices key : ∀ n : ℕ, ∀ K : Subgroup F, Nat.card (K.map ψ) ≤ n → Q K → ψ.ker ≤ K →
      Q ψ.ker from key _ ⊤ le_rfl hQ le_top
  intro n
  induction n with
  | zero =>
    intro K hK _ _
    have := Nat.card_pos (α := K.map ψ)
    omega
  | succ n ih =>
    intro K hK hQK hker
    by_cases hb : K.map ψ = ⊥
    · have hle : K ≤ ψ.ker := (Subgroup.map_eq_bot_iff K).mp hb
      rwa [le_antisymm hle hker] at hQK
    · haveI : Nontrivial (K.map ψ) := (Subgroup.nontrivial_iff_ne_bot _).mpr hb
      obtain ⟨f, hf⟩ := cgA1ChainChar_exists l (K.map ψ) hl (hP.to_subgroup _)
      let χ : K →* Multiplicative (ZMod l) := f.comp (ψ.subgroupMap K)
      have hχ : χ ≠ 1 := by
        intro e
        apply hf
        ext ⟨z, hz⟩
        obtain ⟨⟨y, hy⟩, hyz⟩ := ψ.subgroupMap_surjective K ⟨z, hz⟩
        have := DFunLike.congr_fun e ⟨y, hy⟩
        simp only [χ, MonoidHom.comp_apply, MonoidHom.one_apply] at this
        rw [← hyz, this]; rfl
      have hQ' := hstep K hQK χ hχ
      have hker' : ψ.ker ≤ (χ.ker).map K.subtype := by
        intro x hx
        refine ⟨⟨x, hker hx⟩, ?_, rfl⟩
        show f (ψ.subgroupMap K ⟨x, hker hx⟩) = 1
        have : ψ.subgroupMap K ⟨x, hker hx⟩ = 1 := Subtype.ext hx
        rw [this, map_one]
      have hlt : ((χ.ker).map K.subtype).map ψ < K.map ψ := by
        refine lt_of_le_of_ne (Subgroup.map_mono (by
          rintro _ ⟨w, -, rfl⟩; exact w.2)) ?_
        intro e
        obtain ⟨y, hy⟩ : ∃ y : K, χ y ≠ 1 := by
          by_contra hc; push Not at hc; exact hχ (MonoidHom.ext hc)
        have hm : ψ y ∈ K.map ψ := ⟨y, y.2, rfl⟩
        rw [← e] at hm
        obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ := hm
        have hyw : (y : F) * (w : F)⁻¹ ∈ ψ.ker := by
          have hz' : ψ (w : F) = ψ y := hz
          rw [MonoidHom.mem_ker, map_mul, map_inv, ← hz', mul_inv_cancel]
        obtain ⟨v, hv, hv'⟩ := hker' hyw
        have hyv : y = v * w := by
          have hv'' : (v : F) = y * (w : F)⁻¹ := hv'
          apply Subtype.ext; show (y : F) = (v : F) * (w : F); rw [hv'', inv_mul_cancel_right]
        apply hy
        rw [hyv, map_mul, MonoidHom.mem_ker.mp hv, MonoidHom.mem_ker.mp hw, mul_one]
      have hc : Nat.card (((χ.ker).map K.subtype).map ψ) < Nat.card (K.map ψ) :=
        lt_of_le_of_ne (Subgroup.card_le_of_le hlt.le) (fun h => hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le h.ge))
      exact ih _ (by omega) hQ' hker'

end G
end PadicSections
