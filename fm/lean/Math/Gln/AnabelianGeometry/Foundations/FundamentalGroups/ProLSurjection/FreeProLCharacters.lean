import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.FreeGroupLifting

namespace PadicSections
namespace G
namespace HR

section
variable {l : ℕ} {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem card_characters_of_freeProL (hl : l.Prime) {d : ℕ} {b : Fin d → H} (hb : CgFreeOn l b) :
    CgD l (⊤ : Subgroup H) d := by
  classical
  have := Fact.mk hl
  let ι : H →* (⊤ : Subgroup H) :=
    { toFun := fun σ => ⟨σ, Subgroup.mem_top σ⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hι : Continuous ι := continuous_id.subtype_mk _
  let Ψ : CgChar l (⊤ : Subgroup H) → (Fin d → Multiplicative (ZMod l)) :=
    fun χ i => χ.1 (ι (b i))
  have hopen : ∀ χ : CgChar l (⊤ : Subgroup H), IsOpen (((χ.1.comp ι).ker : Subgroup H) : Set H) := by
    intro χ
    have : (((χ.1.comp ι).ker : Subgroup H) : Set H) = ι ⁻¹' ((χ.1.ker : Subgroup _) : Set _) := by
      ext x; simp [MonoidHom.mem_ker]
    rw [this]; exact χ.2.preimage hι
  have hΨi : Function.Injective Ψ := by
    intro χ₁ χ₂ h
    have he := ext_open hb.1 (χ₁.1.comp ι) (χ₂.1.comp ι) (hopen χ₁) (hopen χ₂)
      (fun i => congrFun h i)
    refine Subtype.ext (MonoidHom.ext fun x => ?_)
    have := congrArg (fun φ : H →* Multiplicative (ZMod l) => φ x.1) he
    simpa [ι] using this
  have hpg : IsPGroup l (Multiplicative (ZMod l)) :=
    IsPGroup.of_card (n := 1) (by rw [pow_one]; exact Nat.card_zmod l)
  have hΨs : Function.Surjective Ψ := by
    intro f
    obtain ⟨φ, hφo, hφ⟩ := hb.2 (Multiplicative (ZMod l)) hpg f
    refine ⟨⟨φ.comp (⊤ : Subgroup H).subtype, ?_⟩, ?_⟩
    · have : (((φ.comp (⊤ : Subgroup H).subtype).ker : Subgroup _) : Set (⊤ : Subgroup H)) =
          Subtype.val ⁻¹' ((φ.ker : Subgroup H) : Set H) := by
        ext x; simp [MonoidHom.mem_ker]
      rw [this]; exact hφo.preimage continuous_subtype_val
    · funext i
      simp [Ψ, ι, hφ i]
  unfold CgD
  rw [Nat.card_congr (Equiv.ofBijective Ψ ⟨hΨi, hΨs⟩), Nat.card_fun]
  simp

end

end HR
end G
end PadicSections
