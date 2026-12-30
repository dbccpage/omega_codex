import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldCharacters.FiniteNormalSubextension
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CharacterDifference.Main

namespace PadicSections
namespace G

open HE

theorem virtual_character_modulus_one_multiplicative : ExistenceStatements.S3 := by
  intro K _ H N Th hON hD hn h1
  obtain ⟨hNH, hNo, hconj⟩ := hON
  obtain ⟨n₁, n₂, r₁, r₂, htriv, hTh⟩ := hD
  set N0 := N.subgroupOf H with hN0d
  have hN0 : N0.Normal := ⟨fun x hx g => by
    rw [hN0d, Subgroup.mem_subgroupOf] at *
    exact hconj g g.2 x hx⟩
  obtain ⟨N', hN'N, -, -, hfin⟩ := open_contains_fixing_finite_normal K H N hNo hNH
  have : (N'.subgroupOf H).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hle : N'.subgroupOf H ≤ N0 := fun x hx => by
    rw [hN0d, Subgroup.mem_subgroupOf] at *
    exact hN'N hx
  have : N0.FiniteIndex := Subgroup.finiteIndex_of_le hle
  let s₁ : H ⧸ N0 →* Matrix.GeneralLinearGroup (Fin n₁) ℂ :=
    QuotientGroup.lift N0 r₁ (fun x hx => by
      rw [hN0d, Subgroup.mem_subgroupOf] at hx
      exact (htriv x hx).1)
  let s₂ : H ⧸ N0 →* Matrix.GeneralLinearGroup (Fin n₂) ℂ :=
    QuotientGroup.lift N0 r₂ (fun x hx => by
      rw [hN0d, Subgroup.mem_subgroupOf] at hx
      exact (htriv x hx).2)
  let T : H ⧸ N0 → ℂ := fun q => Matrix.trace (s₁ q : Matrix (Fin n₁) (Fin n₁) ℂ) -
    Matrix.trace (s₂ q : Matrix (Fin n₂) (Fin n₂) ℂ)
  have hmk : ∀ x : H, T (QuotientGroup.mk x) = Th x := by
    intro x
    simp only [T, s₁, s₂]
    exact (hTh x).symm
  have hT1 : ∀ q, ‖T q‖ = 1 := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x => rw [hmk]; exact hn x x.2
  have hT0 : T 1 = 1 := by
    rw [← QuotientGroup.mk_one, hmk]; exact h1
  obtain ⟨χ, hχ⟩ := unimodularCharacterDifference_holds (H ⧸ N0) n₁ n₂ s₁ s₂ T (fun _ => rfl) hT1 hT0
  intro g hg h hh
  have e : g * h = ((⟨g, hg⟩ * ⟨h, hh⟩ : H) : GK K) := rfl
  rw [e, ← hmk, QuotientGroup.mk_mul, hχ, map_mul, Units.val_mul, ← hχ, ← hχ, hmk, hmk]

end G
end PadicSections
