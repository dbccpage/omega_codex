import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.GroupTheory.DoubleCosetMass.Stabilizers
import Gln.AnabelianGeometry.Foundations.GroupTheory.DoubleCosetMass.Part03
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.B2
open PadicSections.G.FunctionFieldLanglands.DoubleCosetMass

private theorem monoidHom_apply_ne_zero {G Om : Type} [Group G] [Field Om] (χ : G →* Om) (g : G) : χ g ≠ 0 :=
  ((Group.isUnit g).map χ).ne_zero

private theorem key_relIndex_mul_mass_eq (h0 : DoubleCosetMass.M0) (hL : DoubleCosetMass.MassLevelChange) {G Om : Type} [Group G] [Field Om] [CharZero Om]
    (Γ J : Subgroup G) (χ : G →* Om) (hF : HasFiniteDoubleCosetSupport Γ J χ) (y : G)
    (h1 : (J ⊓ MulAut.conj y • J).relIndex J ≠ 0)
    (h2 : (J ⊓ MulAut.conj y • J).relIndex (MulAut.conj y • J) ≠ 0) :
    χ y * (((J ⊓ MulAut.conj y • J).relIndex J : Om) * ms Γ J χ) =
      ((J ⊓ MulAut.conj y • J).relIndex (MulAut.conj y • J) : Om) * ms Γ J χ := by
  obtain ⟨hA, hB⟩ := (h0 G Om Γ J χ χ hF).2.2.2 1 y
  have e : (fun g : G => χ ((1 : G)⁻¹ * g * y)) = χ y • (χ : G → Om) := by
    funext g
    simp [mul_comm]
  rw [e, map_one, one_smul] at hA hB
  obtain ⟨hC, hD⟩ := (hL G Om Γ J _ inf_le_left h1 χ).1 hF
  obtain ⟨-, hE⟩ := (hL G Om Γ _ _ inf_le_right h2 _).1 hA
  rw [← hD, ← hB, ← hE, (h0 G Om Γ _ χ χ hC).2.2.1]

theorem character_mass_holds : DoubleCosetMass.NontrivialCharacterMassVanishes := by
  intro G Om _ _ _ Γ J χ hχ hF hi
  obtain ⟨y, hy⟩ : ∃ y, χ y ≠ 1 := by
    by_contra h
    exact hχ (MonoidHom.ext fun y => by_contra fun hy => h ⟨y, hy⟩)
  have h1 : (J ⊓ MulAut.conj y • J).relIndex J ≠ 0 := by
    rw [Subgroup.inf_relIndex_left]; exact hi y
  have h2 : (J ⊓ MulAut.conj y • J).relIndex (MulAut.conj y • J) ≠ 0 := by
    rw [Subgroup.inf_relIndex_right]
    have := hi y⁻¹
    rw [← Subgroup.relIndex_pointwise_smul (MulAut.conj y), map_inv, smul_inv_smul] at this
    exact this
  have hfin : (Set.univ : Set (DoubleCosetQuotient₃ Γ J)).Finite := hF.2.1.subset fun c _ => monoidHom_apply_ne_zero χ _
  have hSt : ∀ g, Finite (DoubleCosetStabilizer Γ J g) := fun g => hF.2.2 g (monoidHom_apply_ne_zero χ g)
  have hF1 : HasFiniteDoubleCosetSupport Γ J (1 : G →* ℚ) :=
    ⟨fun _ _ _ _ _ => rfl, hfin.subset (Set.subset_univ _), fun g _ => hSt g⟩
  have hpos : 0 < ms Γ J (1 : G →* ℚ) := by
    have : Finite (DoubleCosetQuotient₃ Γ J) := Set.finite_univ_iff.1 hfin
    have := Fintype.ofFinite (DoubleCosetQuotient₃ Γ J)
    unfold ms
    rw [finsum_eq_sum_of_fintype]
    refine Finset.sum_pos (fun c _ => ?_) ⟨Quot.mk _ 1, Finset.mem_univ _⟩
    have := hSt (Quot.out c)
    have : Nonempty (DoubleCosetStabilizer Γ J (Quot.out c)) := ⟨⟨1, by simp⟩⟩
    have : 0 < Nat.card (DoubleCosetStabilizer Γ J (Quot.out c)) := Nat.card_pos
    rw [MonoidHom.one_apply]
    positivity
  have k1 := key_relIndex_mul_mass_eq mass_properties_holds level_change_holds Γ J _ hF1 y h1 h2
  rw [MonoidHom.one_apply, one_mul] at k1
  have k2 := Nat.cast_injective (R := ℚ) (mul_right_cancel₀ hpos.ne' k1)
  have k3 := key_relIndex_mul_mass_eq mass_properties_holds level_change_holds Γ J χ hF y h1 h2
  rw [← k2] at k3
  by_contra hS
  exact hy ((mul_eq_right₀ (mul_ne_zero (Nat.cast_ne_zero.2 h1) hS)).1 k3)
end PadicSections.G.FunctionFieldLanglands.B2
