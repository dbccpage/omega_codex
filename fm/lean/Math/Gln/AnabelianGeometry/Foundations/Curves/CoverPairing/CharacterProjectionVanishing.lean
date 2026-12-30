import Mathlib

noncomputable section
open Classical
namespace PadicSections.G.Mv

theorem apply_one_eq_zero_of_character_projections {Ω G V : Type} [Field Ω] [IsAlgClosed Ω] [CommGroup G] [Fintype G]
    [AddCommGroup V] [Module Ω V] (hG : ((Fintype.card G : ℕ) : Ω) ≠ 0) (f : G → V)
    (h0 : ∀ ψ : G →* Ωˣ, ∑ g : G, (((ψ g)⁻¹ : Ωˣ) : Ω) • f g = 0) : f 1 = 0 := by
  have hdvd : Monoid.exponent G ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]; exact Group.exponent_dvd_nat_card
  haveI : NeZero ((Monoid.exponent G : ℕ) : Ω) := ⟨by
    intro h
    obtain ⟨m, hm⟩ := hdvd
    apply hG
    rw [hm, Nat.cast_mul, h, zero_mul]⟩
  have e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G Ω).some
  letI : Fintype (G →* Ωˣ) := Fintype.ofEquiv G e.toEquiv.symm
  have hcard : Fintype.card (G →* Ωˣ) = Fintype.card G := Fintype.card_congr e.toEquiv
  have hsum : ∀ g : G, g ≠ 1 → ∑ ψ : G →* Ωˣ, (((ψ g)⁻¹ : Ωˣ) : Ω) = 0 := by
    intro g hg
    have hg' : g⁻¹ ≠ 1 := inv_ne_one.mpr hg
    obtain ⟨ψ₀, hψ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G Ω hg'
    have hre : ∑ ψ : G →* Ωˣ, (((ψ g)⁻¹ : Ωˣ) : Ω) =
        ∑ ψ : G →* Ωˣ, ((((ψ₀ * ψ) g)⁻¹ : Ωˣ) : Ω) :=
      (Fintype.sum_equiv (Equiv.mulLeft ψ₀) _ _ (fun ψ => rfl)).symm
    have hfac : ∑ ψ : G →* Ωˣ, ((((ψ₀ * ψ) g)⁻¹ : Ωˣ) : Ω) =
        ((ψ₀ g⁻¹ : Ωˣ) : Ω) * ∑ ψ : G →* Ωˣ, (((ψ g)⁻¹ : Ωˣ) : Ω) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ψ _ => ?_)
      simp [MonoidHom.mul_apply, map_inv, mul_comm]
    rw [hfac] at hre
    have hne : ((ψ₀ g⁻¹ : Ωˣ) : Ω) ≠ 1 := by
      intro h; apply hψ₀; exact Units.val_eq_one.mp h
    have : (((ψ₀ g⁻¹ : Ωˣ) : Ω) - 1) * ∑ ψ : G →* Ωˣ, (((ψ g)⁻¹ : Ωˣ) : Ω) = 0 := by
      rw [sub_mul, one_mul, ← hre, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact h
  have htot : ∑ ψ : G →* Ωˣ, ∑ g : G, (((ψ g)⁻¹ : Ωˣ) : Ω) • f g =
      ((Fintype.card G : ℕ) : Ω) • f 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    rw [Finset.sum_eq_single (1 : G)]
    · simp [hcard]
    · intro g _ hg; rw [hsum g hg, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have : ((Fintype.card G : ℕ) : Ω) • f 1 = 0 := by
    rw [← htot]; exact Finset.sum_eq_zero (fun ψ _ => h0 ψ)
  exact (smul_eq_zero.mp this).resolve_left hG

end PadicSections.G.Mv
