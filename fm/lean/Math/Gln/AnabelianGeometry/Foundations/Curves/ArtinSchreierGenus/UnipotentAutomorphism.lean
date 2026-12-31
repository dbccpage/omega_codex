import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.AutomorphismFixedField

variable {F L : Type} [Field F] [Field L] [Algebra F L]

def fixedIntermediateField₂ (γ : L ≃ₐ[F] L) : IntermediateField F L :=
  { AlgHom.equalizer (γ : L →ₐ[F] L) (AlgHom.id F L) with
    inv_mem' := fun x hx => by
      simp only [Subalgebra.mem_carrier, AlgHom.mem_equalizer,
        AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom] at hx ⊢
      rw [map_inv₀, hx] }

theorem mem_fixedIntermediateField₂ (γ : L ≃ₐ[F] L) (y : L) : y ∈ fixedIntermediateField₂ γ ↔ γ y = y := Iff.rfl

theorem fix_base {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p) (γ : L ≃ₐ[F] L) (z : L)
    (hz : γ z = z + 1) (y : L) (hy : γ y = y) : ∃ a : F, algebraMap F L a = y := by
  have hfd : FiniteDimensional F L := Module.finite_of_finrank_pos (by rw [hdeg]; exact hp.pos)
  have hm := Module.finrank_mul_finrank F (fixedIntermediateField₂ γ) L
  rw [hdeg] at hm
  have hd : Module.finrank F (fixedIntermediateField₂ γ) ∣ p := ⟨_, hm.symm⟩
  rcases (Nat.dvd_prime hp).1 hd with h1 | hp'
  · have hbot := (IntermediateField.finrank_eq_one_iff).1 h1
    have : y ∈ fixedIntermediateField₂ γ := hy
    rw [hbot] at this
    exact IntermediateField.mem_bot.1 this
  · exfalso
    have htop : fixedIntermediateField₂ γ = ⊤ :=
      IntermediateField.eq_of_le_of_finrank_eq le_top (by rw [hp', IntermediateField.finrank_top', hdeg])
    have hzm : z ∈ fixedIntermediateField₂ γ := by rw [htop]; trivial
    rw [mem_fixedIntermediateField₂, hz] at hzm
    have h10 : (1 : L) = 0 := by linear_combination hzm
    exact one_ne_zero h10

theorem nil {p : ℕ} [Fact p.Prime] [CharP F p] (γ : L ≃ₐ[F] L) (hγ : ∀ y, (γ ^ p) y = y) (y : L) :
    ((γ.toLinearMap - 1) ^ p) y = 0 := by
  have : CharP (L →ₗ[F] L) p :=
    Module.charP_end ⟨1, (Ideal.torsionOf_eq_bot_iff_of_noZeroSMulDivisors (M := L) (R := F) (1 : L)).2 one_ne_zero⟩
  rw [sub_pow_char_of_commute p (Commute.one_right _), one_pow]
  have hpow : ∀ q : ℕ, ∀ x : L, (γ.toLinearMap ^ q) x = (γ ^ q) x := by
    intro q
    induction q with
    | zero => intro x; simp
    | succ q ih => intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, AlgEquiv.mul_apply, ih]; rfl
  rw [LinearMap.sub_apply, hpow, hγ, Module.End.one_apply, sub_self]

end PadicSections.G.AutomorphismFixedField
