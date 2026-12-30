import Gln.GaussianModel.FiniteCovers.GenericPrime.Fibre.Defs

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {w : ℕ} {b s x : ℝ} {A : L.SubspaceFlag} {X : L.Sub Unit} {ψ : Z → ℝ}

variable (P w) in
theorem monotone_sections : Monotone (P.Γ w) := fun X Y l => by
  rw [← inf_eq_left.2 l, Plane.Γ, Factor.Γ_inf]; exact inf_le_right

theorem onFibre_apply (h : A.HasFiniteBoundedLaw b) (t) : onFibre P w A t = P.Γ w (A t) :=
  h.through_apply ((monotone_sections P w).comp_antitone A.antitone) (P.Γ_const w (Class.bot _) (Class.bot _))
    (P.Γ_const w (Class.top _) (Class.top _)) t

theorem few_onFibre_of_few (h : A.HasFiniteBoundedLaw b) : (onFibre P w A).HasFiniteBoundedLaw b := h.of_steps _ (onFibre_apply h)

theorem sloped_mono (h : P.Sloped s X) (l : s ≤ x) : P.Sloped x X :=
  have q : IsSubbundlePair ⊥ X := ⟨Bdl.bot, h.bdl, bot_le⟩
  { h with h1 := ((h1_anti q l).trans h.h1.le).antisymm (h1_nonneg q x) }

theorem h0_sloped (h : P.Sloped s X) (l : s ≤ x) : h0 ⊥ X x = x * rk X - ht X := by
  have := h0_sub_h1 ⊥ X x
  rw [(sloped_mono h l).h1, rk_bot, ht_bot] at this; linarith

theorem excess_sections_eq (h : P.Sloped 1 X) (o : IsOpenProfile ψ) (m : mass ψ + 1 ≤ w) : exc (P.Γ w X) (P.K w ψ) = rk X * cork (P.K w ψ) := by
  have p := o.profile
  have z : 0 ≤ mass ψ := MeasureTheory.integral_nonneg o.nonneg
  have n' : (0 : ℝ) < w := by linarith
  have n : 0 < w := mod_cast n'
  have a := P.rk_sections n h.rat h.off (J := 0) (by simpa [Plane.prime] using P.regular_prime ⟨2, Nat.prime_two⟩ 0) p le_rfl
  have b := P.rk_Γ n h.rat h.off
  simp only [P.van_zero, P.T_width n, inf_top_eq, Pi.zero_apply, MeasureTheory.integral_zero, sub_zero] at a
  rw [h0_sloped h (by linarith)] at a b
  rw [excess_eq_rank_sub_rank_inf₂, cork, P.rk_K n p (by linarith)]; simp only [rk_top, Nat.card_unique, Nat.cast_one]; field_simp; linarith

theorem hasShare_sections (h : P.Sloped 1 X) (o : IsOpenProfile ψ) (m : mass ψ + 1 ≤ w) : HasShare (P.K w) ψ (P.Γ w X) (rk X) := fun U u =>
  excess_sections_eq h (o.onOpen u) (le_trans (add_le_add (MeasureTheory.integral_mono (o.onOpen u).profile.integrable o.profile.integrable
    (indicator_le_self' fun z _ => o.nonneg z)) le_rfl) m)

end FiniteCoverTheory.Generic
