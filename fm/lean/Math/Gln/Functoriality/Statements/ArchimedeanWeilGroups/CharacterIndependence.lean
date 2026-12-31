import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
open NumberField Complex
open scoped Quaternion Classical
noncomputable section
namespace ArchimedeanWeilGroup.ComplexCharacterIndependence
open ArchimedeanLanglandsParameter (W complexQuasiCharacter)
theorem eq_of_complexChar_eq {k k' : ℤ} {u u' : ℂ} (h : ∀ z : ℂˣ, complexQuasiCharacter k u z = complexQuasiCharacter k' u' z) : k = k' ∧ u = u' := AutomorphicRepresentationsGL.complexCharacter_injective h
def complexCharacterHom (p : ℤ × ℂ) : ℂˣ →* ℂ where
  toFun z := complexQuasiCharacter p.1 p.2 z
  map_one' := by simp [complexQuasiCharacter]
  map_mul' x y := by
    simp only [complexQuasiCharacter, Units.val_mul, norm_mul, ofReal_mul]
    rw [mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), mul_div_mul_comm, mul_zpow]
    ring
theorem complexCharacterHom_inj : Function.Injective complexCharacterHom := fun _ _ h =>
  Prod.ext (eq_of_complexChar_eq fun z => DFunLike.congr_fun h z).1 (eq_of_complexChar_eq fun z => DFunLike.congr_fun h z).2
theorem complexChar_units_star (k : ℤ) (u : ℂ) (z : ℂˣ) : complexQuasiCharacter k u ((star z : ℂˣ) : ℂ) = complexQuasiCharacter (-k) u z := by
  have n : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by simp
  have e : (starRingEnd ℂ) (z : ℂ) / ‖(z : ℂ)‖ = ((z : ℂ) / ‖(z : ℂ)‖)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [div_mul_div_comm, Complex.conj_mul', sq, div_self (mul_ne_zero n n)]
  simp only [complexQuasiCharacter, Units.coe_star, RCLike.star_def, Complex.norm_conj]
  rw [e, inv_zpow']
theorem complexChar_zero_neg_one (u : ℂ) : complexQuasiCharacter 0 u ((-1 : ℂˣ) : ℂ) = 1 := by simp [complexQuasiCharacter]
theorem indep {ι ι' : Type} [Fintype ι] [Fintype ι'] (w : ι → ℤ × ℂ) (w' : ι' → ℤ × ℂ) (c : ι → ℂ) (c' : ι' → ℂ)
    (h : ∀ z : ℂˣ, ∑ a, c a * complexQuasiCharacter (w a).1 (w a).2 z = ∑ a, c' a * complexQuasiCharacter (w' a).1 (w' a).2 z) (p : ℤ × ℂ) :
    ∑ a, (if w a = p then c a else 0) = ∑ a, (if w' a = p then c' a else 0) := by
  have li : LinearIndependent ℂ (fun p : ℤ × ℂ => (complexCharacterHom p : ℂˣ → ℂ)) :=
    (linearIndependent_monoidHom ℂˣ ℂ).comp complexCharacterHom complexCharacterHom_inj
  have e : ∑ a, Finsupp.single (w a) (c a) = ∑ a, Finsupp.single (w' a) (c' a) := by
    apply li
    simp only [map_sum, Finsupp.linearCombination_single]
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact h z
  have := DFunLike.congr_fun e p
  simpa only [Finsupp.finsetSum_apply, Finsupp.single_apply] using this
theorem match_of {ι ι' T : Type} [Fintype ι] [Fintype ι'] (t : ι → T) (t' : ι' → T)
    (h : ∀ p, ∑ a, (if t a = p then (1 : ℂ) else 0) = ∑ a, (if t' a = p then (1 : ℂ) else 0)) :
    ∃ e : ι ≃ ι', ∀ a, t' (e a) = t a := by
  have c : ∀ p, Fintype.card {a // t a = p} = Fintype.card {a // t' a = p} := fun p => by
    have := h p
    simp only [Finset.sum_boole, Nat.cast_inj] at this
    simpa only [Fintype.card_subtype] using this
  exact ⟨Equiv.ofFiberEquiv fun p => Fintype.equivOfCardEq (c p), fun a => Equiv.ofFiberEquiv_map _ a⟩
def Sgn (k : ℤ) (s : ℂ) : Prop := (k = 0 ∧ (s = 1 ∨ s = -1)) ∨ (k ≠ 0 ∧ s = 0)
theorem sgn_lin (k : ℤ) (σ : ℂ) : ∃ α β : ℂ, ∀ s, Sgn k s → (if s = σ then (1 : ℂ) else 0) = α + β * s := by
  by_cases hk : k = 0
  · refine ⟨((if 1 = σ then 1 else 0) + (if -1 = σ then 1 else 0)) / 2,
      ((if 1 = σ then 1 else 0) - (if -1 = σ then 1 else 0)) / 2, ?_⟩
    rintro s (⟨-, rfl | rfl⟩ | ⟨h, -⟩)
    · ring
    · ring
    · exact absurd hk h
  · refine ⟨if 0 = σ then 1 else 0, 0, ?_⟩
    rintro s (⟨h, -⟩ | ⟨-, rfl⟩)
    · exact absurd h hk
    · simp
theorem match_sgn {ι ι' : Type} [Fintype ι] [Fintype ι'] (w : ι → ℤ × ℂ) (w' : ι' → ℤ × ℂ) (s : ι → ℂ) (s' : ι' → ℂ)
    (hs : ∀ a, Sgn (w a).1 (s a)) (hs' : ∀ a, Sgn (w' a).1 (s' a))
    (h1 : ∀ z : ℂˣ, ∑ a, 1 * complexQuasiCharacter (w a).1 (w a).2 z = ∑ a, 1 * complexQuasiCharacter (w' a).1 (w' a).2 z)
    (h : ∀ z : ℂˣ, ∑ a, s a * complexQuasiCharacter (w a).1 (w a).2 z = ∑ a, s' a * complexQuasiCharacter (w' a).1 (w' a).2 z) :
    ∃ e : ι ≃ ι', ∀ a, w' (e a) = w a ∧ s' (e a) = s a := by
  obtain ⟨e, he⟩ := match_of (fun a => (w a, s a)) (fun a => (w' a, s' a)) (by
    rintro ⟨p, σ⟩
    obtain ⟨α, β, H⟩ := sgn_lin p.1 σ
    have key : ∀ {κ : Type} [Fintype κ] (w : κ → ℤ × ℂ) (s : κ → ℂ), (∀ a, Sgn (w a).1 (s a)) →
        ∑ a, (if (w a, s a) = (p, σ) then (1 : ℂ) else 0) =
          α * ∑ a, (if w a = p then (1 : ℂ) else 0) + β * ∑ a, (if w a = p then s a else 0) := by
      intro κ _ w s hs
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases q : w a = p
      · have := H (s a) (q ▸ hs a)
        simp only [q, Prod.mk.injEq, true_and, if_true, mul_one]
        convert this
      · simp [q]
    have k1 := key w s hs
    have k2 := key w' s' hs'
    rw [indep w w' (fun _ => 1) (fun _ => 1) h1 p, indep w w' s s' h p] at k1
    convert k1.trans k2.symm)
  exact ⟨e, fun a => Prod.mk.inj (he a)⟩
end ArchimedeanWeilGroup.ComplexCharacterIndependence
end
