import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicCocycle
open ArtinAllFields ArtinSoluble

variable {p : ℕ} [Fact p.Prime] {E₀ : ImagQuad p} (F : Fld E₀) {M : Type} [AddCommGroup M] [Module ℤ_[p] M]

theorem dε_eq_zero {g : F.G} (h : F.ε g = 1) : F.dε g = 0 := by
  have := F.ε_eq g
  rw [h, Units.val_one, left_eq_add, mul_eq_zero] at this
  exact this.resolve_left F.cast_q_ne_zero

theorem cyc (f : F.G → M) (hf : ∀ g h, f (g * h) = f g + (F.ε g : ℤ_[p]) • f h) (h0 : ∀ g, F.ε g = 1 → f g = 0) :
    ∃ m : M, ∀ g, f g = F.dε g • m := by
  obtain ⟨c, hom, surj, -, zero, nat⟩ := F.exists_cyc
  have add : ∀ g h, c (g * h) = c g + c h := (hom ⟨pPlaces p, isLevel_pPlaces F.G⟩).1
  have c1 : c 1 = 0 := by simpa using add 1 1
  have cinv : ∀ g, c g⁻¹ = - c g := fun g => by
    have := add g g⁻¹; rw [mul_inv_cancel, c1] at this; linear_combination -this
  have cpow : ∀ g (k : ℕ), c (g ^ k) = k * c g := fun g k => by
    induction k with
    | zero => simp [c1]
    | succ k ih => rw [pow_succ, add, ih]; push_cast; ring
  obtain ⟨g₀, hg₀⟩ := surj 1
  have d₀ : F.dε g₀ = 1 := by
    have e := nat g₀ 1 (by simp [hg₀])
    rw [F.ε_eq, pow_one] at e
    exact mul_left_cancel₀ F.cast_q_ne_zero (by linear_combination e)
  refine ⟨f g₀, fun g => ?_⟩
  set T : F.G → M := fun g => f g - F.dε g • f g₀ with hT
  have Tco : ∀ g h, T (g * h) = T g + (F.ε g : ℤ_[p]) • T h := fun g h => by
    simp only [hT, hf, F.dε_mul, add_smul, smul_sub, mul_smul]; abel
  have T0 : ∀ g, F.ε g = 1 → T g = 0 := fun g h => by simp [hT, h0 g h, dε_eq_zero F h]
  have Tg₀ : T g₀ = 0 := by simp [hT, d₀]
  have comm : ∀ g h, T (g * h) = T (h * g) := fun g h => by
    have k : F.ε (g * h * (h * g)⁻¹) = 1 := (zero _).1 (by rw [add, cinv, add, add]; ring)
    have := Tco (g * h * (h * g)⁻¹) (h * g)
    rwa [inv_mul_cancel_right, T0 _ k, k, Units.val_one, one_smul, zero_add] at this
  have tor : ∀ g, (F.q : ℤ_[p]) • T g = 0 := fun g => by
    have := comm g₀ g
    rw [Tco, Tco, Tg₀, smul_zero, add_zero, zero_add, F.ε_eq, d₀, mul_one, add_smul, one_smul] at this
    exact add_eq_left.1 this
  have Tadd : ∀ g h, T (g * h) = T g + T h := fun g h => by
    rw [Tco, F.ε_eq, add_smul, one_smul, mul_comm, mul_smul, tor, smul_zero, add_zero]
  have Tpow : ∀ g (k : ℕ), T (g ^ k) = k • T g := fun g k => by
    induction k with
    | zero => simpa using T0 1 (map_one _)
    | succ k ih => rw [pow_succ, Tadd, ih, succ_nsmul]
  obtain ⟨a, -, ha⟩ := F.q_spec
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec a (c g))
  obtain ⟨h, rfl⟩ := surj x
  set k := (c g).appr a
  have w : F.ε (g * (g₀ ^ k * h ^ F.q)⁻¹) = 1 := (zero _).1 (by
    rw [add, cinv, add, cpow, cpow, hg₀, ha]; push_cast at hx ⊢; linear_combination hx)
  have e : g = g * (g₀ ^ k * h ^ F.q)⁻¹ * (g₀ ^ k * h ^ F.q) := by group
  have : T g = 0 := by
    rw [e, Tadd (g * _), T0 _ w, Tadd, Tpow, Tpow, Tg₀, nsmul_zero, ← Nat.cast_smul_eq_nsmul ℤ_[p], tor]
    simp
  simpa [hT, sub_eq_zero] using this
