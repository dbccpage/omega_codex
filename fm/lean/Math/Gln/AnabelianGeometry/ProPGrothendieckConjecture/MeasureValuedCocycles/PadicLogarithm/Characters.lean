import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.CocycleExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.FiniteOrderCharacterValues

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative
section
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [Pf P]

theorem norm_cocycle_le_one_and_mem_adjoin (A : FreePair₂ p P) (n : ℕ) (u v : ℂ_[p]) (hu : u ^ p ^ n = 1) (hv : v ^ p ^ n = 1) (h1 : u ≠ 1) (φ : P → ℂ_[p]) (hφ : A.IsNormalisedCrossedHom u v φ)
    (q : P) (q1 : A.ex q = 1) (q2 : A.ey q = 1) : ‖φ q‖ ≤ 1 ∧ φ q ∈ Algebra.adjoin ℚ_[p] {u, v} := by
  obtain ⟨ψ, a1, a2, a3, a4, a5, a6⟩ := hφ
  have hp : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hψ : Continuous ψ := a1.continuous
  have h2 : u - 1 ≠ 0 := sub_ne_zero.2 h1
  have hcm := cocycle_apply_commutator₂ ψ φ a5 (A.x (ofAdd 1)) (A.y (ofAdd 1))
  rw [show φ (A.x (ofAdd 1) * A.y (ofAdd 1) * (A.x (ofAdd 1))⁻¹ * (A.y (ofAdd 1))⁻¹) = 1 from a6, a2, a3] at hcm
  let θ : P → ℂ_[p] := fun g => (u - 1) * φ g - φ (A.x (ofAdd 1)) * (ψ g - 1)
  have t1 : Continuous θ := by fun_prop
  have t2 : ∀ g g', θ (g * g') = θ g + ψ g * θ g' := fun g g' => by simp only [θ, a5, map_mul]; ring
  have t3 : θ (A.x (ofAdd 1)) = 0 := by simp only [θ, a2]; ring
  have t4 : θ (A.y (ofAdd 1)) = 1 := by simp only [θ, a3]; linear_combination -hcm
  have t5 : θ q = (u - 1) * φ q := by simp [θ, freePair_character_eq_one_of_exponents A ψ hψ q q1 q2]
  have hn : ∀ w : ℂ_[p], w ^ p ^ n = 1 → ‖w‖ ≤ 1 := fun w hw =>
    ((pow_eq_one_iff_of_nonneg (norm_nonneg w) hp).1 (by rw [← norm_pow, hw, norm_one])).le
  have hi : ∀ w : ℂ_[p], w ^ p ^ n = 1 → IsIntegral ℚ_[p] w := fun w hw =>
    IsIntegral.of_pow (Nat.pos_of_ne_zero hp) (by rw [hw]; exact isIntegral_one)
  constructor
  · have := norm_cocycle_le_norm_character_sub_one A ψ hψ θ t1 t2 t3 t4 (a2 ▸ hn u hu) (a3 ▸ hn v hv) q q2
    rw [t5, a2, norm_mul] at this
    exact (mul_le_iff_le_one_right (norm_pos_iff.2 h2)).1 this
  · let S := Algebra.adjoin ℚ_[p] ({u, v} : Set ℂ_[p])
    have hf : Module.Finite ℚ_[p] S := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.toFinite _) (by
      rintro w (rfl | rfl); exacts [hi _ hu, hi _ hv])
    have hf' : FiniteDimensional ℚ_[p] (Subalgebra.toSubmodule S) := hf
    have hcl : IsClosed (S.toSubring : Set ℂ_[p]) := Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule S)
    have hus : u ∈ S := Algebra.subset_adjoin (by simp)
    have hvs : v ∈ S := Algebra.subset_adjoin (by simp)
    have hm : θ q ∈ S := (freePair_character_cocycle_mem_subring A ψ hψ θ t1 t2 t3 t4 S.toSubring hcl (a2 ▸ hus) (a3 ▸ hvs) q).2
    have hinv : (u - 1)⁻¹ ∈ S := S.inv_mem_of_algebraic (x := ⟨u - 1, S.sub_mem hus S.one_mem⟩) ((hi u hu).sub isIntegral_one).isAlgebraic
    have := S.mul_mem hinv hm
    rwa [t5, inv_mul_cancel_left₀ h2] at this

theorem exponents_map_commutator_eq_one (A : FreePair₂ p P) (σ : P →* P) : A.ex (σ A.cm) = 1 ∧ A.ey (σ A.cm) = 1 := by
  constructor <;> simp [FreePair₂.cm]
end

theorem padic_log_characters : FreePairRootsOfUnityLemma := by
  intro p _ P _ _ _ A n u v hu hv h1
  refine ⟨exists_cocycle_of_rootsOfUnity_freePair A n u v hu hv h1, fun φ hφ => ⟨norm_cocycle_le_one_and_mem_adjoin A n u v hu hv h1 φ hφ, fun b f φ' hb hφ' => ?_⟩⟩
  have B := norm_cocycle_le_one_and_mem_adjoin A n u v hu hv h1 φ hφ
  obtain ⟨ψ, a1, a2, a3, a4, a5, a6⟩ := hφ
  have hψ : Continuous ψ := a1.continuous
  have cx : Continuous (ψ.comp A.x.toMonoidHom) := hψ.comp A.x.continuous_toFun
  have cy' : Continuous (ψ.comp A.y.toMonoidHom) := hψ.comp A.y.continuous_toFun
  have vx : ψ (A.x (ofAdd (b.2 : ℤ_[p]))) = u ^ (PadicInt.toZModPow n (b.2 : ℤ_[p])).val := by
    rw [← a2]; exact character_ofAdd_eq_pow_toZModPow_val _ cx n (by rw [← a2] at hu; exact hu) _
  have vy : ψ (A.y (ofAdd (b.2 : ℤ_[p]))) = v ^ (PadicInt.toZModPow n (b.2 : ℤ_[p])).val := by
    rw [← a3]; exact character_ofAdd_eq_pow_toZModPow_val _ cy' n (by rw [← a3] at hv; exact hv) _
  have h1' : u ^ (PadicInt.toZModPow n (b.2 : ℤ_[p])).val ≠ 1 := by
    intro H
    have := character_ofAdd_mul_eq_one _ cx (b.2 : ℤ_[p]) (vx.trans H) (b.2⁻¹ : ℤ_[p]ˣ)
    rw [Units.mul_inv] at this
    exact h1 (a2.symm.trans this)
  have B' := norm_cocycle_le_one_and_mem_adjoin A n _ _ (by rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]) (by rw [← pow_mul, mul_comm, pow_mul, hv, one_pow]) h1' φ' hφ'
  obtain ⟨ψ', c1, c2, c3, c4, c5, c6⟩ := hφ'
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  have hψ' : Continuous ψ' := c1.continuous
  have he : ∀ g, ψ (b.1 g) = ψ' g := freePair_character_ext A (ψ.comp b.1.toMonoidHom) ψ' (hψ.comp b1) hψ'
    (by change ψ (b.1 _) = _; rw [b4, mul_one, vx, c2])
    (by change ψ (b.1 _) = _; rw [b5, mul_one, map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul, vy, c3])
  let η : P → ℂ_[p] := fun g => φ (b.1 g) - φ (b.1 A.cm) * φ' g
  have e1 : Continuous η := (a4.comp b1).sub (continuous_const.mul c4)
  have e2 : ∀ g g', η (g * g') = η g + ψ' g * η g' := fun g g' => by simp only [η, map_mul, a5, c5, he]; ring
  have e3 : η A.cm = 0 := by simp [η, c6]
  have hcm := e3.symm.trans (cocycle_apply_commutator₂ ψ' η e2 (A.x (ofAdd 1)) (A.y (ofAdd 1)))
  have key : ∀ q, A.ex q = 1 → A.ey q = 1 → φ (b.1 q) = φ (b.1 A.cm) * φ' q := by
    intro q q1 q2
    have := freePair_cocycle_eq_zero A ψ' (fun g => (ψ' (A.x (ofAdd 1)) - 1) * η g - η (A.x (ofAdd 1)) * (ψ' g - 1)) (by fun_prop)
      (fun g g' => by simp only [e2, map_mul]; ring) (by ring) (by linear_combination -hcm) q
    rw [freePair_character_eq_one_of_exponents A ψ' hψ' q q1 q2, sub_self, mul_zero, sub_zero, c2] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1'))
  refine ⟨?_, key⟩
  have k1 := exponents_map_commutator_eq_one A b.1.toMonoidHom
  have k2 := exponents_map_commutator_eq_one A b.1.symm.toMonoidHom
  have n1 : ‖φ (b.1 A.cm)‖ ≤ 1 := (B _ k1.1 k1.2).1
  have n2 : ‖φ' (b.1.symm A.cm)‖ ≤ 1 := (B' _ k2.1 k2.2).1
  have n3 : φ (b.1 (b.1.symm A.cm)) = φ (b.1 A.cm) * φ' (b.1.symm A.cm) := key _ k2.1 k2.2
  rw [MulEquiv.apply_symm_apply, a6] at n3
  refine le_antisymm n1 ?_
  have n4 : 1 = ‖φ (b.1 A.cm)‖ * ‖φ' (b.1.symm A.cm)‖ := by rw [← norm_mul, ← n3, norm_one]
  exact n4.le.trans (mul_le_of_le_one_right (norm_nonneg _) n2)
end ProPGrothendieck.MeasureValuedCocycles
