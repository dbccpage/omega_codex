import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition exists_padicInt_of_compatible_residues₂ isLocallyConstant_toZModPow₉ continuous_of_isLocallyConstant_toZModPow₂ map_apply_ofAdd_eq_conj_of_one continuous_hom_ext_of_topological_generators)
variable {p : ℕ} [Fact p.Prime]
private theorem exists_one_add_pow_eq_add_sq_mul₃ (x : ℤ_[p]) (n : ℕ) : ∃ z, (1 + x) ^ n = 1 + n * x + x ^ 2 * z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih => obtain ⟨z, h⟩ := ih; exact ⟨n + z + x * z, by rw [pow_succ, h]; push_cast; ring⟩
theorem isOfFinOrder_of_continuous_trivial_on_family {G W : Type} [Group G] [TopologicalSpace G] [Pf G] {χ : G →* ℤ_[p]ˣ} {J : W → Subgroup G} (hA : ArithmeticCharacterCondition χ J) (ν : G →* ℤ_[p]ˣ) (hν : Continuous ν)
    (h : ∀ w, ∀ g ∈ J w, ν g = 1) (x : G) : IsOfFinOrder (ν x) := by
  have p0 (k : ℕ) : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hc : Continuous fun g => (ν g : ℤ_[p]) := Units.continuous_val.comp hν
  have dv (k : ℕ) (a b : ℤ_[p]) : PadicInt.toZModPow k a = PadicInt.toZModPow k b ↔ (p : ℤ_[p]) ^ k ∣ a - b := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  let U : OpenSubgroup G := ⟨((PadicInt.toZModPow (p := p) 2).toMonoidHom.comp ((Units.coeHom _).comp ν)).ker, ((isLocallyConstant_toZModPow₉ 2).comp_continuous hc).isOpen_fiber 1⟩
  have st (k : ℕ) (y : ℤ_[p]) : ∃ z : ℤ_[p], (1 + (p : ℤ_[p]) ^ (k + 2) * y) ^ p = 1 + (p : ℤ_[p]) ^ (k + 1 + 2) * (y * (1 + (p : ℤ_[p]) ^ (k + 1) * z)) := by
    obtain ⟨z, h⟩ := exists_one_add_pow_eq_add_sq_mul₃ ((p : ℤ_[p]) ^ (k + 2) * y) p
    exact ⟨y * z, by rw [h]; ring⟩
  have e (k : ℕ) (g : U) : ∃ y : ℤ_[p], (ν g : ℤ_[p]) ^ p ^ k = 1 + p ^ (k + 2) * y := by
    induction k with
    | zero =>
      obtain ⟨y, hy⟩ := (dv 2 (ν g) 1).1 (by rw [map_one]; exact g.2)
      exact ⟨y, by rw [← hy]; simp⟩
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨z, hz⟩ := st k y
      exact ⟨_, by rw [pow_succ, pow_mul, hy, hz]⟩
  choose Y hY using e
  have un (k g y) (h : (ν g.1 : ℤ_[p]) ^ p ^ k = 1 + p ^ (k + 2) * y) : Y k g = y :=
    mul_left_cancel₀ (p0 _) (add_left_cancel ((hY k g).symm.trans h))
  have sY (k g) : ∃ z, Y (k + 1) g = Y k g * (1 + p ^ (k + 1) * z) := by
    obtain ⟨z, hz⟩ := st k (Y k g)
    exact ⟨z, un _ _ _ (by rw [pow_succ, pow_mul, hY, hz])⟩
  have cY (k) : Continuous (Y k) := by
    have := ((by fun_prop : Continuous fun y : ℤ_[p] => 1 + (p : ℤ_[p]) ^ (k + 2) * y).isClosedEmbedding
      fun a b h => mul_left_cancel₀ (p0 _) (add_left_cancel h)).isInducing
    rw [this.continuous_iff]
    exact ((hc.comp continuous_subtype_val).pow (p ^ k)).congr fun g => hY k g
  have lim (g) := exists_padicInt_of_compatible_residues₂ (fun k => PadicInt.toZModPow k (Y k g)) fun k k' hk => by
    rw [ZMod.castHom_apply, PadicInt.cast_toZModPow _ _ hk]
    induction k', hk using Nat.le_induction with
    | base => rfl
    | succ k' hk ih =>
      obtain ⟨z, hz⟩ := sY k' g
      rw [← ih, dv, hz]
      exact (pow_dvd_pow _ hk).trans ⟨Y k' g * p * z, by ring⟩
  choose l hl using lim
  let ψ : U →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun g => ofAdd (l g)) fun a b => by
    rw [← ofAdd_add]
    refine congrArg _ (PadicInt.ext_of_toZModPow.1 fun k => ?_)
    rw [map_add, hl, hl, hl, ← map_add, dv, un k (a * b) (Y k a + Y k b + p ^ (k + 2) * Y k a * Y k b) (by
      change (ν (a.1 * b.1) : ℤ_[p]) ^ _ = _
      rw [map_mul, Units.val_mul, mul_pow, hY, hY]; ring)]
    exact ⟨p ^ 2 * Y k a * Y k b, by ring⟩
  have hψ := hA.2.2 U ψ (continuous_ofAdd.comp (continuous_of_isLocallyConstant_toZModPow₂ l fun k => by simp only [hl]; exact (isLocallyConstant_toZModPow₉ k).comp_continuous (cY k))) fun w g hg =>
    congrArg ofAdd (PadicInt.ext_of_toZModPow.1 fun k => by rw [hl, un k g 0 (by simp [h w g hg])])
  have z (g : U) : ν g = 1 := by
    have a (k) : Y k g ∣ Y 0 g := by
      induction k with
      | zero => rfl
      | succ k ih =>
        obtain ⟨z, hz⟩ := sY k g
        rw [hz, IsUnit.mul_right_dvd]
        · exact ih
        · simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(p ^ (k + 1) * z)) (by
            rw [← IsLocalRing.mem_maximalIdeal, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
            exact ⟨-(p ^ k * z), by ring⟩)
    have l0 : l g = 0 := DFunLike.congr_fun hψ g
    have : Y 0 g = 0 := PadicInt.ext_of_toZModPow.1 fun k => by
      have := hl g k
      rw [l0, eq_comm, dv, sub_zero] at this
      rw [dv, sub_zero]; exact this.trans (a k)
    have := hY 0 g
    ext; simpa [‹Y 0 g = 0›] using this
  have : Finite (G ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := U.toSubgroup) Subgroup.index_ne_zero_of_finite x
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, by rw [← map_pow]; exact z ⟨_, hn⟩⟩
end ProPGrothendieck.OrbifoldSurfaceGroup
