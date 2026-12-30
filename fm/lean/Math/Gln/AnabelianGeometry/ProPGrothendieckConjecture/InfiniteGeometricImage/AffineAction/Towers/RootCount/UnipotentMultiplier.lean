import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.IR ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {V : Subgroup Y.Q} {u : MulAut Y.Q}
theorem hasMultiplier_one_of_unipotent (oV : IsOpen (V : Set Y.Q)) (cu : Continuous u) (ku : ∀ y, u y ∈ V ↔ y ∈ V) {N} (lg : IsUnipotentLogarithm V u N) : HasMultiplier₂ u 1 := by
  obtain ⟨I, pa⟩ := SO.U.exists_isIntersectionPairingFamily intersection_numbers_exist Y
  obtain ⟨i1, i2, i3, -, -⟩ := pa V oV
  obtain ⟨q, hq⟩ := SO.U.exists_hasMultiplier_of_continuous pa cu
  have ke : IsOpenInvariant u V := ⟨oV, ku⟩
  replace i3 := i3 u q hq ke
  let Δ : (Y.Q → ℤ_[p]) → Y.Q → ℤ_[p] := fun l => l ∘ u - l
  have hoΔ : ∀ l, IsZeroExtendedHom V l → IsZeroExtendedHom V (Δ l) := fun l a => Ho_of_mem_span (R := ℤ_[p]) (Submodule.sub_mem _ (Submodule.subset_span (isForm_comp_of_isOpenInvariant a cu ke)) (Submodule.subset_span a))
  have hoI : ∀ j l, IsZeroExtendedHom V l → IsZeroExtendedHom V (Δ^[j] l) := fun j => by
    induction j with
    | zero => exact fun _ a => a
    | succ j i => exact fun l a => i _ (hoΔ l a)
  obtain ⟨m, g, -⟩ := lg
  have cz : ∀ j (l : Y.Q → ℤ_[p]), ((pb u - 1) ^ j) (zC p ∘ l) = zC p ∘ (Δ^[j] l) := fun j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j i =>
      intro l
      rw [pow_succ, Module.End.mul_apply, Function.iterate_succ_apply, ← i]
      exact congrArg _ (funext fun y => (map_sub (zC p) _ _).symm)
  have nl : ∀ l, IsZeroExtendedHom V l → Δ^[m] l = 0 := fun l a => funext fun y => zC_injective ((congrFun ((cz m l).symm.trans (g _ (isForm_padicComplex_comp a))) y).trans (map_zero _).symm)
  obtain ⟨h, x, l, sf, b⟩ := exists_surface_generators_dual_basis Y oV
  let i : Fin h ⊕ Fin h := .inl ⟨0, by have := sf.1; omega⟩
  have ex : ∃ j, Δ^[j] (l i) = 0 := ⟨m, nl _ (b.1 i).1⟩
  classical
  obtain ⟨k, hk⟩ : ∃ k, Nat.find ex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun z => by
    have := Nat.find_spec ex
    rw [z] at this
    have e := (b.1 i).2.2 i
    rw [if_pos rfl] at e
    exact one_ne_zero (α := ℤ_[p]) (e.symm.trans (congrFun this (x i)))
  have l0 : Δ^[k] (l i) ≠ 0 := Nat.find_min ex (by omega)
  have f0 : Δ (Δ^[k] (l i)) = 0 := by
    rw [← Function.iterate_succ_apply' Δ]
    have := Nat.find_spec ex
    rwa [hk] at this
  obtain ⟨y₀, my, e₀⟩ := (i1 _).1 (hoI k _ (b.1 i).1)
  rw [← e₀] at l0 f0
  have fx : ∀ z, I V y₀ (u z) = I V y₀ z := fun z => sub_eq_zero.1 (congrFun f0 z)
  have s1 : ∀ z, I V (u y₀) z = q * I V y₀ z := fun z => by
    obtain ⟨z, rfl⟩ := u.surjective z
    rw [i3, fx]
  have s2 : ∀ l, IsZeroExtendedHom V l → Δ l y₀ = (q - 1) * l y₀ := fun l a => by
    obtain ⟨z, -, rfl⟩ := (i1 l).1 a
    show I V z (u y₀) - I V z y₀ = _
    rw [i2 z, s1, i2 z y₀]; ring
  have s3 : ∀ j l, IsZeroExtendedHom V l → Δ^[j] l y₀ = ((q : ℤ_[p]) - 1) ^ j * l y₀ := fun j => by
    induction j with
    | zero => exact fun _ _ => by simp
    | succ j i => exact fun l a => by rw [Function.iterate_succ_apply, i _ (hoΔ l a), s2 l a, pow_succ, mul_assoc]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 l0
  have mz : z ∈ V := by_contra fun n => hz (((i1 _).2 ⟨y₀, my, rfl⟩).2.1 z n)
  have a := s3 m _ ((i1 _).2 ⟨z, mz, rfl⟩)
  rw [nl _ ((i1 _).2 ⟨z, mz, rfl⟩)] at a
  have q1 : (q : ℤ_[p]) = 1 := sub_eq_zero.1 (eq_zero_of_pow_eq_zero ((mul_eq_zero.1 a.symm).resolve_right (by rw [i2]; exact neg_ne_zero.2 hz)))
  exact (Units.ext q1 : q = 1) ▸ hq
end ProPGrothendieck.SO.A.B
