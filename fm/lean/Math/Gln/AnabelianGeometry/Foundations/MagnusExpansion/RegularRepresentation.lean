import Gln.AnabelianGeometry.Foundations.MagnusExpansion.PGroupUnipotent

namespace PadicSections
namespace MagnusFiltration

noncomputable def StepReg.reg (p : ℕ) (Q : Type) [Group Q] :
    Q →* Module.End (ZMod p) (Q → ZMod p) where
  toFun g := LinearMap.funLeft (ZMod p) (ZMod p) (fun h => g⁻¹ * h)
  map_one' := LinearMap.ext fun v => funext fun h => by simp [LinearMap.funLeft_apply]
  map_mul' g g' := LinearMap.ext fun v => funext fun h => by
    simp [LinearMap.funLeft_apply, mul_assoc]

theorem StepReg.reg_apply (p : ℕ) {Q : Type} [Group Q] (g : Q) (v : Q → ZMod p) (h : Q) :
    StepReg.reg p Q g v h = v (g⁻¹ * h) := rfl

theorem StepReg.reg_eq_one (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] (g : Q)
    (h : StepReg.reg p Q g = 1) : g = 1 := by
  classical
  by_contra hg
  have := congrFun (LinearMap.congr_fun h (Pi.single 1 1)) g
  rw [StepReg.reg_apply, inv_mul_cancel, Module.End.one_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hg] at this
  exact one_ne_zero this

noncomputable def StepReg.truncatedRingLift (p : ℕ) {X : Type} (wt : X → ℕ) (n : ℕ) {E : Type} [Ring E]
    [Algebra (ZMod p) E] (y : X → E)
    (hy : ∀ l : List X, n ≤ (l.map wt).sum → (l.map y).prod = 0) : Trunc p wt n →+* E :=
  RingQuot.lift ⟨(FreeAlgebra.lift ℤ y).toRingHom, fun a b h => by
    obtain ⟨hb, k, l, hl, ha⟩ := h
    subst hb
    subst ha
    change FreeAlgebra.lift ℤ y ((p : FreeAlgebra ℤ X) ^ k * (l.map (FreeAlgebra.ι ℤ)).prod) =
      FreeAlgebra.lift ℤ y 0
    have e : (FreeAlgebra.lift ℤ y ∘ FreeAlgebra.ι ℤ) = y :=
      funext fun i => FreeAlgebra.lift_ι_apply _ _
    rw [map_zero, map_mul, map_pow, map_natCast, map_list_prod, List.map_map, e]
    cases k with
    | zero => rw [pow_zero, one_mul]; exact hy l (by simpa using hl)
    | succ k =>
      rw [← map_natCast (algebraMap (ZMod p) E) p, ZMod.natCast_self, map_zero,
        zero_pow (Nat.succ_ne_zero k), zero_mul]⟩

theorem StepReg.truncatedLift_X (p : ℕ) {X : Type} (wt : X → ℕ) (n : ℕ) {E : Type} [Ring E]
    [Algebra (ZMod p) E] (y : X → E)
    (hy : ∀ l : List X, n ≤ (l.map wt).sum → (l.map y).prod = 0) (i : X) :
    StepReg.truncatedRingLift p wt n y hy (Trunc.X p wt n i) = y i := by
  unfold StepReg.truncatedRingLift Trunc.X
  rw [RingQuot.lift_mkRingHom_apply]
  exact FreeAlgebra.lift_ι_apply _ _

theorem StepReg.len {X : Type} (wt : X → ℕ) (M N : ℕ) (hM : ∀ i, wt i ≤ M) (l : List X)
    (h : N * (M + 1) ≤ (l.map wt).sum) : N ≤ l.length := by
  have h2 : (l.map wt).sum ≤ l.length * (M + 1) := by
    have := List.sum_le_card_nsmul (l.map wt) (M + 1) (by
      intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact (hM i).trans (Nat.le_succ M))
    simpa using this
  exact Nat.le_of_mul_le_mul_right (h.trans h2) (Nat.succ_pos M)

end MagnusFiltration
end PadicSections
