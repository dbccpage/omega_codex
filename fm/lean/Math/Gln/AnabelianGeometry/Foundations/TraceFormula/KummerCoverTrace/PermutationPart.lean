import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.TraceStatements
import Gln.AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.PermutationTrace

noncomputable section

namespace PadicSections
namespace G
namespace PermutationModuleCharacterPart

def PermutationPartTraceFormula : Prop :=
  ∀ (R : Type) [Field R] (X : Type) [Fintype X] [DecidableEq X] (G : Type) [Group G] [Fintype G]
    (act : G →* Equiv.Perm X) (π : Equiv.Perm X), (∀ g, act g * π = π * act g) →
    ∀ (ch : G →* Rˣ) (c : R) (N₁ : ℕ), 1 ≤ N₁ → c ^ N₁ = 1 → (Fintype.card G : R) ≠ 0 →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module R W) (_ : Module.Finite R W)
      (Ps : Module.End R W),
      Module.finrank R W ≤ Fintype.card X ∧ Ps ^ (N₁ * orderOf π) = 1 ∧
      ∀ m : ℕ, (Fintype.card G : R) * LinearMap.trace R W (Ps ^ m) =
        c ^ m * ∑ g, (ch g : R) * ((Finset.univ.filter fun x => act g ((π ^ m) x) = x).card : R)

section
variable {R X G : Type} [Field R] [Fintype X] [DecidableEq X] [Group G]

def rho (act : G →* Equiv.Perm X) : G →* Module.End R (X → R) where
  toFun g := LinearMap.funLeft R R ⇑(act g)⁻¹
  map_one' := by refine LinearMap.ext fun f => funext fun x => ?_; simp
  map_mul' g h := by
    refine LinearMap.ext fun f => funext fun x => ?_
    simp [Module.End.mul_apply, Equiv.Perm.mul_apply]

def Aop (π : Equiv.Perm X) (m : ℕ) : Module.End R (X → R) := LinearMap.funLeft R R ⇑(π ^ m)

theorem Aop_comm (act : G →* Equiv.Perm X) (π : Equiv.Perm X) (hc : ∀ g, act g * π = π * act g)
    (m : ℕ) (g : G) : Aop (R := R) π m * rho act g = rho act g * Aop π m := by
  have h1 : Commute ((act g)⁻¹) (π ^ m) := ((show Commute (act g) π from hc g).inv_left).pow_right m
  refine LinearMap.ext fun f => funext fun x => ?_
  simp only [Aop, rho, Module.End.mul_apply, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.funLeft_apply]
  congr 1
  have := congrArg (fun p : Equiv.Perm X => p x) h1.eq
  simpa [Equiv.Perm.mul_apply] using this

theorem Aop_pow (π : Equiv.Perm X) (m : ℕ) : Aop (R := R) π 1 ^ m = Aop π m := by
  induction m with
  | zero => ext f x; simp [Aop]
  | succ m ih =>
    rw [pow_succ, ih]
    refine LinearMap.ext fun f => funext fun x => ?_
    simp [Aop, Module.End.mul_apply, pow_succ', Equiv.Perm.mul_apply]

theorem Aop_rho_inv (act : G →* Equiv.Perm X) (π : Equiv.Perm X) (m : ℕ) (g : G) :
    Aop (R := R) π m * rho act g⁻¹ = LinearMap.funLeft R R (fun x => act g ((π ^ m) x)) := by
  refine LinearMap.ext fun f => funext fun x => ?_
  simp [Aop, rho, Module.End.mul_apply, Equiv.Perm.inv_def]

def CharacterEigenfunctions (act : G →* Equiv.Perm X) (ch : G →* Rˣ) : Submodule R (X → R) where
  carrier := {f | ∀ g, rho act g f = (ch g : R) • f}
  add_mem' := by
    intro a b ha hb g
    rw [map_add, ha g, hb g, smul_add]
  zero_mem' := by intro g; simp
  smul_mem' := by
    intro r a ha g
    rw [map_smul, ha g, smul_comm]

theorem Aop_mem (act : G →* Equiv.Perm X) (π : Equiv.Perm X) (hc : ∀ g, act g * π = π * act g)
    (ch : G →* Rˣ) (m : ℕ) : ∀ x ∈ CharacterEigenfunctions act ch, Aop (R := R) π m x ∈ CharacterEigenfunctions act ch := by
  intro x hx g
  show rho act g (Aop π m x) = (ch g : R) • Aop π m x
  rw [← Module.End.mul_apply, ← Aop_comm act π hc, Module.End.mul_apply, hx g, map_smul]

end

theorem perm_of (hp : LFunctionModPrime.CharacterProjectionTrace) : PermutationPartTraceFormula := by
  intro R _ X _ _ G _ _ act π hc ch c N₁ hN₁ hcN hG
  have hA := Aop_mem (R := R) act π hc ch
  have hpow : ∀ m, ((Aop (R := R) π 1).restrict (hA 1)) ^ m = (Aop π m).restrict (hA m) := by
    intro m
    induction m with
    | zero =>
      apply LinearMap.ext; intro x; apply Subtype.ext
      show x.1 = Aop π 0 x.1
      refine funext fun y => ?_
      simp [Aop]
    | succ m ih =>
      rw [pow_succ, ih]
      apply LinearMap.ext; intro x; apply Subtype.ext
      show Aop π m (Aop π 1 x.1) = Aop π (m + 1) x.1
      rw [← Module.End.mul_apply, ← Aop_pow π m, ← Aop_pow π (m + 1), pow_succ]
  refine ⟨CharacterEigenfunctions act ch, inferInstance, inferInstance, inferInstance,
    c • (Aop π 1).restrict (hA 1), ?_, ?_, fun m => ?_⟩
  · exact (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card R).le
  · rw [smul_pow, hpow, pow_mul, hcN, one_pow, one_smul]
    have h1 : π ^ (N₁ * orderOf π) = 1 := by rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    show Aop π (N₁ * orderOf π) x.1 = x.1
    refine funext fun y => ?_
    simp [Aop, h1]
  · have key := hp R (X → R) G (rho act) ch hG (Aop π m) (fun g => Aop_comm act π hc m g)
      (CharacterEigenfunctions act ch) rfl (hA m)
    rw [smul_pow, hpow, map_smul, smul_eq_mul, ← mul_assoc, mul_comm (Fintype.card G : R),
      mul_assoc, ← key]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Aop_rho_inv, PermutationTraceCharacterSum.trace_funLeft_eq_card_fixedPoints]

end PermutationModuleCharacterPart
end G
end PadicSections
