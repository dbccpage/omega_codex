import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.Algebra.Field.ZMod
set_option autoImplicit false
namespace ArtinGaloisProofs.LocalNonInvariantCharacter

variable {Γ L : Type*} [Group Γ] [Field L]

theorem gen_pow {p : ℕ} [Fact p.Prime] (x y : Multiplicative (ZMod p)) (hx : x ≠ 1) :
    ∃ j : ℕ, y = x ^ j := by
  have hx' : Multiplicative.toAdd x ≠ 0 := hx
  refine ⟨(Multiplicative.toAdd y * (Multiplicative.toAdd x)⁻¹).val, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  exact (inv_mul_cancel_right₀ hx' _).symm

theorem comm_one {p : ℕ} [Fact p.Prime] (f : Γ →* Multiplicative (ZMod p)) (ψ : Γ → L)
    (hmul : ∀ a b, f a = 1 → f b = 1 → ψ (a * b) = ψ a * ψ b)
    (hne : ∀ a, f a = 1 → ψ a ≠ 0)
    (hconj : ∀ g a, f a = 1 → ψ (g * a * g⁻¹) = ψ a) (a b : Γ) :
    ψ (a * b * a⁻¹ * b⁻¹) = 1 := by
  have h1 : ψ 1 = 1 := by
    have e := hmul 1 1 (map_one f) (map_one f)
    rw [one_mul] at e
    have := hne 1 (map_one f)
    field_simp at e
    exact e.symm
  have hinv : ∀ m, f m = 1 → ψ m * ψ m⁻¹ = 1 := fun m hm => by
    rw [← hmul m m⁻¹ hm (by rw [map_inv, hm, inv_one]), mul_inv_cancel, h1]
  have key : ∀ m c, f m = 1 → ψ (m * c * m⁻¹ * c⁻¹) = 1 := fun m c hm => by
    have e1 : f (c * m⁻¹ * c⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, map_inv, hm, inv_one, mul_one, mul_inv_cancel]
    rw [show m * c * m⁻¹ * c⁻¹ = m * (c * m⁻¹ * c⁻¹) by group, hmul _ _ hm e1,
      hconj c m⁻¹ (by rw [map_inv, hm, inv_one]), hinv m hm]
  by_cases ha : f a = 1
  · exact key a b ha
  obtain ⟨j, hj⟩ := gen_pow (f a) (f b) ha
  set m := (a ^ j)⁻¹ * b with hm
  have fm : f m = 1 := by rw [hm, map_mul, map_inv, map_pow, hj, inv_mul_cancel]
  have hb : b = a ^ j * m := by rw [hm, mul_inv_cancel_left]
  have e2 : f (a * m * a⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, fm, mul_one, mul_inv_cancel]
  have e3 : f (a * m * a⁻¹ * m⁻¹) = 1 := by rw [map_mul, e2, map_inv, fm, inv_one, mul_one]
  rw [hb, show a * (a ^ j * m) * a⁻¹ * (a ^ j * m)⁻¹ = a ^ j * (a * m * a⁻¹ * m⁻¹) * (a ^ j)⁻¹ by
      rw [← mul_assoc a (a ^ j), ← pow_succ', pow_succ]; group,
    hconj _ _ e3, hmul _ _ e2 (by rw [map_inv, fm, inv_one]), hconj a m fm, hinv m fm]

theorem closure_one [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace L] [T1Space L]
    {p : ℕ} [Fact p.Prime] (f : Γ →* Multiplicative (ZMod p)) (ψ : Γ → L)
    (hmul : ∀ a b, f a = 1 → f b = 1 → ψ (a * b) = ψ a * ψ b)
    (hne : ∀ a, f a = 1 → ψ a ≠ 0)
    (hconj : ∀ g a, f a = 1 → ψ (g * a * g⁻¹) = ψ a)
    (hcl : IsClosed {g : Γ | f g = 1}) (hc : ContinuousOn ψ {g | f g = 1}) :
    ∀ γ ∈ (commutator Γ).topologicalClosure, ψ γ = 1 := by
  have h1 : ψ 1 = 1 := by
    have e := hmul 1 1 (map_one f) (map_one f)
    rw [one_mul] at e
    have := hne 1 (map_one f)
    field_simp at e
    exact e.symm
  let S : Subgroup Γ :=
    { carrier := {g | f g = 1 ∧ ψ g = 1}
      mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul, ha.1, hb.1, mul_one],
        by rw [hmul a b ha.1 hb.1, ha.2, hb.2, mul_one]⟩
      one_mem' := ⟨map_one f, h1⟩
      inv_mem' := fun {a} ha => by
        have fi : f a⁻¹ = 1 := by rw [map_inv, ha.1, inv_one]
        refine ⟨fi, ?_⟩
        have := hmul a a⁻¹ ha.1 fi
        rw [mul_inv_cancel, h1, ha.2, one_mul] at this
        exact this.symm }
  have hS : IsClosed (S : Set Γ) := by
    have := hc.preimage_isClosed_of_isClosed hcl (isClosed_singleton (x := (1 : L)))
    convert this using 1
    ext g; exact Iff.rfl
  have hle : commutator Γ ≤ S := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (f a) (f b)]
      group
    · rw [commutatorElement_def]; exact comm_one f ψ hmul hne hconj a b
  intro γ hγ
  exact (Subgroup.topologicalClosure_minimal _ hle hS hγ).2

end ArtinGaloisProofs.LocalNonInvariantCharacter
