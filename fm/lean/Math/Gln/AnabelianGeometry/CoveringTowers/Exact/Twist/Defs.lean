import Gln.AnabelianGeometry.CoveringTowers.Exact.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist

open Matrix

variable {p g n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} (ρ : FullRepresentation p g G)
  (Φ : Extension (SurfaceGroup p g) G)

structure Setting : Prop where
  genus : 2 ≤ g
  prime : 4 * g - 1 ≤ p
  liesOver : Φ.LiesOver ρ

structure IsIntegralOn (V : Family p Φ.group) : Prop where
  character : ∀ (N : Subgroup Φ.group) [N.Normal], IsOpenIn N Φ.kernel →
    ∃ (n : ℕ) (r : Φ.group →ₜ* Matrix (Fin n) (Fin n) (PadicAlgCl p)),
      (∀ x ∈ N, r x = 1) ∧ ∀ e, V N e = (r e).trace
  invariants : ∀ (N' N : Subgroup Φ.group) [N'.Normal] [N.Normal], IsOpenIn N' Φ.kernel → N' ≤ N →
    N ≤ Φ.kernel → V N = eigenspaceTrace (V N') N' (1 : N →* PadicAlgCl p)
  deck : ∀ (N : Subgroup Φ.group) [N.Normal], IsOpenIn N Φ.kernel → ∀ x ∈ Φ.kernel,
    (x ∈ N → V N x = 2 + (2 * g - 2) * N.relIndex Φ.kernel) ∧ (x ∉ N → V N x = 2)
  abelian : ∀ (N : Subgroup Φ.group) [N.Normal], IsOpenIn N Φ.kernel →
    derived Φ.kernel 1 ≤ N → V N = homologyTrace p N
  congruence : ∀ (N : Subgroup Φ.group) [N.Normal], IsOpenIn N Φ.kernel → ∀ e : Φ.group,
    ∃ a : ℤ_[p], V N e = algebraMap ℚ_[p] _ (1 + ρ.multiplier (Φ.proj e) +
      Nat.card ↥(Φ.kernel.map (QuotientGroup.mk' N) ⊓ .centralizer {(e : Φ.group ⧸ N)}) * a : ℤ_[p])

structure IsTwist (V : Family p Φ.group) : Prop extends IsIntegralOn ρ Φ V where
  germ : ∀ (N : Subgroup Φ.group) [N.Normal], IsOpenIn N Φ.kernel → ∀ᶠ c in large p Φ.group,
    ∀ (N₁ : Subgroup Φ.group) [N₁.Normal], IsOpenIn N₁ Φ.kernel → N ⊓ derived Φ.kernel 1 ≤ N₁ →
      ∀ x ∈ Φ.kernel, V N₁ (x * c) = homologyTrace p N₁ (x * c)

variable {Φ}

def lefschetz (V : Family p Φ.group) : Family p Φ.group := fun N e =>
  V N e - 1 - algebraMap ℚ_[p] _ (ρ.multiplier (Φ.proj e) : ℤ_[p])

def pairing (V : Family p Φ.group) (N : Subgroup Φ.group) (f : Φ.kernel → PadicAlgCl p) (e : Φ.group) :
    PadicAlgCl p :=
  (N.relIndex Φ.kernel : PadicAlgCl p)⁻¹ *
    ∑ᶠ x : Φ.kernel ⧸ N.subgroupOf Φ.kernel, f x.out * V N (x.out * e)

def memberTrace (V : Family p Φ.group) (θ : Φ.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p))
    (B : Matrix (Fin n) (Fin n) (PadicAlgCl p)) : Φ.group → PadicAlgCl p :=
  pairing V (θ.ker.map Φ.kernel.subtype).normalCore fun x => (θ x * B).trace

def fixer {A : Type*} (f : Φ.kernel → A) : Subgroup Φ.group where
  carrier := {e | ∀ x, f (MulAut.conjNormal e x) = f x}
  one_mem' x := by rw [map_one]; rfl
  mul_mem' ha hb x := by rw [map_mul, MulAut.mul_apply, ha, hb]
  inv_mem' ha x := by rw [← ha, map_inv, MulAut.apply_inv_self]

def intertwiners (θ : Φ.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)) :
    Subgroup (Φ.group × GL (Fin n) (PadicAlgCl p)) where
  carrier := {a | ∀ x, θ (MulAut.conjNormal a.1 x) * a.2.1 = a.2.1 * θ x}
  one_mem' x := by simp only [Prod.fst_one, map_one, MulAut.one_apply, Prod.snd_one, Units.val_one,
    mul_one, one_mul]
  mul_mem' {a b} ha hb x := by
    rw [Prod.fst_mul, Prod.snd_mul, Units.val_mul, map_mul, MulAut.mul_apply, ← mul_assoc, ha,
      mul_assoc, hb, mul_assoc]
  inv_mem' {a} ha x := by
    rw [Prod.fst_inv, Prod.snd_inv, Units.mul_inv_eq_iff_eq_mul, mul_assoc,
      Units.eq_inv_mul_iff_mul_eq, ← ha, map_inv, MulAut.apply_inv_self]

def twistBy {Q : Type} [Group Q] (χ : Q →* PadicAlgCl p)
    (θ : Q →* Matrix (Fin n) (Fin n) (PadicAlgCl p)) : Q →* Matrix (Fin n) (Fin n) (PadicAlgCl p) where
  toFun x := χ x • θ x
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, map_mul, smul_mul_smul_comm]

structure IsRegularType (θ : Φ.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)) : Prop where
  isOpen : IsOpen (θ.ker : Set Φ.kernel)
  one_lt : 1 < n
  span : Submodule.span (PadicAlgCl p) (Set.range θ) = ⊤
  irreducible : IsIrreducibleCharacter (fixer θ ⊓ (ρ.hom.comp Φ.proj).toMonoidHom.ker) ((2 * g - 2) * n)
    (memberTrace (homologyTrace p) θ 1)

variable (Φ)

def SpanStep : Prop :=
  ∀ (N : Subgroup Φ.group) [N.Normal], IsOpenIn N Φ.kernel → ∀ s ∈ large p Φ.group,
    ∀ᶠ χ : Φ.kernel →* PadicAlgCl p in Filter.cofinite, IsOpen (χ.ker : Set Φ.kernel) →
      ∃ R : ↥(fixer χ ⊓ fixer (QuotientGroup.mk' (N.subgroupOf Φ.kernel))) →*
          Matrix (Fin (2 * g - 2)) (Fin (2 * g - 2))
            (MonoidAlgebra (PadicAlgCl p) (Φ.kernel ⧸ N.subgroupOf Φ.kernel)),
        (∀ c i j y, ‖(R c i j).coeff y‖ ≤ p) ∧
        (∀ i j y, ∃ a : ↥(fixer χ ⊓ fixer (QuotientGroup.mk' (N.subgroupOf Φ.kernel))) →₀ PadicAlgCl p,
          (∀ c ∈ a.support, c.1 ∈ s ∧ ‖a c‖ ≤ p) ∧
            a.sum (fun c t => t • R c) = Matrix.single i j (MonoidAlgebra.of _ _ y)) ∧
        ∀ (n : ℕ) (θ : Φ.kernel ⧸ N.subgroupOf Φ.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)) c,
          (MonoidAlgebra.lift (PadicAlgCl p) _ _ θ (R c).trace).trace =
            memberTrace (homologyTrace p) (twistBy χ (θ.comp (QuotientGroup.mk' _))) 1 c

def GrowthStep : Prop :=
  ∀ V, IsTwist ρ Φ V → ∀ (v : Φ.kernel →ₜ* Multiplicative ℤ_[p]), v ≠ 1 → ∀ e ∈ fixer v,
    ∀ (N : Subgroup Φ.group) [N.Normal], IsOpenIn N Φ.kernel → ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, 0 < j ∧
      ∀ x ∈ Φ.kernel, ‖V N (x * e ^ j) - homologyTrace p N (x * e ^ j)‖ ≤ ε * ‖(j : ℚ_[p])‖

def CohomologyStep : Prop :=
  ∀ (n : ℕ) (θ : Φ.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)), IsOpen (θ.ker : Set Φ.kernel) →
    1 < n → Submodule.span (PadicAlgCl p) (Set.range θ) = ⊤ →
    HasIrreducibleMember ρ Φ (contragredient θ) → IsRegularType ρ θ

def ScalarStep : Prop :=
  ∀ V, IsTwist ρ Φ V → ∀ (n : ℕ) (θ : Φ.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)),
    IsRegularType ρ θ → ∃ ω : intertwiners θ →* PadicAlgCl p, ∀ a : intertwiners θ,
      memberTrace V θ a.1.2 a.1.1 = ω a * memberTrace (homologyTrace p) θ a.1.2 a.1.1

def OrderStep : Prop :=
  ∀ V, IsTwist ρ Φ V → ∀ (n : ℕ) (θ : Φ.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)),
    IsRegularType ρ θ → ∀ a ∈ intertwiners θ, ∃ ω : PadicAlgCl p, IsOfFinOrder ω ∧
      memberTrace V θ a.2 a.1 = ω * memberTrace (homologyTrace p) θ a.2 a.1

def MassStep : Prop :=
  3 ≤ g → Φ.IsAsymmetric ρ → ∀ V, IsTwist ρ Φ V → ∀ e : Φ.group, IsGeneral ρ (Φ.proj e) →
    ∀ (N : Subgroup Φ.group) [N.Normal], IsOpenIn N Φ.kernel →
      ∃ N₁ ≤ N, N₁.Normal ∧ IsOpenIn N₁ Φ.kernel ∧ ∀ x ∈ Φ.kernel,
        lefschetz ρ V N₁ (x * e) ^ (p - 1) = lefschetz ρ (homologyTrace p) N₁ (x * e) ^ (p - 1)

def EqualityStep : Prop :=
  3 ≤ g → Φ.IsAsymmetric ρ → (∃ γ, ¬ IsOfFinOrder (ρ.multiplier γ)) → ∀ V, IsTwist ρ Φ V →
    HasNonzeroWeights Φ V → ∀ (N : Subgroup Φ.group) [N.Normal], IsOpenIn N Φ.kernel →
      V N = homologyTrace p N

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist
