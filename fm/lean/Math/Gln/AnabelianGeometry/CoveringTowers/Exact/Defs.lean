import Gln.AnabelianGeometry.CoveringTowers.Defs
import Gln.AnabelianGeometry.CoveringTowers.Exact.Statement

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Matrix

variable {p g n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} (ρ : FullRepresentation p g G)
  (Φ : Extension (SurfaceGroup p g) G)

def IsGeneral (γ : G) : Prop :=
  ∀ j : ℕ, 0 < j → (ρ.hom γ ^ j - 1).det ≠ 0 ∧
    ((ρ.hom γ ^ j).charpoly.map (algebraMap ℤ_[p] ℚ_[p])).Separable

def contragredient {Q : Type} [Group Q] (θ : Q →* Matrix (Fin n) (Fin n) (PadicAlgCl p)) :
    Q →* Matrix (Fin n) (Fin n) (PadicAlgCl p) where
  toFun x := (θ x⁻¹)ᵀ
  map_one' := by simp
  map_mul' _ _ := by simp

section DualIsContragredient

variable {Q : Type} [Group Q] {θ : Q →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}

variable (θ) in
theorem ker_contragredient : (contragredient θ).ker = θ.ker :=
  Subgroup.ext fun _ => transpose_eq_one.trans θ.ker.inv_mem_iff

theorem isOpen_ker_contragredient [TopologicalSpace Q] (h : IsOpen (θ.ker : Set Q)) :
    IsOpen ((contragredient θ).ker : Set Q) :=
  ker_contragredient θ ▸ h

theorem span_range_contragredient (h : Submodule.span (PadicAlgCl p) (Set.range θ) = ⊤) :
    Submodule.span (PadicAlgCl p) (Set.range (contragredient θ)) = ⊤ := by
  rw [eq_top_iff, ← (transposeLinearEquiv (Fin n) (Fin n) (PadicAlgCl p) (PadicAlgCl p)).range,
    LinearMap.range_eq_map, ← h, Submodule.map_span_le]
  rintro _ ⟨x, rfl⟩
  exact Submodule.subset_span ⟨x⁻¹, congrArg (fun x => (θ x)ᵀ) (inv_inv x)⟩

end DualIsContragredient

def IsCocycle {Q : Type} [Group Q] [TopologicalSpace Q] (θ : Q →* Matrix (Fin n) (Fin n) (PadicAlgCl p))
    (z : Q → Fin n → PadicAlgCl p) : Prop :=
  Continuous z ∧ ∀ x y, z (x * y) = z x + θ x *ᵥ z y

def HasIrreducibleMember (θ : Φ.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)) : Prop :=
  ∀ S : Submodule (PadicAlgCl p) (Φ.kernel → Fin n → PadicAlgCl p),
    (∀ v, (fun x => θ x *ᵥ v - v) ∈ S) → (∀ z ∈ S, IsCocycle θ z) →
    (∀ c : Φ.group, ρ.hom (Φ.proj c) = 1 → (∀ x, θ (MulAut.conjNormal c x) = θ x) →
      ∀ z ∈ S, z ∘ MulAut.conjNormal c ∈ S) →
    (∀ z ∈ S, ∃ v, z = fun x => θ x *ᵥ v - v) ∨ ∀ z, IsCocycle θ z → z ∈ S

def classMass (a : Iwasawa p Φ.kernel) (e : Φ.group) (N : Subgroup Φ.group) [N.Normal]
    (h : IsOpenIn N Φ.kernel) : ℤ_[p] :=
  ∑ᶠ x ∈ Set.range fun y : Φ.kernel =>
      (QuotientGroup.mk (y * MulAut.conjNormal e y⁻¹) : Φ.kernel ⧸ N.subgroupOf Φ.kernel),
    (Iwasawa.proj p ⟨⟨N.subgroupOf Φ.kernel, h.isOpen⟩, Subgroup.normal_subgroupOf⟩ a).coeff x

def AgreeOnIrreducibleMembers (e : Φ.group) (a b : Iwasawa p Φ.kernel) : Prop :=
  ∀ (n : ℕ) (θ : Φ.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)) (hθ : IsOpen (θ.ker : Set Φ.kernel))
    (B : Matrix (Fin n) (Fin n) (PadicAlgCl p)), 1 < n →
    Submodule.span (PadicAlgCl p) (Set.range θ) = ⊤ → IsUnit B →
    (∀ x, θ (MulAut.conjNormal e x) * B = B * θ x) →
    HasIrreducibleMember ρ Φ θ → HasIrreducibleMember ρ Φ (contragredient θ) →
    ∃ ω : PadicAlgCl p, IsOfFinOrder ω ∧
      (Iwasawa.eval p θ hθ a * B).trace = ω * (Iwasawa.eval p θ hθ b * B).trace

def ClassStep : Prop :=
  3 ≤ g → 4 * g - 1 ≤ p → Φ.LiesOver ρ → Φ.IsAsymmetric ρ →
  ∀ (e : Φ.group) (a b : Iwasawa p Φ.kernel), IsGeneral ρ (Φ.proj e) →
    AgreeOnIrreducibleMembers ρ Φ e a b → ∀ (N : Subgroup Φ.group) [N.Normal], IsOpenIn N Φ.kernel →
    ∃ N₀ ≤ N, N₀.Normal ∧ IsOpenIn N₀ Φ.kernel ∧ N ⊓ derived Φ.kernel 1 ≤ N₀ ∧
      ∀ (N₁ : Subgroup Φ.group) [N₁.Normal] (h : IsOpenIn N₁ Φ.kernel), N₁ ≤ N₀ →
        N ⊓ derived Φ.kernel 1 ≤ N₁ →
          classMass Φ a e N₁ h ^ (p - 1) = classMass Φ b e N₁ h ^ (p - 1)

end MainClauses.AnabelianReciprocity.Tower.Exact
