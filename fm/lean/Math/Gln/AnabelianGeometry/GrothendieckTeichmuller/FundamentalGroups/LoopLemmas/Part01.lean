import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Data.ZMod.Basic
noncomputable section
open Classical
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas
abbrev MultiplicativeZMod (N : ℕ) := Multiplicative (ZMod N)
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def IsConjugateIn (H : Subgroup G) (a b : G) : Prop := ∃ g ∈ H, a = g * b * g⁻¹
def cl (S : Set G) : Subgroup G := (Subgroup.closure S).topologicalClosure
def IsContinuousHomOn₂ {A : Type} [Group A] (H : Subgroup G) (χ : G → A) : Prop :=
  (∀ a ∈ H, ∀ b ∈ H, χ (a * b) = χ a * χ b) ∧ IsOpen {x : H | χ x = 1}
def Fr {ι : Type} (H : Subgroup G) (y : ι → G) : Prop := H = cl (Set.range y) ∧
  ∀ (A : Type) [Group A] [Finite A] (a : ι → A), ∃ χ : G → A, IsContinuousHomOn₂ H χ ∧ ∀ i, χ (y i) = a i
variable {J S D : Type} [Fintype J] [Fintype S] [Fintype D]
def SubgroupGeneratorCondition (P Th : Subgroup G) (y : J → G) (j : J) (z : G) : Prop := z ∈ Th ∧ IsConjugateIn P z (y j)
structure Base (P Th : Subgroup G) (Γ : Subgroup G) (y : J → G) : Prop where
  cΓ : IsClosed (Γ : Set G)
  cT : IsClosed (Th : Set G)
  PΓ : P ≤ Γ
  TΓ : Th ≤ Γ
  fr : Fr P y
  cls : ∀ g ∈ Γ, ∀ j, IsConjugateIn P (g * y j * g⁻¹) (y j)
  gen : Th ⊓ P = cl {z | ∃ j, SubgroupGeneratorCondition P Th y j z}
def Rel (Th : Subgroup G) (m : G) (c : Option S → G) (r : D → G) (Zm : Set G) : Prop :=
  m ∈ Th ∧ (∀ x, c x ∈ Th) ∧ (∀ i, r i ∈ Th) ∧ Zm ⊆ Th ∧ ∀ (N : ℕ) (χ : G → MultiplicativeZMod N), 0 < N → IsContinuousHomOn₂ Th χ → χ m = 1 →
    (∀ z ∈ Zm, χ z = 1) → (∏ x, χ (c x)) * ∏ i, χ (r i) = 1
end
def A1 : Prop := ∀ (G : ProfiniteGrp.{0}) (J : Type) [Fintype J] (P Th Γ : Subgroup G) (y : J → G) (j0 : J) (ys : G)
  (W : OpenNormalSubgroup G) (N : ℕ), Base P Th Γ y → SubgroupGeneratorCondition P Th y j0 ys → 0 < N →
  ∃ θ : G → MultiplicativeZMod N, IsContinuousHomOn₂ (Th ⊓ P) θ ∧ (∀ g ∈ Th, ∀ u ∈ Th ⊓ P, θ (g * u * g⁻¹) = θ u) ∧ ∀ j z, SubgroupGeneratorCondition P Th y j z →
    θ z = if IsConjugateIn (Th ⊔ (P ⊓ W.toSubgroup)) z ys then
      Multiplicative.ofAdd ((W.toSubgroup.relIndex (Th ⊓ P) : ℕ) : ZMod N) else 1
structure Spl {G Q A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group A] [TopologicalSpace A]
    {S : Type} (P Th : Subgroup G) (m : G) (c : Option S → G) (pr : G →ₜ* Q) (π : Subgroup Q) (v : G →ₜ* A) (ρ : A →ₜ* G) : Prop where
  ker : ∀ g ∈ Th, (pr g = 1 ∧ v g = 1) ↔ g ∈ P
  im : ∀ g ∈ Th, pr g ∈ π
  fr : Fr π fun x : S => pr (c (some x))
  pm : pr m = 1
  rm : ∀ a, ρ a ∈ cl {m} ∧ v (ρ a) = a
  vm : ρ (v m) = m
  cen : ∀ g ∈ Th, ∃ u ∈ Th ⊓ P, Commute (u⁻¹ * g) m
def A3 : Prop := ∀ (G Q : ProfiniteGrp.{0}) (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] (S : Type) [Fintype S]
  (P Th : Subgroup G) (m : G) (c : Option S → G) (pr : G →ₜ* Q) (π : Subgroup Q) (v : G →ₜ* A) (ρ : A →ₜ* G) (N : ℕ) (θ : G → MultiplicativeZMod N),
  0 < N → IsClosed (Th : Set G) → m ∈ Th → (∀ x, c x ∈ Th) → Spl P Th m c pr π v ρ → IsContinuousHomOn₂ (Th ⊓ P) θ →
  (∀ g ∈ Th, ∀ u ∈ Th ⊓ P, θ (g * u * g⁻¹) = θ u) →
  ∃ χ : G → MultiplicativeZMod N, IsContinuousHomOn₂ Th χ ∧ (∀ u ∈ Th ⊓ P, χ u = θ u) ∧ χ m = 1 ∧ ∀ x, χ (c (some x)) = 1
def A4 : Prop := ∀ (G1 G Q : ProfiniteGrp.{0}) (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  (J S D : Type) [Fintype J] [Fintype S] [Fintype D]
  (P Th Γ : Subgroup G) (y : J → G) (j0 : J) (m : G) (c : Option S → G) (r rs : D → G)
  (pr : G →ₜ* Q) (π : Subgroup Q) (v : G →ₜ* A) (ρ : A →ₜ* G)
  (T1 : Subgroup G1) (m1 : G1) (c1 : Option S → G1) (r1 : D → G1) (Z1 : Set G1) (e : G1 → G) (pw : G → G),
  Base P Th Γ y → Spl P Th m c pr π v ρ → Rel Th m c r {z | ∃ j ≠ j0, SubgroupGeneratorCondition P Th y j z} → (∀ i, SubgroupGeneratorCondition P Th y j0 (r i)) →
  Rel T1 m1 c1 r1 Z1 → ContinuousOn e T1 → (∀ a ∈ T1, e a ∈ Th) → (∀ a ∈ T1, ∀ b ∈ T1, e (a * b) = e a * e b) →
  (∀ g ∈ Th, pw g ∈ Th) →
  (∀ N : ℕ, 0 < N → ∃ l : ℕ, l.Coprime N ∧ ∀ χ : G → MultiplicativeZMod N, IsContinuousHomOn₂ Th χ → ∀ g ∈ Th, χ (pw g) = χ g ^ l) →
  IsConjugateIn Th (e m1) (pw m) → (∀ x, ∃ u ∈ cl {m}, IsConjugateIn Th (e (c1 x)) (pw (c x) * u)) →
  (∀ z ∈ Z1, ∃ j ≠ j0, ∃ z', SubgroupGeneratorCondition P Th y j z' ∧ e z = pw z') → (∀ i, SubgroupGeneratorCondition P Th y j0 (rs i) ∧ e (r1 i) = pw (rs i)) →
  ∀ i, ∃ i', IsConjugateIn Th (rs i) (r i')
def LoopLemmaImplication : Prop := A1 → A3 → A4
end PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas
