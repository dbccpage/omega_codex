import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace NestedConfigurationExpansion
variable {I : Type}

open Classical in
def nd (L : List (Set I)) : Finset (Set I) := insert Set.univ L.toFinset

open Classical in
def scale₃ (L : List (Set I)) (z : Set I → ℂ) (A : Set I) : ℂ := ∏ B ∈ (nd L).filter (A ⊆ ·), z B

open Classical in
def F (L : List (Set I)) (c : Set I → I → ℂ) (z : Set I → ℂ) (i : I) : ℂ :=
  ∑ A ∈ (nd L).filter (i ∈ ·), c A i * scale₃ L z A

open Classical in
def wc (L : List (Set I)) (c : Set I → I → ℂ) (z : Set I → ℂ) (A : Set I) (a : I) : ℂ :=
  ∑ B ∈ (nd L).filter (A ⊂ ·), c B a * scale₃ L z B

def Adm (L : List (Set I)) (c : Set I → I → ℂ) : Prop :=
  ∀ A ∈ nd L, ∀ i ∈ A, ∀ j ∈ A, (c A i = c A j ↔ Sib L A i j)

open Classical in
def Tm (L : List (Set I)) (c : Set I → I → ℂ) (z : Set I → ℂ) : Prop :=
  (∀ B, z B ≠ 0) ∧ ∀ A ∈ nd L, ∀ A' ∈ nd L, A' ⊂ A → ∀ i ∈ A', ∀ j ∈ A, ∀ k ∈ A,
    Sib L A i j → ¬ Sib L A j k →
    16 * ((nd L).card : ℝ) * ‖c A' i * ∏ B ∈ (nd L).filter (fun B => A' ⊆ B ∧ B ⊂ A), z B‖ ≤
      ‖c A j - c A k‖

open Classical in
def rz (z : Set I → ℂ) (D : Set I) (u : ℂ) : Set I → ℂ := Function.update z D (u * z D)

def Spd (κ : ℝ) (L : List (Set I)) (b : PlaneConfiguration I) : Prop :=
  ∀ A ∈ L, ∀ i ∈ A, ∀ j ∈ A, ∀ k ∉ A, κ * ‖b.1 i - b.1 j‖ < ‖b.1 i - b.1 k‖

end NestedConfigurationExpansion

namespace WindingAndOrder
open NestedConfigurationExpansion

open Classical in
def S1 : Prop := ∀ (I : Type) [Finite I] (L : List (Set I)) (c : Set I → I → ℂ) (z : Set I → ℂ),
  Lam L → Adm L c → Tm L c z →
  (∀ i j, i ≠ j → ∃ A ∈ nd L, i ∈ A ∧ j ∈ A ∧ ¬ Sib L A i j ∧ (∀ B ∈ nd L, i ∈ B → j ∈ B → A ⊆ B) ∧
    8 * ‖F L c z i - F L c z j - scale₃ L z A * (c A i - c A j)‖ ≤ ‖scale₃ L z A * (c A i - c A j)‖) ∧
  Function.Injective (F L c z) ∧
  (∀ z' : Set I → ℂ, (∀ B, ‖z' B‖ = ‖z B‖) → Tm L c z') ∧
  (∀ A ∈ nd L, ∀ a ∈ A, ∀ a' ∈ A, wc L c z A a = wc L c z A a') ∧
  (∀ A ∈ nd L, ∀ a ∈ A, ∀ i ∈ A, ∀ k ∉ A, ‖F L c z i - wc L c z A a‖ < ‖F L c z k - wc L c z A a‖) ∧
  ∀ D ∈ nd L, ∀ a ∈ D, ∀ (u : ℂ) (i : I), F L c (rz z D u) i =
    if i ∈ D then wc L c z D a + u * (F L c z i - wc L c z D a) else F L c z i

def S2 : Prop := ∀ (I : Type) [Finite I], ∃ κ : ℝ, ∀ (L : List (Set I)) (b : PlaneConfiguration I), Lam L → Spd κ L b →
  ∃ c, Adm L c ∧ (∀ i, F L c 1 i = b.1 i) ∧
    ∀ z : Set I → ℂ, (∀ B, z B ≠ 0 ∧ ‖z B‖ ≤ 1) → Tm L c z

def S3 : Prop := ∀ (I : Type) [Finite I] (o : I ↪ ℝ) (L : List (Set I)) (c : Set I → I → ℂ),
  Lam L → (∀ A ∈ L, Itv o A) → Adm L c →
  (∀ z : Set I → ℂ, (∀ B, z B ≠ 0 ∧ ‖z B‖ ≤ 1) → Tm L c z) →
  ∀ b : PlaneConfiguration I, (∀ i, b.1 i = F L c 1 i) →
  ∃ (o' : I ↪ ℝ) (q : Path (rc o') b), (∀ i j, o i < o j ↔ o' i < o' j) ∧
    ∀ A ∈ L, ∃ w : C(unitInterval, ℂ), ∀ s, ∀ i ∈ A, ∀ k ∉ A, ‖(q s).1 i - w s‖ < ‖(q s).1 k - w s‖

open Classical in
def S4 : Prop := ∀ (I : Type) [Finite I] (L : List (Set I)) (c : Set I → I → ℂ) (b : PlaneConfiguration I),
  Lam L → Adm L c → Tm L c 1 → (∀ i, b.1 i = F L c 1 i) →
  ∃ τ : Set I → Path b b,
    (∀ D ∈ nd L, ∀ (s : unitInterval) (i : I),
      (τ D s).1 i = F L c (rz 1 D (Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)))) i) ∧
    (∀ A ∈ nd L, ∀ B ∈ nd L, Commute (cls (τ A)) (cls (τ B))) ∧
    ∀ (M : Set I → ℤ) (γ : Path b b),
      (∀ (s : unitInterval) (i : I), (γ s).1 i =
        F L c (fun B => Complex.exp (2 * Real.pi * Complex.I * (s : ℝ) * (M B : ℂ))) i) →
      (∀ (l : List (Set I)), l.Nodup → (∀ B, B ∈ l ↔ B ∈ nd L) →
        cls γ = (l.map fun A => cls (τ A) ^ M A).prod) ∧
      ∀ (i j : I) (s : unitInterval), ‖(γ s).1 i - (γ s).1 j - (b.1 i - b.1 j) *
        Complex.exp (2 * Real.pi * Complex.I * (s : ℝ) *
          ((∑ B ∈ (nd L).filter (fun B => i ∈ B ∧ j ∈ B), M B : ℤ) : ℂ))‖ ≤ ‖b.1 i - b.1 j‖ / 2

def S5 : Prop := ∀ (I : Type) [Finite I] (b : PlaneConfiguration I) (e : I → I → ℤ) (γ μ : Path b b),
  (∀ (i j : I) (s : unitInterval), ‖(γ s).1 i - (γ s).1 j - (b.1 i - b.1 j) *
    Complex.exp (2 * Real.pi * Complex.I * (s : ℝ) * (e i j : ℂ))‖ ≤ ‖b.1 i - b.1 j‖ / 2) →
  (∀ (i j : I) (s : unitInterval), ‖(μ s).1 i - (μ s).1 j - (b.1 i - b.1 j) *
    Complex.exp (2 * Real.pi * Complex.I * (s : ℝ) * (e i j : ℂ))‖ ≤ ‖b.1 i - b.1 j‖ / 2) →
  cls γ = cls μ

end WindingAndOrder
end PadicSections.GrothendieckTeichmullerTheory
