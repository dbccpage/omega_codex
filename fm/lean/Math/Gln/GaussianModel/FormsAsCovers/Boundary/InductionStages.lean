import Gln.GaussianModel.FormsAsCovers.Boundary.Defs

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit Topology Matrix
open GaussianFoundations.Ideles (Adele)
variable {P : Type} {n j : ℕ} [HasField n]

structure IsBump (φ : Test (Fin n) ℝ) (v : AdelicVector n) : Prop where
  nonneg (x) : 0 ≤ φ x
  zero : φ 0 = 0
  pos : 0 < φ (adelicCoordinates n v)

def SameFlag (Λ Λ' : Frame n j) : Prop :=
  ∀ i, ∃ x : Fin j → Adele (Fld n), (∀ k ≤ i, x k = 0) ∧ Λ' i = Λ i + ∑ k, x k • Λ k

variable (early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ)

def Near (Q : Multiset (P → ℝ) → Prop) (l : Multiset (P → ℝ)) (Λ : Frame n j) : Prop :=
  ∃ g : Fin j → Test (Fin n) ℝ, (∀ i, IsBump (g i) (Λ i)) ∧ Q (l + Finset.univ.val.map fun i => late (g i))

def Good [Divisors P] (S : Support P n) : ∀ j, Multiset (P → ℝ) → Frame n j → Prop
  | 0, l, _ => S.Null l
  | j + 1, l, Λ₀ => ∀ᶠ Λ in 𝓝 Λ₀, (∀ Λ', SameFlag Λ Λ' → Near late S.Vertical l Λ') ∧
      ∀ v, (fun i => Λ i ⬝ᵥ v) = Pi.single 0 1 → ∃ φ Ψ, IsBump φ v ∧ S.IsDiv Ψ ∧ 0 ≤ Ψ ∧ (∀ Λ', SameFlag Λ Λ' → Near late S.Null {Ψ} Λ') ∧
        Good S j ((early φ ::ₘ l).map fun u => (u - Ψ) ⊔ 0) (Fin.tail Λ)

end FormsAsCovers.Boundary
