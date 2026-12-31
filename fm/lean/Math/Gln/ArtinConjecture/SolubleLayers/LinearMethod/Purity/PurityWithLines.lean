import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.StableLifts
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.PurityWithLines.UniqueLift
namespace ArtinSoluble.L.Purity₂
open PreBlocks
variable {k Γ : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Γ] {B : Blocks k Γ} {N M A : Subgroup Γ}
  {F : Subgroup Γ → (Γ → kˣ) → B.Pt → k} {Λ : Lines B} {p : ℕ}

theorem Lines.exists_stable (t : B.Tower N ⊤ 1 F) (a : Λ.Aux p N M A) (v : Λ.Visible N A (F ⊤ 1) (F N 1))
    (blocks : ∀ T ⊆ Λ.Qᶜ, (∀ g : Γ, ∀ s ∈ T, g • s ∈ T) → (∀ s ∈ T, ∀ s' ∈ T, B.Coupled N (F N 1) s s') → B.Gaussian N 1 T (F N 1))
    (same : ∀ η, CharOf N M η → ∀ s s', B.Coupled M (F M η) s s' ↔ B.Coupled M (F M 1) s s') :
    (∀ s s', B.Coupled ⊤ (F ⊤ 1) s s') ∧ ∀ x, Inv (⊤ : Subgroup Γ) x → F N 1 x ≠ 0 →
      ∃ G, B.Stable N G ∧ ∀ L, N ≤ L → Reach ⊤ L → B.Lifts L 1 .univ (F L 1) x G := by
  obtain ⟨s₀, q, -⟩ := v.two
  obtain ⟨x₁, i₁, z₁, y, P, iy, on, c₁, eP⟩ := v.simple
  have fK := PurityWithLines.form t le_top .refl .one
  let T := {s | B.Coupled ⊤ (F ⊤ 1) s₀ s}
  have sub : Λ.Q ⊆ T := v.coupled s₀ q
  have c : ∀ s ∈ T, ∀ s', B.Coupled ⊤ (F ⊤ 1) s s' ↔ s' ∈ T := fun s i s' => ⟨fK.trans i, fK.trans (Coupled.symm i)⟩
  have z : B.SimpleZero T (F ⊤ 1) (F N 1) x₁ := ⟨i₁, z₁, y, P, iy, on.mono sub, c₁, eP⟩
  have up : ∀ s ∈ T, B.Coupled M (F M 1) s₀ s := fun s => t.coupled (fun s i s' => (c s i s').2) z a.le (PurityWithLines.reach t a M a.le a.leA) (sub q)
  have key : ∀ x, Inv (⊤ : Subgroup Γ) x → B.VanishesOutsideSlots T (x - x₁) → F N 1 x ≠ 0 → ∃ G, B.Stable N G ∧ ∀ L, N ≤ L → Reach ⊤ L → B.Lifts L 1 T (F L 1) x G :=
    fun x i on ne => (PurityWithLines.exists_symmetric t a v i ne q (fun s m => up s (sub m)) blocks same up).elim fun G h => t.exists_stable c z i on ne h.1 h.2
  obtain ⟨u, ne⟩ : ∃ u : k, F N 1 (x₁ + u • y) ≠ 0 := not_forall.1 fun h => c₁ (by rw [P.zero_of_eval_zero fun u => eP u ▸ h u]; rfl)
  have i := i₁.add (iy.smul u)
  obtain ⟨G, -, l⟩ := key _ i (by rw [add_sub_cancel_left]; exact (on.mono sub).smul u) ne
  rw [v.rank.eq_univ fK c sub i (PurityWithLines.bottom_ne t i t.reach le_rfl ne) (l ⊤ le_top .refl)] at key c
  exact ⟨fun s s' => (c s trivial s').2 trivial, fun x i => key x i fun _ n => (n trivial).elim⟩

end ArtinSoluble.L.Purity₂
