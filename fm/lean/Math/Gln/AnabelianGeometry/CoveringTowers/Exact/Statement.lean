import Gln.AnabelianGeometry.CoveringTowers.Forms.Types

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {Δ : Type} [Group Δ] [TopologicalSpace Δ]

def Extension.IsAsymmetric (X : Extension Δ G) (ρ : FullRepresentation p g G) : Prop :=
  ∀ m : ℤ_[p]ˣ, m ≠ 1 → ∃ (N : Subgroup X.group) (j : ℕ), N.Normal ∧ IsOpenIn N X.kernel ∧
    derived X.kernel 1 ≤ N ∧ (N.relIndex X.kernel : ℤ_[p]) ∣ j - m ∧
    ∃ x ∈ X.kernel, ∃ n ∈ derived (ρ.hom.comp X.proj).toMonoidHom.ker 1,
      ‖(homologyTrace p N (x ^ j * n) - homologyTrace p N (x * n)) / N.relIndex X.kernel‖ = 1

def HasNonzeroWeights (X : Extension Δ G) (V : Family p X.group) : Prop :=
  ∀ (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel →
    ∃ (n : ℕ) (r : X.group →ₜ* Matrix (Fin n) (Fin n) (PadicAlgCl p)),
      (∀ e, V N e = (r e).trace) ∧ ∃ e, ∀ j : ℕ, 0 < j → (r e ^ j - 1).det ≠ 0

def NormalisationTheorem : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (G : ProfiniteGrp.{0}) (ρ : FullRepresentation p g G) (C : Chain p g G)
    (V : ∀ k, Family p (C.level k).group), 3 ≤ g → 4 * g - 1 ≤ p →
    (∃ γ, ¬ IsOfFinOrder (ρ.multiplier γ)) → (C.level 0).LiesOver ρ → (C.level 1).IsAsymmetric ρ →
    (∀ k, IsIntegralFamily ρ (C.level k) (V k) ∧ HasNonzeroWeights (C.level k) (V k) ∧
      IsGenericTwist (C.level k) (V k) ((C.down k).family p)) →
    (∀ k (N : Subgroup (C.level k).group) [N.Normal], IsOpenIn N (C.level k).kernel →
      ∀ e, V (k + 1) (N.comap (C.down k).hom.toMonoidHom) e = V k N ((C.down k).hom e)) →
    ∀ k, Agree (C.level k) (V k) ((C.down k).family p)

end MainClauses.AnabelianReciprocity.Tower
