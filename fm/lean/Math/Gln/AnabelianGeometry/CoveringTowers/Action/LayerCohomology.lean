import Gln.AnabelianGeometry.CoveringTowers.Action.DeckCohomology
import Gln.AnabelianGeometry.CoveringTowers.Action.Inflation

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

private abbrev layerAction {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (V : Subgroup E) [V.Normal] : DistribMulAction E (Additive (Layer V)) where
  smul e v := .ofMul (move V V e v.toMul)
  one_smul v := DFunLike.congr_fun (move_of_mem V.one_mem) v.toMul
  mul_smul e e' v := (move_move (.of_normal V e) (.of_normal V e') v.toMul).symm
  smul_zero e := map_one (move V V e)
  smul_add e := map_mul (move V V e)

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

theorem layer_invariant (h : Standing ρ X) (hk : 2 ≤ k) {v : Layer (lastTerm X)}
    (hv : ∀ e, move (lastTerm X) (lastTerm X) e v = v) : v = 1 :=
  CrowellSequence.invariant h hk v fun x _ => hv x

theorem layer_oneCocycle (h : Standing ρ X) (hk : 2 ≤ k) (u : X.group → Layer (lastTerm X))
    (hu : ∀ e e', u (e * e') = u e * move (lastTerm X) (lastTerm X) e (u e'))
    (hlast : ∀ v ∈ lastTerm X, u v = 1) : ∃ b, ∀ e, u e * b = move (lastTerm X) (lastTerm X) e b := by
  let _ := layerAction (lastTerm X)
  obtain ⟨b, hb⟩ := CrowellSequence.oneCocycle h hk u (fun x _ y _ => hu x y) hlast
  exact ⟨b, oneCocycle_of_restriction (M := Additive (Layer (lastTerm X))) (P := X.kernel)
    (CrowellSequence.invariant h hk) hu hb⟩

theorem layer_twoCocycle (h : Standing ρ X) (hk : 2 ≤ k) (c : X.group → X.group → Layer (lastTerm X))
    (hc : ∀ e e' e'', c e e' * c (e * e') e'' =
      move (lastTerm X) (lastTerm X) e (c e' e'') * c e (e' * e''))
    (hlast : ∀ v ∈ lastTerm X, ∀ e, c v e = 1 ∧ c e v = 1) :
    ∃ (m : ℤ_[p]) (b : X.group → Layer (lastTerm X)),
      (∀ e e', b e * move (lastTerm X) (lastTerm X) e (b e') * c e e' = b (e * e')) ∧
      ∀ v : lastTerm X, IsPower m (Layer.mk _ v) (b v) := by
  let _ := layerAction (lastTerm X)
  obtain ⟨m, b, hb, hm⟩ := CrowellSequence.twoCocycle h hk c hc hlast
  have hconj (e v) (hv : v ∈ lastTerm X) : b (e * v * e⁻¹) = move (lastTerm X) (lastTerm X) e (b v) := by
    rw [hm ⟨v, hv⟩, map_padicPow, move_mk (.of_normal _ e), ← hm]
  obtain ⟨B, hB, hBb⟩ := twoCocycle_of_restriction (M := Additive (Layer (lastTerm X))) (P := X.kernel)
    (CrowellSequence.invariant h hk) (CrowellSequence.oneCocycle h hk) hc hlast hb hconj
  refine ⟨m, fun e => (B e).toMul, hB, fun v φ => ?_⟩
  have : T2Space (Multiplicative ℤ_[p]) := inferInstanceAs (T2Space ℤ_[p])
  have hv : (B v).toMul = b v := hBb v (lastTerm_le_kernel X v.2)
  simp only [hv, hm, map_padicPow φ, toAdd_padicPow, smul_eq_mul]

end MainClauses.AnabelianReciprocity.Tower.Action
