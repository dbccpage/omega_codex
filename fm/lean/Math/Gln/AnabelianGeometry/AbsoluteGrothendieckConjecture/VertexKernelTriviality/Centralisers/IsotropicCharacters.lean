import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.IntermediateStatements02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Centralisers.HeisenbergGroup

namespace AbsoluteGrothendieck.LeglessGraphSystems.OperatorCentralisers
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.CharacterCentralisers AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section

theorem exists_isotropic_dual_pair {k X : Type} [Field k] [AddCommGroup X] [Module k X] (ω : X →ₗ[k] X →ₗ[k] k)
    (hs : ∀ u v : X, ω u v = -ω v u) (hn : ∀ u : X, (∀ v : X, ω v u = 0) → u = 0) (a b : X →ₗ[k] k)
    (hi : ∃ w : X, w ≠ 0 ∧ a w = 0 ∧ b w = 0) (u0 v0 : X) (h1 : a u0 = 1) (h2 : b u0 = 0) (h3 : a v0 = 0)
    (h4 : b v0 = 1) : ∃ u v : X, a u = 1 ∧ b u = 0 ∧ a v = 0 ∧ b v = 1 ∧ ω u v = 0 := by
  have key : ∀ u v w : X, a u = 1 → b u = 0 → a v = 0 → b v = 1 → a w = 0 → b w = 0 → ω u w ≠ 0 ∨ ω v w ≠ 0 →
      ∃ u v : X, a u = 1 ∧ b u = 0 ∧ a v = 0 ∧ b v = 1 ∧ ω u v = 0 := by
    intro u v w g1 g2 g3 g4 g5 g6 h
    rcases h with h | h
    · refine ⟨u, v - (ω u v / ω u w) • w, g1, g2, by simp [g3, g5], by simp [g4, g6], ?_⟩
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h, sub_self]
    · refine ⟨u - (ω v u / ω v w) • w, v, by simp [g1, g5], by simp [g2, g6], g3, g4, ?_⟩
      rw [hs, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h, sub_self, neg_zero]
  obtain ⟨w, hw, g5, g6⟩ := hi
  by_cases h : ω u0 w ≠ 0 ∨ ω v0 w ≠ 0
  · exact key u0 v0 w h1 h2 h3 h4 g5 g6 h
  rw [not_or, not_not, not_not] at h
  obtain ⟨v, hv⟩ := not_forall.1 fun h' => hw (hn w h')
  refine key (u0 + (v - a v • u0 - b v • v0)) v0 w (by simp [h1, h3]) (by simp [h2, h4]) h3 h4 g5 g6 (Or.inl ?_)
  simpa [h.1, h.2] using hv

theorem ce0_relativeCochain {P : Type} [CommGroup P] {g : ℕ} (a b : Fin g → P) : rel a b (nil P) = 1 := by
  unfold rel
  rw [List.ofFn_zero, List.prod_nil, mul_one]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  simp

theorem heisenberg_prod_central {l : ℕ} (n : ℕ) (w : Fin n → ZMod l) :
    (List.ofFn fun i : Fin n => (⟨0, 0, w i⟩ : heisenbergGroupZMod l)).prod = ⟨0, 0, ∑ i : Fin n, w i⟩ := by
  induction n with
  | zero => simp [heisenbergGroupZMod_one_def]
  | succ n ih => rw [List.ofFn_succ, List.prod_cons, ih, Fin.sum_univ_succ, heisenbergGroupZMod_mul_def]; simp

theorem heisenberg_surface_relation_eq_one {l g : ℕ} (u v : (Fin g → ZMod l) × (Fin g → ZMod l))
    (h : ∑ i : Fin g, (u.1 i * v.2 i - u.2 i * v.1 i) = 0) :
    rel (fun i : Fin g => (⟨u.1 i, v.1 i, 0⟩ : heisenbergGroupZMod l)) (fun i : Fin g => ⟨u.2 i, v.2 i, 0⟩) (nil _) = 1 := by
  unfold rel
  have h1 := heisenberg_prod_central g fun i => u.1 i * v.2 i - u.2 i * v.1 i
  rw [h] at h1
  rw [List.ofFn_zero, List.prod_nil, mul_one, heisenbergGroupZMod_one_def, ← h1]
  congr 2
  funext i
  ext <;> simp only [heisenbergGroupZMod_mul_def, heisenbergGroupZMod_inv_def] <;> ring

def standardAlternatingForm (k : Type) [CommRing k] (g : ℕ) :
    ((Fin g → k) × (Fin g → k)) →ₗ[k] ((Fin g → k) × (Fin g → k)) →ₗ[k] k :=
  LinearMap.mk₂ k (fun u v => ∑ i : Fin g, (u.1 i * v.2 i - u.2 i * v.1 i))
    (fun u u' v => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp; ring)
    (fun c u v => by rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp; ring)
    (fun u v v' => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp; ring)
    (fun c u v => by rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp; ring)

theorem exists_isotropic_dual_pair_zmod {l g : ℕ} [Fact l.Prime] (hg : 2 ≤ g) (a b : ((Fin g → ZMod l) × (Fin g → ZMod l)) →+ ZMod l)
    (u0 v0 : (Fin g → ZMod l) × (Fin g → ZMod l)) (h1 : a u0 = 1) (h2 : b u0 = 0) (h3 : a v0 = 0) (h4 : b v0 = 1) :
    ∃ u v : (Fin g → ZMod l) × (Fin g → ZMod l), a u = 1 ∧ b u = 0 ∧ a v = 0 ∧ b v = 1 ∧
      ∑ i : Fin g, (u.1 i * v.2 i - u.2 i * v.1 i) = 0 := by
  refine exists_isotropic_dual_pair (standardAlternatingForm (ZMod l) g) (fun u v => ?_) (fun u h => ?_) (a.toZModLinearMap l) (b.toZModLinearMap l) ?_
    u0 v0 h1 h2 h3 h4
  · show ∑ i : Fin g, _ = -∑ i : Fin g, _
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simpa [standardAlternatingForm, Pi.single_apply] using h (0, Pi.single i 1)
    · simpa [standardAlternatingForm, Pi.single_apply] using h (Pi.single i 1, 0)
  · by_contra h
    have hi : Function.Injective (a.prod b) := (injective_iff_map_eq_zero _).2 fun w hw => by
      by_contra h0
      exact h ⟨w, h0, congrArg Prod.fst hw, congrArg Prod.snd hw⟩
    have hc := Nat.card_le_card_of_injective _ hi
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at hc
    have h5 : l ^ 1 < l ^ g := Nat.pow_lt_pow_right (Fact.out : l.Prime).one_lt (by omega)
    rw [pow_one] at h5
    exact absurd hc (not_le.2 (Nat.mul_lt_mul'' h5 h5))

end
end AbsoluteGrothendieck.LeglessGraphSystems.OperatorCentralisers
