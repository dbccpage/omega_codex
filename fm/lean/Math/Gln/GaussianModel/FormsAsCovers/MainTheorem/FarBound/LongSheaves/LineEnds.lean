import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Set Transport Layers Layers.Family
open Grand.Limit (Divisors)

variable {P : Type} [Divisors P] {d m j : ℕ} [NeZero d] {X : Summit.Model P d} {a B R p : ℝ} {z V W : P → ℝ} {l : List (P → ℝ)}

def edges (z : P → ℝ) (l : List (P → ℝ)) : P → ℝ := z + (ends l + ends (l.map (-·)))

theorem on_edges {F : Family X} {D} {k : List (Factor d m z V B)} (h : F.IsExact k l R 1) (fits : F.Fits k l R 1 p) (s : F.Small D) (valid : ∀ x ∈ k, x.ζ.IsValid m)
    (div : V ∈ (FormsAsCovers.Near.Copy.whole P).Div) (base : ∀ υ ∈ lines k l, υ ∈ F.base) (B0 : 0 ≤ B) (R0 : 0 ≤ R) (j1 : 1 ≤ j) (mem : W ∈ F.base) (inside : Inside z V W (lines k l) j)
    (mz : z ∈ F.base) (a0 : 0 ≤ a) (bound : F.HasDeepNormOnLayer (F.exact k l 1) D (W ⊓ z) a) :
    edges z (lines k l) ∈ F.base ∧ F.HasDeepNormOnLayer (F.exact k l 1) D (W ⊓ edges z (lines k l)) (singleCutConstant d * (singleCutConstant d * (a + wallNormBoundLeak j R p l k))) := by
  have leak : 0 ≤ wallNormBoundLeak j R p l k := wallNormBoundLeak_nonneg B0 R0 fits.1.1; have one := one_le_singleCutConstant d
  have union {u v a} (a0 : 0 ≤ a) (x : u ∈ F.base ∧ F.HasDeepNormOnLayer (F.exact k l 1) D (W ⊓ u) a) (y : v ∈ F.base ∧ F.HasDeepNormOnLayer (F.exact k l 1) D (W ⊓ v) a) :=
    And.intro (add_mem x.1 y.1) <| s.on (s.union x.2 y.2 a0 (inf_mem mem x.1) (inf_mem mem y.1)) (inf_mem mem (add_mem x.1 y.1)) 1 fun p => by
      simp only [posPart_def, Pi.sup_apply, Pi.inf_apply, Pi.add_apply, one_smul, Pi.zero_apply]; grind only [min_def, max_def]
  refine union (by positivity) ⟨mz, bound.mono (by grw [← one]; linarith)⟩ (union (by positivity) ((h.walls fits s base B0 R0 j1 mem inside).imp_right (·.mono (by linarith))) ?_)
  exact (s.ends mem le_rfl (List.forall_mem_map.2 fun υ i => ⟨neg_mem (base υ i), (h.pole fits valid div υ i).on s (inf_mem mem (neg_mem (base υ i)))
    (forall_mem_singleton.2 (posPart_mono inf_le_right))⟩)).imp_right (·.mono (by rw [mul_zero]; positivity))

end FormsAsCovers.Summit.Far.Long
