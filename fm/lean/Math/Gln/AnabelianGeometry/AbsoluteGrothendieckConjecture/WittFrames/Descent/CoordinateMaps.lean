import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IntermediateStatements

namespace AbsoluteGrothendieck.WittFrames.De
noncomputable section
open AbsoluteGrothendieck.WittFrames Matrix

section Gen
variable {S : Type} [SeminormedAddCommGroup S] [IsUltrametricDist S]

theorem norm_sub_le_max_norm₃ (x y : S) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem sum_lt_one {ι : Type} (s : Finset ι) (g : ι → S) (hg : ∀ x ∈ s, ‖g x‖ < 1) :
    ‖∑ x ∈ s, g x‖ < 1 := by
  classical
  revert hg
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ha ih hg
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (hg a (Finset.mem_insert_self a s)) (ih fun x hx => hg x (Finset.mem_insert_of_mem hx)))
end Gen

variable {K : Type} [NormedField K] [IsUltrametricDist K] {h : ℕ}

def vmap (i : K →+* K) (v : Fin h → K) : Fin h → K := fun b => i (v b)

theorem vmap_sub (i : K →+* K) (v w : Fin h → K) : vmap i (v - w) = vmap i v - vmap i w := by
  funext b; simp [vmap]

theorem vmap_smul (i : K →+* K) (c : K) (v : Fin h → K) : vmap i (c • v) = i c • vmap i v := by
  funext b; simp [vmap]

theorem vecMap_sum {ι : Type} (i : K →+* K) (s : Finset ι) (v : ι → Fin h → K) :
    vmap i (∑ x ∈ s, v x) = ∑ x ∈ s, vmap i (v x) := by
  funext b; simp [vmap, Finset.sum_apply, map_sum]

theorem vmap_mulVec (i : K →+* K) (M : Matrix (Fin h) (Fin h) K) (v : Fin h → K) :
    vmap i (M *ᵥ v) = (M.map i) *ᵥ vmap i v := by
  funext a
  exact RingHom.map_mulVec i M v a

theorem fin_classes {X : Type} (Pr : X → Prop) (v : X → (Fin h → K)) (V : Finset (Fin h → K))
    (hV : ∀ x : X, Pr x → ∃ v' ∈ V, ‖v x - v'‖ < 1) (g : X → K)
    (hg : ∀ x x' : X, Pr x → Pr x' → ‖v x - v x'‖ < 1 → ‖g x - g x'‖ < 1) :
    ∃ T : Finset K, ∀ x : X, Pr x → ∃ t ∈ T, ‖g x - t‖ < 1 := by
  classical
  refine ⟨V.image (fun v' => if hh : ∃ x, Pr x ∧ ‖v x - v'‖ < 1 then g hh.choose else 0), ?_⟩
  intro x hx
  obtain ⟨v', hv', hlt⟩ := hV x hx
  have hh : ∃ x, Pr x ∧ ‖v x - v'‖ < 1 := ⟨x, hx, hlt⟩
  refine ⟨g hh.choose, Finset.mem_image.2 ⟨v', hv', by rw [dif_pos hh]⟩, ?_⟩
  apply hg x _ hx hh.choose_spec.1
  calc ‖v x - v hh.choose‖ = ‖(v x - v') - (v hh.choose - v')‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ max _ _ := norm_sub_le_max_norm₃ _ _
    _ < 1 := max_lt hlt hh.choose_spec.2

theorem mulVec_single_apply (M : Matrix (Fin h) (Fin h) K) (a b : Fin h) :
    (M *ᵥ Pi.single b 1) a = M a b := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem intF_of_le (M : Matrix (Fin h) (Fin h) K) (hM : ∀ x : Fin h → K, ‖M *ᵥ x‖ ≤ ‖x‖) :
    IsIntegralMatrix M := by
  intro a b
  rw [← mulVec_single_apply M a b]
  refine (norm_le_pi_norm _ a).trans ((hM _).trans ?_)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c => ?_
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem normOn_inv (f fi : Matrix (Fin h) (Fin h) K) (hff : f * fi = 1) :
    NormOn (fun x : Fin h → K => ‖fi *ᵥ x‖) where
  eq_zero := by
    intro x hx
    have h0 : fi *ᵥ x = 0 := norm_eq_zero.1 hx
    have : f *ᵥ (fi *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hff, Matrix.one_mulVec]
    rw [← this, h0, Matrix.mulVec_zero]
  add_le := by
    intro x y
    rw [Matrix.mulVec_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  smul := by
    intro c x
    rw [Matrix.mulVec_smul, norm_smul]

end
end AbsoluteGrothendieck.WittFrames.De
