import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements

namespace AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity
open AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {K : Type} [Field K] {k n : ℕ} (S : NodalGraphShape k n)

theorem sum_flags_at_vertex_eq_sum_ite {A : Type} [AddCommMonoid A] (w : Fin (S.r + 1)) (l : GraphFlag k n → A) :
    ∑ j : Fin (S.nv w), l (S.ev w j).1 = ∑ b : GraphFlag k n, if S.vx b = w then l b else 0 := by
  rw [Equiv.sum_comp (S.ev w) (fun b => l b.1), ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) _).symm

theorem exists_nonzero_circulation (hS : S.IsStableConnectedWithLeg) (v : Fin (S.r + 1)) (A : Fin (S.r + 1) → K) (B : Fin k → K)
    (h2 : ∀ w, w ≠ v → 0 < S.gv w → A w = 0)
    (h4 : ∀ e s, S.vx (Sum.inl (e, s)) ≠ v → A (S.vx (Sum.inl (e, s))) + B e = 0)
    (h5 : ∀ j, S.vx (Sum.inr j) ≠ v → A (S.vx (Sum.inr j)) = 0) (e0 : Fin k) (he0 : B e0 ≠ 0) :
    ∃ μ : GraphFlag k n → K, (∀ w, ∑ j : Fin (S.nv w), μ (S.ev w j).1 = 0) ∧
      (∀ e, μ (Sum.inl (e, false)) + μ (Sum.inl (e, true)) = 0) ∧ ∃ e, B e ≠ 0 ∧ μ (Sum.inl (e, false)) ≠ 0 := by
  classical
  let E := {e : Fin k // B e ≠ 0}
  let W := {w : Fin (S.r + 1) // w ≠ v ∧ A w ≠ 0}
  have hc : Fintype.card W < Fintype.card E := by
    have hE : 0 < Fintype.card E := Fintype.card_pos_iff.2 ⟨⟨e0, he0⟩⟩
    have hn : ∀ w : W, 3 ≤ S.nv w.1 := fun w => by
      have h := hS.2.1 w.1
      have : S.gv w.1 = 0 := by
        by_contra h0
        exact w.2.2 (h2 _ w.2.1 (Nat.pos_of_ne_zero h0))
      omega
    have hf : ∀ q : W × Fin 3, ∃ z : E × Bool,
        (S.ev q.1.1 (Fin.castLE (hn q.1) q.2)).1 = Sum.inl (z.1.1, z.2) := by
      rintro ⟨w, j⟩
      obtain ⟨⟨e, s⟩ | l, hb⟩ := S.ev w.1 (Fin.castLE (hn w) j)
      · refine ⟨(⟨e, fun h => w.2.2 ?_⟩, s), rfl⟩
        have := h4 e s (hb ▸ w.2.1)
        rwa [h, add_zero, hb] at this
      · exact absurd (hb ▸ h5 l (hb ▸ w.2.1)) w.2.2
    choose f hf using hf
    have hinj : Function.Injective f := by
      rintro ⟨w, j⟩ ⟨w', j'⟩ h
      have h1 := hf (w, j)
      rw [h, ← hf (w', j')] at h1
      obtain rfl : w = w' := Subtype.ext (by
        rw [← (S.ev w.1 (Fin.castLE (hn w) j)).2, ← (S.ev w'.1 (Fin.castLE (hn w') j')).2]
        exact congrArg S.vx h1)
      exact Prod.ext rfl (Fin.castLE_injective _ ((S.ev w.1).injective (Subtype.ext h1)))
    have := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
    omega
  let M : (E → K) → GraphFlag k n → K := fun m b => match b with
    | Sum.inl (e, s) => if h : B e ≠ 0 then (if s then -m ⟨e, h⟩ else m ⟨e, h⟩) else 0
    | Sum.inr _ => 0
  have hMa : ∀ m m' b, M (m + m') b = M m b + M m' b := by
    rintro m m' (⟨e, s⟩ | l)
    · simp only [M]
      split_ifs <;> simp [add_comm]
    · simp [M]
  have hMs : ∀ (c : K) m b, M (c • m) b = c * M m b := by
    rintro c m (⟨e, s⟩ | l)
    · simp only [M]
      split_ifs <;> simp
    · simp [M]
  let N : (E → K) →ₗ[K] (W → K) :=
    { toFun := fun m w => ∑ j : Fin (S.nv w.1), M m (S.ev w.1 j).1
      map_add' := fun m m' => funext fun w => by simp only [hMa, Finset.sum_add_distrib, Pi.add_apply]
      map_smul' := fun c m => funext fun w => by
        simp only [hMs, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  have hk : LinearMap.ker N ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hc)
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hes : ∀ e, M m (Sum.inl (e, false)) + M m (Sum.inl (e, true)) = 0 := fun e => by
    simp only [M]
    split_ifs <;> simp_all
  have hw : ∀ w, w ≠ v → ∑ j : Fin (S.nv w), M m (S.ev w j).1 = 0 := fun w hw => by
    by_cases hA : A w = 0
    · refine Finset.sum_eq_zero fun j _ => ?_
      obtain ⟨⟨e, s⟩ | l, hb⟩ := S.ev w j
      · have := h4 e s (hb ▸ hw)
        rw [hb, hA, zero_add] at this
        simp [M, this]
      · rfl
    · exact congrFun (LinearMap.mem_ker.1 hm) ⟨w, hw, hA⟩
  have htot : ∑ w, ∑ j : Fin (S.nv w), M m (S.ev w j).1 = 0 := by
    simp only [sum_flags_at_vertex_eq_sum_ite]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_bool]
    rw [Finset.sum_eq_zero fun e _ => (add_comm _ _).trans (hes e), zero_add]
    exact Finset.sum_eq_zero fun _ _ => rfl
  refine ⟨M m, fun w => ?_, hes, ?_⟩
  · by_cases h : w = v
    · rw [Finset.sum_eq_single v (fun w _ => hw w) (by simp)] at htot
      rw [h]
      exact htot
    · exact hw w h
  · obtain ⟨e, he⟩ := Function.ne_iff.1 hm0
    refine ⟨e.1, e.2, ?_⟩
    simp only [M, dif_pos e.2]
    exact he

end
end AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity
