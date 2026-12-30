import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverNumberFields.RestrictionSmoothness

open MvPolynomial GaussianCohomology.Weil GaussianVarieties

namespace GeneralLinearForms.Link.VarietiesAutomorphy

theorem s_union : St_union := fun K _ _ d c c' e S s => by
  classical
  refine ⟨?_, fun x x0 hx => ?_⟩
  · rintro _ (⟨t, t', i, j, -, rfl⟩ | ⟨t, i, f, m, rfl⟩)
    · exact ⟨_, (isHomogeneous_X ..).mul (isHomogeneous_X ..)⟩
    · exact ⟨_, (isHomogeneous_X ..).mul ((s.1 f m).choose_spec.map _).rename_isHomogeneous⟩
  let L := AlgebraicClosure Qbar
  obtain ⟨a, ha : x a ≠ 0⟩ := Function.ne_iff.1 x0
  obtain ⟨⟨t, i⟩, rfl⟩ := e.surjective a
  let _ := ((algebraMap Qbar L).comp t.1).toAlgebra
  have : IsScalarTower ℚ K L := .of_algebraMap_eq' (Subsingleton.elim ..)
  have : Algebra.IsAlgebraic ℚ L := .trans ℚ Qbar L
  have : IsAlgClosure K L := ⟨inferInstance, .tower_top (K := ℚ) K⟩
  let ρ : MvPolynomial _ K →+* MvPolynomial _ Qbar := (rename fun j => e (t, j)).toRingHom.comp (map t.1)
  let y (j) := x (e (t, j))
  have ev (f) : aeval x (ρ f) = aeval y f := by
    change aeval x (rename _ _) = _
    rw [aeval_rename, aeval_def, eval₂_map]; rfl
  have dv (j f) : pderiv (e (t, j)) (ρ f) = ρ (pderiv j f) := by
    change pderiv _ (rename _ _) = rename _ _
    rw [pderiv_rename (f := fun j => e (t, j)) fun _ _ h => by simpa using h, pderiv_map]
  have off (t') (h : t' ≠ t) (j) : x (e (t', j)) = 0 := by simpa [ha] using hx _ (.inl ⟨t, t', i, j, h.symm, rfl⟩)
  have hy (f) (m : f ∈ S) : aeval y f = 0 := by simpa [ha, ev] using hx (X (e (t, i)) * ρ f) (.inr ⟨t, i, f, m, rfl⟩)
  obtain ⟨a, m, l, u⟩ := W.Res.jacobian s (x := y) (Function.ne_iff.2 ⟨i, ha⟩) hy
  have b : ({t' // t' ≠ t} × Fin (d + c + 1)) ⊕ Fin c ≃ Fin c' := Fintype.equivOfCardEq <| by
    have h := Fintype.card_congr e
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨t⟩).ne'
    rw [Fintype.card_prod, hk, Nat.succ_mul] at h
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hk]
    simp only [Fintype.card_fin, Nat.succ_sub_one] at h ⊢
    omega
  let g : ({t' // t' ≠ t} × Fin (d + c + 1)) ⊕ Fin c → MvPolynomial _ Qbar := Sum.elim (fun p => X (e (t, i)) * X (e (p.1, p.2))) fun r => X (e (t, i)) * ρ (a r)
  refine ⟨g ∘ b.symm, fun r => ?_, ?_, fun p hp => ?_⟩
  · obtain ⟨r | r, rfl⟩ := b.surjective r <;> simp only [Function.comp, b.symm_apply_apply]
    exacts [.inl ⟨t, _, _, _, r.1.2.symm, rfl⟩, .inr ⟨t, i, _, m r, rfl⟩]
  · refine (linearIndependent_equiv b).1 (Fintype.linearIndependent_iff.2 fun w hw => ?_)
    replace hw (s) : ∑ r, w r * aeval x (pderiv s (g r)) = 0 := by simpa using congrFun hw s
    have w2 (r) : w (.inr r) = 0 := by
      refine Fintype.linearIndependent_iff.1 l (fun r => w (.inr r)) (funext fun j => ?_) r
      have := hw (e (t, j))
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun p _ => by simp [g, off _ p.1.2, p.1.2]] at this
      simp [g, dv, ev, hy _ (m _), mul_left_comm (w _), ← Finset.mul_sum, ha] at this
      simpa using this
    rintro (p | r)
    · have := hw (e (p.1, p.2))
      rw [Fintype.sum_sum_type, Finset.sum_eq_single p] at this
      · simpa [g, w2, off _ p.1.2, ha] using this
      · intro q _ h
        have : e (q.1, q.2) ≠ e (p.1, p.2) := fun k => h (by simpa [Prod.ext_iff, Subtype.ext_iff] using k)
        simp [g, off _ q.1.2, this]
      · simp
    · exact w2 r
  have J (r) : g r ∈ Ideal.span (.range (g ∘ b.symm)) := Ideal.subset_span ⟨b r, by simp⟩
  have A (t') (h : t' ≠ t) (j) : X (e (t', j)) ∈ Count.near x (Ideal.span (.range (g ∘ b.symm))) := ⟨X (e (t, i)), by simpa, J (.inl (⟨t', h⟩, j))⟩
  change p ∈ Count.near x _
  obtain ⟨t', t'', j, k, n, rfl⟩ | ⟨t', j, f, n, rfl⟩ := hp
  · by_cases h : t' = t
    exacts [Ideal.mul_mem_left _ _ (A _ (h ▸ n.symm) _), Ideal.mul_mem_right _ _ (A _ h _)]
  by_cases h : t' = t
  swap
  · exact Ideal.mul_mem_right _ _ (A _ h _)
  subst h
  obtain ⟨v, v0, hv⟩ := u f (Ideal.subset_span n)
  obtain ⟨z, hz⟩ := Ideal.mem_span_range_iff_exists_fun.1 hv
  refine Ideal.mul_mem_left _ _ ⟨X (e (t', i)) * ρ v, by simp [ev, v0, ha], ?_⟩
  change _ * ρ f ∈ _
  rw [mul_assoc, ← map_mul, ← hz, map_sum, Finset.mul_sum]
  exact sum_mem fun r _ => by rw [map_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ (J (.inr r))

end GeneralLinearForms.Link.VarietiesAutomorphy
