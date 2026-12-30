import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.VertexGroupInjectivity.Circulations

namespace AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity
open AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {K : Type} [Field K] {k n : ℕ} (S : NodalGraphShape k n)

theorem linearForm_eq_zero_of_kills_flows (hF : Flow_Cut) (hS : S.IsStableConnectedWithLeg) (v : Fin (S.r + 1)) (c : Fin (S.nv v) → K)
    (hR : ∀ (μ l : GraphFlag k n → K) (σ : Fin k → K), (∀ w, ∑ j : Fin (S.nv w), μ (S.ev w j).1 = 0) →
      (∀ e, μ (Sum.inl (e, false)) + μ (Sum.inl (e, true)) = 0) →
      (∀ w, w = v ∨ S.gv w = 0 → ∑ j : Fin (S.nv w), l (S.ev w j).1 = 0) →
      (∀ e, l (Sum.inl (e, false)) + l (Sum.inl (e, true)) = μ (Sum.inl (e, false)) * σ e) →
      ∑ j, c j * l (S.ev v j).1 = 0)
    (ξ : Fin (S.nv v) → K) (hξ : ∑ j, ξ j = 0) : ∑ j, c j * ξ j = 0 := by
  classical
  let Φ : (GraphFlag k n → K) →ₗ[K] (Fin (S.r + 1) → K) × (Fin k → K) :=
    { toFun := fun l => (fun w => ∑ j : Fin (S.nv w), l (S.ev w j).1,
        fun e => l (Sum.inl (e, false)) + l (Sum.inl (e, true)))
      map_add' := fun l l' => by
        ext <;> simp [Finset.sum_add_distrib]
        ring
      map_smul' := fun a l => by ext <;> simp [Finset.mul_sum, mul_add] }
  let L : (GraphFlag k n → K) →ₗ[K] K :=
    { toFun := fun l => ∑ j, c j * l (S.ev v j).1
      map_add' := fun l l' => by simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun a l => by simp [Finset.mul_sum, mul_left_comm] }
  have hsur : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.2 fun z => by
    obtain ⟨l, h1, h2, -⟩ := hF k n S K z.1 z.2 (Pi.single ⟨0, hS.1⟩ (∑ w, z.1 w - ∑ e, z.2 e)) hS (by simp)
    exact ⟨l, Prod.ext (funext h1) (funext h2)⟩
  obtain ⟨g, hg⟩ := Φ.exists_rightInverse_of_surjective hsur
  have hg' : ∀ z, Φ (g z) = z := fun z => LinearMap.congr_fun hg z
  have hg1 : ∀ z w, ∑ j : Fin (S.nv w), g z (S.ev w j).1 = z.1 w := fun z w => congrFun (congrArg Prod.fst (hg' z)) w
  have hg2 : ∀ z e, g z (Sum.inl (e, false)) + g z (Sum.inl (e, true)) = z.2 e :=
    fun z e => congrFun (congrArg Prod.snd (hg' z)) e
  have hL : ∀ l, L l = L (g (Φ l)) := fun l => by
    have h0 : Φ (l - g (Φ l)) = 0 := by rw [map_sub, hg', sub_self]
    rw [← sub_eq_zero, ← map_sub]
    exact hR 0 _ 0 (by simp) (by simp) (fun w _ => congrFun (congrArg Prod.fst h0) w)
      fun e => (congrFun (congrArg Prod.snd h0) e).trans (by simp)
  let A : Fin (S.r + 1) → K := fun w => L (g (Pi.single w 1, 0))
  let B : Fin k → K := fun e => L (g (0, Pi.single e 1))
  have hd1 : ∀ b, (Φ (Pi.single b 1)).1 = Pi.single (S.vx b) 1 := fun b => funext fun w => by
    show ∑ j : Fin (S.nv w), (Pi.single b 1 : GraphFlag k n → K) (S.ev w j).1 = _
    rw [sum_flags_at_vertex_eq_sum_ite S w (Pi.single b 1 : GraphFlag k n → K), Finset.sum_eq_single b (fun b' _ h => by simp [h]) (by simp)]
    simp [Pi.single_apply, eq_comm]
  have hd0 : ∀ b, S.vx b ≠ v → L (Pi.single b 1) = 0 := fun b hb => by
    show ∑ j, c j * (Pi.single b 1 : GraphFlag k n → K) (S.ev v j).1 = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    have h : (S.ev v j).1 ≠ b := fun h => hb (h ▸ (S.ev v j).2)
    rw [Pi.single_eq_of_ne h, mul_zero]
  have hB : ∀ e, B e = 0 := by
    intro e0
    by_contra he0
    obtain ⟨μ, m1, m2, e, he, m3⟩ := exists_nonzero_circulation S hS v A B (fun w hw hg0 => by
      refine hR 0 _ 0 (by simp) (by simp) (fun w' h => ?_) fun e => by simp [hg2]
      rw [hg1]
      refine Pi.single_eq_of_ne (fun h' => ?_) _
      subst h'
      rcases h with h | h
      · exact hw h
      · omega) (fun e s h => by
      have h1 : Φ (Pi.single (Sum.inl (e, s)) 1) = (Pi.single (S.vx (Sum.inl (e, s))) 1, 0) + (0, Pi.single e 1) := by
        refine Prod.ext (by simp [hd1]) (funext fun e' => ?_)
        show (Pi.single (Sum.inl (e, s)) 1 : GraphFlag k n → K) _ + (Pi.single (Sum.inl (e, s)) 1 : GraphFlag k n → K) _ = _
        cases s <;> simp [Pi.single_apply]
      have h2 := hd0 _ h
      rwa [hL, h1, map_add, map_add] at h2) (fun j h => by
      have h1 : Φ (Pi.single (Sum.inr j) 1) = (Pi.single (S.vx (Sum.inr j)) 1, 0) := by
        refine Prod.ext (by simp [hd1]) (funext fun e' => ?_)
        show (Pi.single (Sum.inr j) 1 : GraphFlag k n → K) _ + (Pi.single (Sum.inr j) 1 : GraphFlag k n → K) _ = _
        simp
      have h2 := hd0 _ h
      rwa [hL, h1] at h2) e0 he0
    refine he (hR μ _ (Pi.single e (μ (Sum.inl (e, false)))⁻¹) m1 m2 (fun w _ => by simp [hg1]) fun e' => ?_)
    rw [hg2]
    by_cases h : e' = e
    · subst h
      simp [m3]
    · simp [h]
  let l : GraphFlag k n → K := fun b => if h : S.vx b = v then ξ ((S.ev v).symm ⟨b, h⟩) else 0
  have hl : ∀ j, l (S.ev v j).1 = ξ j := fun j => by simp [l, (S.ev v j).2]
  have h1 : Φ l = (0, (Φ l).2) := Prod.ext (funext fun w => by
    show ∑ j : Fin (S.nv w), l (S.ev w j).1 = 0
    by_cases h : w = v
    · subst h
      simp only [hl, hξ]
    · exact Finset.sum_eq_zero fun j _ => dif_neg fun h' => h ((S.ev w j).2.symm.trans h')) rfl
  have h2 := hL l
  have h3 := LinearMap.pi_apply_eq_sum_univ (L ∘ₗ g ∘ₗ LinearMap.inr K _ _) (Φ l).2
  rw [Finset.sum_eq_zero fun e _ => by
    have : (fun j => if e = j then (1 : K) else 0) = Pi.single e 1 := by
      ext j
      simp [Pi.single_apply, eq_comm]
    rw [this]
    exact smul_eq_zero_of_right _ (hB e)] at h3
  rw [h1] at h2
  have h4 : ∑ j, c j * l (S.ev v j).1 = 0 := h2.trans h3
  simpa only [hl] using h4

end
end AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity
