import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.VertexGroupInjectivity.Circulations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.VertexGroupInjectivity.Flows

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal.VertexGroupInjectivity₂
open AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalDataConverse AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity
noncomputable section
variable {K : Type} [Field K] {k : ℕ} (S : NodalGraphShape k 0)

theorem exists_const_of_linearForm_vanishing {V E M : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [AddCommGroup M]
    (G : ((V → K) × (E → K)) →ₗ[K] K) (T : V → Prop) (C : AddSubgroup M) (r : E → M → K)
    (hr : ∀ e μ μ', r e (μ + μ') = r e μ + r e μ')
    (hZ : ∀ μ ∈ C, ∀ (a : V → K) (c : E → K), ∑ w, a w = ∑ e, c e → (∀ w, ¬ T w → a w = 0) →
      (∀ e, r e μ = 0 → c e = 0) → G (a, c) = 0) :
    ∃ κ : K, (∀ w, T w → G (Pi.single w 1, 0) = κ) ∧ ∀ e, ∀ μ ∈ C, r e μ ≠ 0 → G (0, Pi.single e 1) = -κ := by
  have h1 : ∀ w, T w → ∀ w', ¬ T w' → (Pi.single w 1 : V → K) w' = 0 := fun w h w' h' =>
    Pi.single_eq_of_ne (fun e : w' = w => h' (e ▸ h)) _
  have h2 : ∀ e μ, r e μ ≠ 0 → ∀ e', r e' μ = 0 → (Pi.single e 1 : E → K) e' = 0 := fun e μ h e' h' =>
    Pi.single_eq_of_ne (fun q : e' = e => h (q ▸ h')) _
  by_cases hw : ∃ w, T w
  · obtain ⟨w0, h0⟩ := hw
    refine ⟨G (Pi.single w0 1, 0), fun w h => ?_, fun e μ hμ h => ?_⟩
    · have := hZ 0 C.zero_mem (Pi.single w 1 - Pi.single w0 1) 0 (by simp [Finset.sum_sub_distrib])
        (fun w' h' => by rw [Pi.sub_apply, h1 w h w' h', h1 w0 h0 w' h', sub_zero]) fun _ _ => rfl
      rw [← sub_eq_zero, ← map_sub, Prod.mk_sub_mk, sub_zero, this]
    · have := hZ μ hμ (Pi.single w0 1) (Pi.single e 1) (by simp) (h1 w0 h0) (h2 e μ h)
      rw [eq_neg_iff_add_eq_zero, ← map_add, Prod.mk_add_mk, zero_add, add_zero, this]
  by_cases he : ∃ e, ∃ μ ∈ C, r e μ ≠ 0
  · obtain ⟨e0, μ0, c0, h0⟩ := he
    refine ⟨-G (0, Pi.single e0 1), fun w h => absurd ⟨w, h⟩ hw, fun e μ hμ h => ?_⟩
    obtain ⟨ν, hν, n1, n2⟩ : ∃ ν ∈ C, r e ν ≠ 0 ∧ r e0 ν ≠ 0 := by
      by_cases a1 : r e0 μ = 0
      · by_cases a2 : r e μ0 = 0
        · exact ⟨μ + μ0, C.add_mem hμ c0, by rwa [hr, a2, add_zero], by rwa [hr, a1, zero_add]⟩
        · exact ⟨μ0, c0, a2, h0⟩
      · exact ⟨μ, hμ, h, a1⟩
    have := hZ ν hν 0 (Pi.single e 1 - Pi.single e0 1) (by simp [Finset.sum_sub_distrib]) (fun _ _ => rfl)
      fun e' h' => by rw [Pi.sub_apply, h2 e ν n1 e' h', h2 e0 ν n2 e' h', sub_zero]
    rw [neg_neg, ← sub_eq_zero, ← map_sub, Prod.mk_sub_mk, sub_zero, this]
  · exact ⟨0, fun w h => absurd ⟨w, h⟩ hw, fun e μ hμ h => absurd ⟨e, μ, hμ, h⟩ he⟩

theorem linearForm_eq_zero_of_sum_eq_zero (hS : IsStableConnectedLegless S) (v : Fin (S.r + 1)) (c : Fin (S.nv v) → K)
    (hR : ∀ (μ l : GraphFlag k 0 → K) (σ : Fin k → K), (∀ w, ∑ j : Fin (S.nv w), μ (S.ev w j).1 = 0) →
      (∀ e, μ (Sum.inl (e, false)) + μ (Sum.inl (e, true)) = 0) →
      (∀ w, w = v ∨ S.gv w = 0 → ∑ j : Fin (S.nv w), l (S.ev w j).1 = 0) →
      (∀ e, l (Sum.inl (e, false)) + l (Sum.inl (e, true)) = μ (Sum.inl (e, false)) * σ e) →
      ∑ j, c j * l (S.ev v j).1 = 0)
    (ξ : Fin (S.nv v) → K) (hξ : ∑ j, ξ j = 0) : ∑ j, c j * ξ j = 0 := by
  classical
  let Φ : (GraphFlag k 0 → K) →ₗ[K] (Fin (S.r + 1) → K) × (Fin k → K) :=
    { toFun := fun l => (fun w => ∑ j : Fin (S.nv w), l (S.ev w j).1,
        fun e => l (Sum.inl (e, false)) + l (Sum.inl (e, true)))
      map_add' := fun l l' => by
        ext <;> simp [Finset.sum_add_distrib]
        ring
      map_smul' := fun a l => by ext <;> simp [Finset.mul_sum, mul_add] }
  let L : (GraphFlag k 0 → K) →ₗ[K] K :=
    { toFun := fun l => ∑ j, c j * l (S.ev v j).1
      map_add' := fun l l' => by simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun a l => by simp [Finset.mul_sum, mul_left_comm] }
  obtain ⟨G, hL⟩ : ∃ G : ((Fin (S.r + 1) → K) × (Fin k → K)) →ₗ[K] K, ∀ l, L l = G (Φ l) := by
    have : L ∈ (LinearMap.ker Φ).dualAnnihilator := (Submodule.mem_dualAnnihilator L).2 fun l hl =>
      hR 0 l 0 (by simp) (by simp) (fun w _ => congrFun (congrArg Prod.fst hl) w)
        fun e => (congrFun (congrArg Prod.snd hl) e).trans (by simp)
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at this
    obtain ⟨G, hG⟩ := this
    exact ⟨G, fun l => (LinearMap.congr_fun hG l).symm⟩
  let C : AddSubgroup (GraphFlag k 0 → K) := (LinearMap.ker Φ).toAddSubgroup
  obtain ⟨κ, k1, k2⟩ := exists_const_of_linearForm_vanishing G (fun w => w ≠ v ∧ 0 < S.gv w) C (fun e μ => μ (Sum.inl (e, false)))
    (fun _ _ _ => rfl) (fun μ hμ a c' h ha hc => by
      obtain ⟨l, h1, h2, -⟩ := exists_flow_with_prescribed_sums S hS.2.2 a c' Fin.elim0 (by simpa using h)
      have e : Φ l = (a, c') := Prod.ext (funext h1) (funext h2)
      rw [← e, ← hL]
      refine hR μ l (fun e => c' e / μ (Sum.inl (e, false))) (congrFun (congrArg Prod.fst hμ))
        (congrFun (congrArg Prod.snd hμ)) (fun w hw => (h1 w).trans (ha w fun h' => ?_)) fun e => ?_
      · rcases hw with hw | hw
        · exact h'.1 hw
        · omega
      · rw [h2]
        by_cases h0 : μ (Sum.inl (e, false)) = 0
        · rw [hc e h0, h0, zero_mul]
        · rw [mul_div_cancel₀ _ h0])
  have hd1 : ∀ b, (Φ (Pi.single b 1)).1 = Pi.single (S.vx b) 1 := fun b => funext fun w => by
    show ∑ j : Fin (S.nv w), (Pi.single b 1 : GraphFlag k 0 → K) (S.ev w j).1 = _
    rw [sum_flags_at_vertex_eq_sum_ite S w (Pi.single b 1 : GraphFlag k 0 → K), Finset.sum_eq_single b (fun b' _ h => by simp [h]) (by simp)]
    simp [Pi.single_apply, eq_comm]
  have hd0 : ∀ b, S.vx b ≠ v → L (Pi.single b 1) = 0 := fun b hb => by
    show ∑ j, c j * (Pi.single b 1 : GraphFlag k 0 → K) (S.ev v j).1 = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    have h : (S.ev v j).1 ≠ b := fun h => hb (h ▸ (S.ev v j).2)
    rw [Pi.single_eq_of_ne h, mul_zero]
  have hB : ∀ e, G (0, Pi.single e 1) + κ = 0 := by
    intro e0
    by_contra he0
    obtain ⟨μ, m1, m2, e, he, m3⟩ := exists_nonzero_circulation₂ S hS.2.1 v (fun w => G (Pi.single w 1, 0) - κ)
      (fun e => G (0, Pi.single e 1) + κ) (fun w hw hg0 => sub_eq_zero.2 (k1 w ⟨hw, hg0⟩)) (fun e s h => by
      have h1 : Φ (Pi.single (Sum.inl (e, s)) 1) = (Pi.single (S.vx (Sum.inl (e, s))) 1, 0) + (0, Pi.single e 1) := by
        refine Prod.ext (by simp [hd1]) (funext fun e' => ?_)
        show (Pi.single (Sum.inl (e, s)) 1 : GraphFlag k 0 → K) _ + (Pi.single (Sum.inl (e, s)) 1 : GraphFlag k 0 → K) _ = _
        cases s <;> simp [Pi.single_apply]
      have h2 := hd0 _ h
      rw [hL, h1, map_add] at h2
      linear_combination h2) (fun j => j.elim0) e0 he0
    exact he (by rw [k2 e μ (Prod.ext (funext m1) (funext m2)) m3, neg_add_cancel])
  let l : GraphFlag k 0 → K := fun b => if h : S.vx b = v then ξ ((S.ev v).symm ⟨b, h⟩) else 0
  have hl : ∀ j, l (S.ev v j).1 = ξ j := fun j => by simp [l, (S.ev v j).2]
  have h0 : ∀ w, ∑ j : Fin (S.nv w), l (S.ev w j).1 = 0 := fun w => by
    by_cases h : w = v
    · subst h
      simp only [hl, hξ]
    · exact Finset.sum_eq_zero fun j _ => dif_neg fun h' => h ((S.ev w j).2.symm.trans h')
  have h1 : Φ l = (0, (Φ l).2) := Prod.ext (funext h0) rfl
  have h5 : ∑ e, (Φ l).2 e = 0 := (sum_vertices_flags_eq_sum_edges S l).symm.trans (Finset.sum_eq_zero fun w _ => h0 w)
  have h2 := hL l
  have h3 := LinearMap.pi_apply_eq_sum_univ (G ∘ₗ LinearMap.inr K _ _) (Φ l).2
  rw [Finset.sum_congr rfl (g := fun e => (Φ l).2 e * -κ) fun e _ => by
    have : (fun j => if e = j then (1 : K) else 0) = Pi.single e 1 := by
      ext j
      simp [Pi.single_apply, eq_comm]
    rw [this]
    exact congrArg _ (eq_neg_of_add_eq_zero_left (hB e)), ← Finset.sum_mul, h5, zero_mul] at h3
  rw [h1] at h2
  have h4 : ∑ j, c j * l (S.ev v j).1 = 0 := h2.trans h3
  simpa only [hl] using h4

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal.VertexGroupInjectivity₂
