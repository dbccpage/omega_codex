import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.EdgeGroupInclusion
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)}
    {k : ℕ} {c : Fin k → F} {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
    [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V] {o t : procyclicCosetSpace c → V}
    {R : ℕ} {r : Fin R → V} {ωs : Fin k × Bool → Fin R} {xs : Fin k × Bool → F}

theorem level_fam (hD : ConnectingMapJumps p) (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    (hT : isProfiniteTreeModP p c V o t) (hR : Reps c o t r ωs xs) (hc : ∀ s, c s ≠ 1)
    (hN : NoUnitVectorIsJump p c r ωs xs) :
    ∃ ε : Fin k → ℤ_[p]ˣ, ∀ h : Fin R → F → ℤ_[p], (∀ ω, IsHom p (stabilizer F (r ω)) (h ω)) →
        ∑ s, (ε s : ℤ_[p]) * vertexFamilyJump c ωs xs h s = 0 := by
  classical
  have hD' := hD F g a b k c V o t hP hS hT R r ωs xs hR hc
  have hex : ∀ m : ℕ, ∃ u : Fin k → ZMod (p ^ m), 1 ≤ m →
      (∀ h : Fin R → F → ZMod (p ^ m), (∀ ω, IsHomModPrimePow p m (stabilizer F (r ω)) (h ω)) →
        ∑ s, u s * (h (ωs (s, true)) ((xs (s, true))⁻¹ * c s * xs (s, true)) -
          h (ωs (s, false)) ((xs (s, false))⁻¹ * c s * xs (s, false))) = 0) ∧
      ∀ s, (((u s).val : ℕ) : ZMod p) ≠ 0 := by
    intro m
    by_cases hm : 1 ≤ m
    · obtain ⟨u, h1, h2⟩ := hD' m hm
      refine ⟨u, fun _ => ⟨h1, fun s0 h0 => hN s0 (h2 (fun s => if s = s0 then 1 else 0) ?_)⟩⟩
      rw [Finset.sum_eq_single s0 (fun s _ hs => by rw [if_neg hs, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one, h0]
    · exact ⟨0, fun h => absurd h hm⟩
  choose u hu using hex
  obtain ⟨ε, hε⟩ := lim_padic p u (fun m hm s => (hu m hm).2 s)
  refine ⟨ε, fun h hh => hε _ (fun m hm => ?_)⟩
  have e := (hu m hm).1 (fun ω x => PadicInt.toZModPow m (h ω x)) (fun ω => isHomModPrimePow_toZModPow p m _ _ (hh ω))
  rw [← e]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold vertexFamilyJump
  rw [map_sub]

theorem toZMod_relation_proportional (hD : ConnectingMapJumps p) (hL : ModPHomLiftsToPadicInt p) (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    (hT : isProfiniteTreeModP p c V o t) (hR : Reps c o t r ωs xs) (hc : ∀ s, c s ≠ 1)
    (hN : NoUnitVectorIsJump p c r ωs xs) :
    ∃ ub : Fin k → ZMod p, (∀ s, ub s ≠ 0) ∧ ∀ z : Fin k → ℤ_[p],
      (∀ h : Fin R → F → ℤ_[p], (∀ ω, IsHom p (stabilizer F (r ω)) (h ω)) →
        ∑ s, z s * vertexFamilyJump c ωs xs h s = 0) →
      ∀ s s', PadicInt.toZMod (z s) * ub s' = PadicInt.toZMod (z s') * ub s := by
  classical
  obtain ⟨u, -, h2⟩ := hD F g a b k c V o t hP hS hT R r ωs xs hR hc 1 le_rfl
  refine ⟨fun s => (((u s).val : ℕ) : ZMod p), fun s0 h0 =>
    hN s0 (h2 (fun s => if s = s0 then 1 else 0) ?_), fun z hz s s' => ?_⟩
  · rw [Finset.sum_eq_single s0 (fun s _ hs => by rw [if_neg hs, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one]
    exact h0
  set ub : Fin k → ZMod p := fun s => (((u s).val : ℕ) : ZMod p) with hub
  obtain ⟨h, hh, hj⟩ := h2 (fun i => (if i = s then ub s' else 0) - (if i = s' then ub s else 0)) (by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    show ub s * ub s' - ub s' * ub s = 0
    ring)
  choose l hl hlr using fun ω => hL F g a b hP hS (stabilizer F (r ω)) (isClosed_vertex_stabilizer _) (h ω) (hh ω)
  have e2 := congrArg PadicInt.toZMod (hz l hl)
  rw [map_sum, map_zero] at e2
  have e3 : ∀ i, PadicInt.toZMod (z i * vertexFamilyJump c ωs xs l i) = PadicInt.toZMod (z i) *
      ((if i = s then ub s' else 0) - (if i = s' then ub s else 0)) := by
    intro i
    rw [map_mul, ← hj i]
    unfold vertexFamilyJump
    rw [map_sub, hlr _ _ (flag_conj_mem_stabilizer p hT hR (i, true)), hlr _ _ (flag_conj_mem_stabilizer p hT hR (i, false))]
  simp only [e3, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at e2
  exact sub_eq_zero.1 e2
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
