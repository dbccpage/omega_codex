import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Heisenberg.EdgeGluingKey

namespace AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {k : ℕ} {L : F → Fin 4 → ℤ_[p]}
  {D : Subgroup F} {g n : ℕ} {α β : Fin g → D} {z : Fin n → D}

theorem exists_cochain_cusp_values_of_relation (hL : IsCharacterQuadruple L) (hD : IsClosed (D : Set F)) (hM : MarkSys p α β z) (a b : Fin g → PadicHeisenbergGroup₂ p)
    (x : Fin n → PadicHeisenbergGroup₂ p) (ha : ∀ i : Fin g, h1 (a i) = L (α i)) (hb : ∀ i : Fin g, h1 (b i) = L (β i))
    (hx : ∀ j : Fin n, h1 (x j) = L (z j)) (ζ : Fin n → ℤ_[p]) (e2 : h2 (rel a b x) + ∑ j, ζ j = 0) :
    ∃ c : F → ℤ_[p], IsCochainWithCoboundary (PulledBackHeisenbergForm L) D c ∧ ∀ j : Fin n, c (z j) = h2 (x j) + ζ j := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  have hi : ∀ i, IsHom p ⊤ fun d : D => L d i := fun i =>
    ActionOnDouble.phi_homComp p D.subtype continuous_subtype_val (hL i)
  have e1 : h1 (rel a b x) = 0 := by
    unfold rel
    rw [hs_comm, h1_mul, heisenberg_mk_fst, zero_add, hs_fst]
    funext i
    simp only [Finset.sum_apply, hx]
    exact ps_hom_rel hM (hi i)
  obtain ⟨t, ht, t1, t2, t3⟩ := SurfaceGroupDouble.dbl_markLim p α β z hM (PadicHeisenbergGroup₂ p) hs_prop a b _ (hs_rel a b x ζ e1 e2)
  obtain ⟨c, hc, hct⟩ := co_of_hom (L := L) t ht fun d => funext fun i => by
    have h := SurfaceGroupDouble.dbl_markUniq p α β z hM (Multiplicative ℤ_[p]) (ActionOnDouble.proP_multiplicative_padicInt p) ((hpr i).comp t)
      (lHom (hi i)) ((continuous_hpr i).comp ht) (lHom_cont _)
      (fun j => congrArg Multiplicative.ofAdd (congrFun ((congrArg h1 (t1 j)).trans (ha j)) i))
      (fun j => congrArg Multiplicative.ofAdd (congrFun ((congrArg h1 (t2 j)).trans (hb j)) i))
      (fun j => congrArg Multiplicative.ofAdd (congrFun ((congrArg h1 (t3 j)).trans (hx j)) i))
    exact Multiplicative.ofAdd.injective (DFunLike.congr_fun h d)
  exact ⟨c, hc, fun j => by rw [hct, t3, heisenberg_mk_snd]⟩

theorem exists_vertex_cochain (hL : IsCharacterQuadruple L) (hD : IsClosed (D : Set F)) (hM : MarkSys p α β z) :
    ∃ c : F → ℤ_[p], IsCochainWithCoboundary (PulledBackHeisenbergForm L) D c := by
  classical
  let R := h2 (rel (fun i => hm (L (α i)) 0) (fun i => hm (L (β i)) 0) fun j => hm (L (z j)) 0)
  obtain ⟨c, hc, -⟩ := exists_cochain_cusp_values_of_relation hL hD hM (fun i => hm (L (α i)) 0) (fun i => hm (L (β i)) 0)
    (fun j => hm (L (z j)) 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (Pi.single ⟨0, hM.1⟩ (-R)) (by rw [Finset.sum_pi_single', if_pos (Finset.mem_univ _), add_neg_cancel])
  exact ⟨c, hc⟩

theorem exists_cochain_add_of_sum_eq_zero (hL : IsCharacterQuadruple L) (hD : IsClosed (D : Set F)) (hM : MarkSys p α β z) {c : F → ℤ_[p]}
    (hc : IsCochainWithCoboundary (PulledBackHeisenbergForm L) D c) (ζ : Fin n → ℤ_[p]) (h0 : ∑ j, ζ j = 0) :
    ∃ c' : F → ℤ_[p], IsCochainWithCoboundary (PulledBackHeisenbergForm L) D c' ∧ ∀ j : Fin n, c' (z j) = c (z j) + ζ j :=
  exists_cochain_cusp_values_of_relation hL hD hM (fun i => coHom hL hc (α i)) (fun i => coHom hL hc (β i)) (fun j => coHom hL hc (z j))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ζ (by
      have h := congrArg (coHom hL hc) hM.2.2.1
      rw [ps_map_rel, map_one] at h
      rw [h0, add_zero]
      exact congrArg h2 h)

theorem exists_cochains_add_flow (G : CuspidalGraphOfGroups F k 0) (hS : G.Str p (nl F)) (hL : IsCharacterQuadruple L) (Λ : GraphFlag k 0 → ℤ_[p]ˣ) (dd : GraphFlag k 0 → F)
    (hΛ : ∀ b : GraphFlag k 0, dd b ∈ G.D (G.vx b) ∧ IsPadicPower₄ p (G.y b) (Λ b) ((dd b)⁻¹ * flagCusp G b * dd b))
    (c : Fin (G.r + 1) → F → ℤ_[p]) (hc : ∀ v : Fin (G.r + 1), IsCochainWithCoboundary (PulledBackHeisenbergForm L) (G.D v) (c v)) (ξ : GraphFlag k 0 → ℤ_[p])
    (hξ : ∀ v : Fin (G.r + 1), ∑ b : {b : GraphFlag k 0 // G.vx b = v}, (Λ b.1 : ℤ_[p]) * ξ b.1 = 0) :
    ∃ c' : Fin (G.r + 1) → F → ℤ_[p], (∀ v : Fin (G.r + 1), IsCochainWithCoboundary (PulledBackHeisenbergForm L) (G.D v) (c' v)) ∧
      ∀ b : GraphFlag k 0, c' (G.vx b) (G.y b) = c (G.vx b) (G.y b) + ξ b := by
  choose c' hc' hz using fun v => exists_cochain_add_of_sum_eq_zero hL (hS.1 v).1 (hS.1 v).2.1 (hc v)
    (fun j => (Λ (G.ev v j).1 : ℤ_[p]) * ξ (G.ev v j).1)
    ((Equiv.sum_comp (G.ev v) fun b => (Λ b.1 : ℤ_[p]) * ξ b.1).trans (hξ v))
  refine ⟨c', hc', fun b => ?_⟩
  have key : ∀ f : F → ℤ_[p], IsCochainWithCoboundary (PulledBackHeisenbergForm L) (G.D (G.vx b)) f →
      (Λ b : ℤ_[p]) * f (G.y b) = f (flagCusp G b) + 2 * PulledBackHeisenbergForm L (dd b)⁻¹ (flagCusp G b) := fun f hf => by
    rw [← (cochain_padicPow hL (hS.1 _).1 hf (G.hy b) (hΛ b).2).2,
      ← co_conj hL hf (inv_mem (hΛ b).1) (flagCusp G b).2, inv_inv]
  have h3 := hz (G.vx b) ((G.ev (G.vx b)).symm ⟨b, rfl⟩)
  rw [Equiv.apply_symm_apply] at h3
  refine mul_left_cancel₀ (Λ b).ne_zero ?_
  rw [mul_add, key _ (hc' _), key _ (hc _)]
  exact (congrArg (· + _) h3).trans (add_right_comm _ _ _)

end
end AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
