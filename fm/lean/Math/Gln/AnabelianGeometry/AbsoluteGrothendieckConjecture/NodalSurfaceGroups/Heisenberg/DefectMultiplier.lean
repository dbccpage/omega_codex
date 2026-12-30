import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Heisenberg.EdgeVectors

namespace AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {k : ℕ} {L : F → Fin 4 → ℤ_[p]}

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem hom_smul (κ : ℤ_[p]) {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) : IsHom p ⊤ fun x : F => κ * l x :=
  ⟨continuousOn_const.mul hl.1, fun x hx y hy => by beta_reduce; rw [hl.2 x hx y hy, mul_add]⟩

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem isCharacterQuadruple_of_isHom {l1 l2 l3 l4 : F → ℤ_[p]} (k1 : IsHom p ⊤ l1) (k2 : IsHom p ⊤ l2) (k3 : IsHom p ⊤ l3)
    (k4 : IsHom p ⊤ l4) : IsCharacterQuadruple fun x : F => ![l1 x, l2 x, l3 x, l4 x] := by
  intro i
  fin_cases i
  exacts [k1, k2, k3, k4]

theorem exists_multiplier_defect_ne_zero (G : CuspidalGraphOfGroups F k 0) (hS : G.Str p (nl F)) (hPP : G.IsProPPresentation p) (hL : IsCharacterQuadruple L)
    (Λ : GraphFlag k 0 → ℤ_[p]ˣ) (dd : GraphFlag k 0 → F)
    (hΛ : ∀ b : GraphFlag k 0, dd b ∈ G.D (G.vx b) ∧ IsPadicPower₄ p (G.y b) (Λ b) ((dd b)⁻¹ * flagCusp G b * dd b))
    (c : Fin (G.r + 1) → F → ℤ_[p]) (hc : ∀ v : Fin (G.r + 1), IsCochainWithCoboundary (PulledBackHeisenbergForm L) (G.D v) (c v)) {g : ℕ} (a b : Fin g → F)
    (hr : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1) (h0 : ∑ i, PulledBackHeisenbergForm L (a i) (b i) ≠ 0) :
    ∃ (μ : Fin k → ℚ_[p]) (m : Fin (G.r + 1) → ℚ_[p]), ∑ e, μ e * (dl G (PulledBackHeisenbergForm L) c e : ℚ_[p]) ≠ 0 ∧
      ∀ b : GraphFlag k 0, ((Λ b : ℤ_[p]) : ℚ_[p]) * m (G.vx b) = μ (ed b) := by
  refine (jump_or_exists_multiplier_padic G (fun b => (Λ b : ℤ_[p])) (dl G (PulledBackHeisenbergForm L) c)).resolve_left ?_
  rintro ⟨κ, ξ, hκ, h1, h2⟩
  have hL' := isCharacterQuadruple_of_isHom (hom_smul κ (hL 0)) (hL 1) (hom_smul κ (hL 2)) (hL 3)
  set L' : F → Fin 4 → ℤ_[p] := fun x => ![κ * L x 0, L x 1, κ * L x 2, L x 3]
  have hW : ∀ x y, PulledBackHeisenbergForm L' x y = κ * PulledBackHeisenbergForm L x y := fun x y => by
    simp [PulledBackHeisenbergForm, wf, L']
    ring
  obtain ⟨c', hc', hy⟩ := exists_cochains_add_flow G hS hL' Λ dd hΛ (fun v x => κ * c v x) (fun v =>
    ⟨continuousOn_const.mul (hc v).1, fun x hx y hy => by
      beta_reduce; rw [(hc v).2 x hx y hy, hW]; ring⟩) (fun b => -ξ b)
    (fun v => by simp only [mul_neg, Finset.sum_neg_distrib, h2 v, neg_zero])
  have h3 := sum_cocycle_eq_zero_of_cochains_glue G hS hPP hL' c' hc' (fun e => by
    have k0 := hy (Sum.inl (e, false))
    have k1 := hy (Sum.inl (e, true))
    have k2 := h1 e
    unfold dl CuspidalGraphOfGroups.vo CuspidalGraphOfGroups.vt at *
    rw [hW]
    linear_combination k0 + k1 - k2) a b hr
  simp only [hW, ← Finset.mul_sum] at h3
  exact h0 ((mul_eq_zero.1 h3).resolve_left hκ)

theorem surfaceSystem_prod_commutators_eq_one {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hM : SurfSys p ⊤ g a b) :
    (List.ofFn fun i => (a i : F) * b i * (a i : F)⁻¹ * (b i : F)⁻¹).prod = 1 := by
  have h := congrArg (⊤ : Subgroup F).subtype hM.2.1
  rw [map_list_prod, List.map_ofFn, map_one] at h
  exact h

theorem exists_unit_padicPow_flag_generator {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F) (hM : SurfSys p ⊤ g a b)
    (G : CuspidalGraphOfGroups F k 0) (hS : G.Str p (nl F)) (f : GraphFlag k 0) :
    ∃ (u : ℤ_[p]ˣ) (d : F), d ∈ G.D (G.vx f) ∧ IsPadicPower₄ p (G.y f) u (d⁻¹ * flagCusp G f * d) := by
  obtain ⟨hcl, hMv, hcyc⟩ := hS.1 (G.vx f)
  obtain ⟨d, hd, hC⟩ := hcyc ((G.ev (G.vx f)).symm ⟨f, rfl⟩)
  rw [Equiv.apply_symm_apply] at hC
  have hz1 : (flagCusp G f : F) ≠ 1 := by
    intro h1
    have : CompactSpace (G.D (G.vx f)) := isCompact_iff_compactSpace.1 hcl.isCompact
    have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution.kap_pow_ne p hMv ((G.ev (G.vx f)).symm ⟨f, rfl⟩) 0
    rw [pow_zero, pow_one] at this
    exact this (Subtype.ext h1)
  obtain ⟨u, hu⟩ := NodalSurfaceGroup.exists_unit_padicPow_of_procyclic_eq hP hM hz1 hC.symm
  refine ⟨u⁻¹, d, hd, ?_⟩
  have h2 := padicPower_conj d⁻¹ (padicPower_symm hu)
  rwa [inv_inv, show d⁻¹ * (d * G.y f * d⁻¹) * d = G.y f by group] at h2

end
end AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
