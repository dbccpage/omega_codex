import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.PadicExponents

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {n k : ℕ} {x : Fin n → F}

theorem padicPower_restrict_closed {H : Subgroup F} (hH : IsClosed (H : Set F)) {y w : F} (hy : y ∈ H) (hw : w ∈ H)
    {u : ℤ_[p]} (h : IsPadicPower₄ p y u w) : IsPadicPower₄ p (⟨y, hy⟩ : H) u ⟨w, hw⟩ := by
  obtain ⟨e, he, he1, heu⟩ := h
  have hmem : ∀ a, e a ∈ H := fun a => (Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.2 hy) hH) (he1 ▸ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p e he a)
  exact ⟨e.codRestrict H hmem, he.subtype_mk _, Subtype.ext he1, Subtype.ext heu⟩

theorem ps_flow (G : CuspidalGraphOfGroups F k n) (hS : G.Str p x) (hPP : G.IsProPPresentation p) (Λ : GraphFlag k n → ℤ_[p]ˣ) (dd : GraphFlag k n → F)
    (hΛ : ∀ b, dd b ∈ G.D (G.vx b) ∧ IsPadicPower₄ p (G.y b) (Λ b) ((dd b)⁻¹ * flagCusp G b * dd b))
    (ξ : GraphFlag k n → ℤ_[p]) (hξe : ∀ e, ξ (Sum.inl (e, true)) = -ξ (Sum.inl (e, false)))
    (hξv : ∀ v, ∑ b : {b : GraphFlag k n // G.vx b = v}, (Λ b.1 : ℤ_[p]) * ξ b.1 = 0) :
    ∃ l : F → ℤ_[p], IsHom p ⊤ l ∧ ∀ b, l (G.y b) = ξ b := by
  have hcpt : ∀ v, CompactSpace (G.D v) := fun v => isCompact_iff_compactSpace.1 (hS.1 v).1.isCompact
  have hφ : ∀ v, ∃ φ : G.D v →* Multiplicative ℤ_[p], Continuous φ ∧ ∀ j,
      φ (G.z v j) = Multiplicative.ofAdd ((Λ (G.ev v j).1 : ℤ_[p]) * ξ (G.ev v j).1) := by
    intro v
    have := hcpt v
    obtain ⟨φ, hc, -, -, hz⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_markLim p (G.α v) (G.β v) (G.z v) (hS.1 v).2.1
      (Multiplicative ℤ_[p]) (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ActionOnDouble.proP_multiplicative_padicInt p) (fun _ => 1) (fun _ => 1)
      (fun j => Multiplicative.ofAdd ((Λ (G.ev v j).1 : ℤ_[p]) * ξ (G.ev v j).1)) (by
        apply Multiplicative.toAdd.injective
        rw [AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.toAdd_rel_eq_sum]
        simp only [toAdd_ofAdd, toAdd_one]
        rw [Equiv.sum_comp (G.ev v) (fun b => (Λ b.1 : ℤ_[p]) * ξ b.1)]
        exact hξv v)
    exact ⟨φ, hc, hz⟩
  choose φ hφc hφz using hφ
  have hφy : ∀ b, Multiplicative.toAdd (φ (G.vx b) (G.yD b)) = ξ b := by
    intro b
    have hl := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ActionOnDouble.phi_homOf p (φ (G.vx b)) (hφc _)
    obtain ⟨hdm, hpw⟩ := hΛ b
    have hzm : (dd b)⁻¹ * flagCusp G b * dd b ∈ G.D (G.vx b) :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hdm) (flagCusp G b).2) hdm
    have h1 := character_padicPower hl (padicPower_restrict_closed (hS.1 _).1 (G.hy b) hzm hpw)
    have h2 : (⟨(dd b)⁻¹ * flagCusp G b * dd b, hzm⟩ : G.D (G.vx b)) =
        ⟨dd b, hdm⟩⁻¹ * flagCusp G b * (⟨dd b, hdm⟩⁻¹)⁻¹ := Subtype.ext (by simp)
    rw [h2, AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ActionOnDouble.phi_conj p hl] at h1
    have h3 := hφz (G.vx b) ((G.ev (G.vx b)).symm ⟨b, rfl⟩)
    simp only [Equiv.apply_symm_apply] at h3
    rw [show flagCusp G b = G.z _ ((G.ev (G.vx b)).symm ⟨b, rfl⟩) from rfl, h3, toAdd_ofAdd] at h1
    exact (mul_left_cancel₀ (Λ b).ne_zero h1).symm
  obtain ⟨a, ⟨hac, -, hO⟩, -⟩ := hPP (Multiplicative ℤ_[p]) (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ActionOnDouble.proP_multiplicative_padicInt p) φ (fun _ => 1)
    hφc (fun e => by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_inv, toAdd_one]
      rw [hφy, hφy, hξe]; ring)
  refine ⟨fun f => Multiplicative.toAdd (a.1 f), AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ActionOnDouble.phi_homOf p a.1 hac, fun b => ?_⟩
  show Multiplicative.toAdd (a.1 (G.yD b)) = ξ b
  rw [hO.1 _ (G.yD b)]
  simp only [toAdd_mul, toAdd_inv]
  rw [hφy]; abel

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
