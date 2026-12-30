import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.CentralCocycle

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g n k : ℕ} {α β : Fin g → F}
  {x : Fin n → F}

theorem exists_over_of_central_defect (hP : ProP p F) (hM : MarkSys p α β x) (G : CuspidalGraphOfGroups F k n) (hS : G.Str p x)
    (hC : G.Conn p) (hN : G.Cnt g) {P : Type} [Group P] {z₀ : P} (hzc : z₀ ∈ Subgroup.center P)
    (hzo : orderOf z₀ = p) (φ : ∀ v : Fin (G.r + 1), G.D v →* P) (s : Fin k → P)
    (hφ : ∀ v, IsLocallyConstant (φ v)) (hCmp : G.Cmp φ s) (ψ₁ : F →* P) (hψ₁ : IsLocallyConstant ψ₁)
    (q₁ : Fin (G.r + 1) → P) (hq₁ : q₁ 0 = 1)
    (hw : ∀ v (d : G.D v), (q₁ v * φ v d * (q₁ v)⁻¹)⁻¹ * ψ₁ d ∈ Subgroup.zpowers z₀)
    (hwe : ∀ e, (q₁ (G.vt e) * s e * (q₁ (G.vo e))⁻¹)⁻¹ * ψ₁ (G.t e) ∈ Subgroup.zpowers z₀) :
    ∃ a : (F →* P) × (Fin (G.r + 1) → P), IsLocallyConstant a.1 ∧ a.2 0 = 1 ∧ G.Over φ s a.1 a.2 := by
  have hZc : ∀ w ∈ Subgroup.zpowers z₀, w ∈ Subgroup.center P := fun w hw => Subgroup.zpowers_le.2 hzc hw
  have hιc : ∀ a : ZMod p, ps_ι z₀ a ∈ Subgroup.center P := ps_ι_center hzc
  obtain ⟨W, hW⟩ : ∃ W : ∀ v : Fin (G.r + 1), G.D v → P,
      ∀ v d, W v d = (q₁ v * φ v d * (q₁ v)⁻¹)⁻¹ * ψ₁ d := ⟨_, fun _ _ => rfl⟩
  have hWz : ∀ v d, W v d ∈ Subgroup.zpowers z₀ := fun v d => by rw [hW]; exact hw v d
  have hWc : ∀ v d, W v d ∈ Subgroup.center P := fun v d => hZc _ (hWz v d)
  let c : ∀ v : Fin (G.r + 1), G.D v → ZMod p := fun v d => ps_κ z₀ (W v d)
  let z : Fin k → ZMod p := fun e => ps_κ z₀ ((q₁ (G.vt e) * s e * (q₁ (G.vo e))⁻¹)⁻¹ * ψ₁ (G.t e))
  have hca : ∀ v, ps_Add (c v) := fun v d d' => by
    show ps_κ z₀ (W v (d * d')) = ps_κ z₀ (W v d) + ps_κ z₀ (W v d')
    rw [central_defect_mul G φ ψ₁ q₁ W hW hWc, ps_κ_mul hzo (hWz v d) (hWz v d')]
  have hcl : ∀ v, IsLocallyConstant (c v) := fun v => by
    have : W v = fun d => (q₁ v * φ v d * (q₁ v)⁻¹)⁻¹ * ψ₁ d := funext (hW v)
    show IsLocallyConstant (ps_κ z₀ ∘ W v)
    rw [this]
    exact ((hφ v).comp₂ (hψ₁.comp_continuous continuous_subtype_val)
      (fun a b => (q₁ v * a * (q₁ v)⁻¹)⁻¹ * b)).comp _
  have hce : ∀ e, c (G.vo e) (G.yD (Sum.inl (e, false))) + c (G.vt e) (G.yD (Sum.inl (e, true))) = 0 := by
    intro e
    have h1 := ps_Wedge G hS φ s hCmp ψ₁ q₁ W hW hWc e _ rfl (hZc _ (hwe e))
    show ps_κ z₀ (W (G.vx (Sum.inl (e, false))) (G.yD (Sum.inl (e, false)))) +
      ps_κ z₀ (W (G.vx (Sum.inl (e, true))) (G.yD (Sum.inl (e, true)))) = 0
    rw [← ps_κ_mul hzo (hWz _ _) (hWz _ _), h1, ← ps_ι_zero (g := z₀) (p := p), ps_κ_ι hzo]
  obtain ⟨l, q₂, hl, hlc, hq0, hD, hE⟩ := exists_character_extending_vertex_characters hP hM G hS hC hN c z hca hcl hce
  let ψ : F →* P :=
    { toFun := fun f => ψ₁ f * ps_ι z₀ (-(l f))
      map_one' := by simp only [map_one, ps_add_one hl, neg_zero, ps_ι_zero, mul_one]
      map_mul' := fun a b => by
        show ψ₁ (a * b) * ps_ι z₀ (-(l (a * b))) = ψ₁ a * ps_ι z₀ (-(l a)) * (ψ₁ b * ps_ι z₀ (-(l b)))
        rw [hl, neg_add, ps_ι_add hzo, map_mul]
        calc ψ₁ a * ψ₁ b * (ps_ι z₀ (-l a) * ps_ι z₀ (-l b))
            = ψ₁ a * ψ₁ b * ps_ι z₀ (-l a) * ps_ι z₀ (-l b) := by group
          _ = ψ₁ a * ps_ι z₀ (-l a) * ψ₁ b * ps_ι z₀ (-l b) := by rw [mul_center_mul_comm (hιc _) (ψ₁ a) (ψ₁ b)]
          _ = _ := by group }
  refine ⟨(ψ, fun v => q₁ v * ps_ι z₀ (-(q₂ v))), ?_, ?_, ?_, ?_⟩
  · exact hψ₁.comp₂ hlc (fun a b => a * ps_ι z₀ (-b))
  · show q₁ 0 * ps_ι z₀ (-(q₂ 0)) = 1
    rw [hq₁, hq0, neg_zero, ps_ι_zero, mul_one]

  · intro v d
    show ψ₁ d * ps_ι z₀ (-(l d)) = q₁ v * ps_ι z₀ (-(q₂ v)) * φ v d * (q₁ v * ps_ι z₀ (-(q₂ v)))⁻¹
    rw [hD v d, ps_ι_neg hzo, ps_ι_κ hzo (hWz v d), hW]
    calc ψ₁ d * ((q₁ v * φ v d * (q₁ v)⁻¹)⁻¹ * ψ₁ d)⁻¹ = q₁ v * φ v d * (q₁ v)⁻¹ := by group
      _ = q₁ v * (φ v d * ps_ι z₀ (-(q₂ v))) * (ps_ι z₀ (-(q₂ v)))⁻¹ * (q₁ v)⁻¹ := by group
      _ = q₁ v * (ps_ι z₀ (-(q₂ v)) * φ v d) * (ps_ι z₀ (-(q₂ v)))⁻¹ * (q₁ v)⁻¹ := by
          rw [ps_cm (hιc _) (φ v d)]
      _ = _ := by group
  · intro e
    show ψ₁ (G.t e) * ps_ι z₀ (-(l (G.t e))) =
      q₁ (G.vt e) * ps_ι z₀ (-(q₂ (G.vt e))) * s e * (q₁ (G.vo e) * ps_ι z₀ (-(q₂ (G.vo e))))⁻¹
    have hT : ψ₁ (G.t e) = q₁ (G.vt e) * s e * (q₁ (G.vo e))⁻¹ * ps_ι z₀ (z e) := by
      rw [ps_ι_κ hzo (hwe e)]; group
    have hsum : z e + -(l (G.t e)) = -(q₂ (G.vt e)) + q₂ (G.vo e) := by rw [hE e]; ring
    rw [hT, mul_assoc, ← ps_ι_add hzo, hsum, ps_ι_add hzo]
    set a := ps_ι z₀ (-(q₂ (G.vt e)))
    set b := ps_ι z₀ (q₂ (G.vo e))
    have hb : (ps_ι z₀ (-(q₂ (G.vo e))))⁻¹ = b := by rw [← ps_ι_neg hzo, neg_neg]
    rw [mul_inv_rev, hb]
    calc q₁ (G.vt e) * s e * (q₁ (G.vo e))⁻¹ * (a * b)
        = q₁ (G.vt e) * s e * ((q₁ (G.vo e))⁻¹ * a) * b := by group
      _ = q₁ (G.vt e) * s e * (a * (q₁ (G.vo e))⁻¹) * b := by rw [ps_cm (hιc _) (q₁ (G.vo e))⁻¹]
      _ = q₁ (G.vt e) * (s e * a) * ((q₁ (G.vo e))⁻¹ * b) := by group
      _ = q₁ (G.vt e) * (a * s e) * ((q₁ (G.vo e))⁻¹ * b) := by rw [ps_cm (hιc _) (s e)]
      _ = q₁ (G.vt e) * (a * s e) * (b * (q₁ (G.vo e))⁻¹) := by rw [ps_cm (hιc _) (q₁ (G.vo e))⁻¹]
      _ = _ := by group

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
