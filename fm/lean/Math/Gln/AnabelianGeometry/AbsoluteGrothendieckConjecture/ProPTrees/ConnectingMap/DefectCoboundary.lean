import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.JumpRelation

namespace AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {R : Type} [CommRing R]
  {k : ℕ} (c : Fin k → F) {V : Type} [TopologicalSpace V] [MulAction F V] [ContinuousSMul F V]
  (o t : procyclicCosetSpace c → V)

theorem edge_mk_eq_smul_base (i : Fin k) (x : F) :
    (⟨i, (x : F ⧸ Cyc (c i))⟩ : procyclicCosetSpace c) = x • baseEdge c i := by
  rw [baseEdge_eq_mk_one, smul_edge_mk, mul_one]

theorem crossed_smul (Ψ : F → LocallyConstant V R)
    (hΨ : ∀ g g' v, Ψ (g * g') v = Ψ g v + Ψ g' (g⁻¹ • v)) (g x : F) (w : V) :
    Ψ g (x • w) = Ψ (x⁻¹ * g) w - Ψ x⁻¹ w := by
  rw [hΨ, inv_inv]; ring

theorem connectingMap_part1
    (heo : ∀ (g : F) e, o (g • e) = g • o e) (het : ∀ (g : F) e, t (g • e) = g • t e)
    (L : LocallyConstant (procyclicCosetSpace c) R → LocallyConstant V R) (hL : ∀ h e, L h (t e) - L h (o e) = h e)
    (hker : ∀ f : LocallyConstant V R, (∀ e, f (t e) = f (o e)) → ∃ s, ∀ v, f v = s) (v0 : V)
    (T χ : Fin k → F → R) (hT : ∀ i x, ∀ y ∈ Cyc (c i), T i (x * y) = T i x + χ i y)
    (hTl : ∀ i, IsLocallyConstant (T i))
    {NR : ℕ} (r : Fin NR → V) (ωs : Fin k × Bool → Fin NR) (xs : Fin k × Bool → F)
    (hxs : ∀ f, xs f • r (ωs f) = baseEdgeEndpoint c o t f) (h : Fin NR → F → R)
    (Ψ : F → LocallyConstant V R) (hΨ : ∀ g g' v, Ψ (g * g') v = Ψ g v + Ψ g' (g⁻¹ • v))
    {U : Subgroup F} (hUo : IsOpen (U : Set F)) (hΨU : ∀ g, ∀ u ∈ U, Ψ (g * u) = Ψ g)
    (hΨh : ∀ ω, ∀ y ∈ stabilizer F (r ω), Ψ y (r ω) = h ω y) (θ : Fin k → R)
    (hθ : ∀ i, ∀ z ∈ Cyc (c i), h (ωs (i, true)) ((xs (i, true))⁻¹ * z * xs (i, true)) -
        h (ωs (i, false)) ((xs (i, false))⁻¹ * z * xs (i, false)) = θ i * χ i z) :
    ∃ κ : F → R, IsLocallyConstant κ ∧ ∀ x y,
      cocycleDefect v0 (normalisedLift L v0 (edgeCocycle c T χ hT hTl θ)) x y = κ x + κ y - κ (x * y) := by
  let J : Fin k → F → R := fun i x => Ψ x⁻¹ (t (baseEdge c i)) - Ψ x⁻¹ (o (baseEdge c i))
  have hΨc : ∀ (i : Fin k) (b : Bool) (w : F), w ∈ Cyc (c i) →
      Ψ w⁻¹ (baseEdgeEndpoint c o t (i, b)) = h (ωs (i, b)) ((xs (i, b))⁻¹ * w⁻¹ * xs (i, b)) := by
    intro i b w hw
    have hfix : w⁻¹ • (xs (i, b) • r (ωs (i, b))) = xs (i, b) • r (ωs (i, b)) := by
      rw [hxs]
      have hw' : w⁻¹ ∈ Cyc (c i) := (Cyc (c i)).inv_mem hw
      cases b
      · show w⁻¹ • o (baseEdge c i) = o (baseEdge c i)
        rw [← heo, smul_baseEdge_of_mem_cyc c i _ hw']
      · exact smul_terminal_eq_of_mem_cyc c t het i _ hw'
    rw [← hxs, ← crossed_conj Ψ hΨ _ _ _ hfix, hΨh]
    rw [mem_stabilizer_iff, mul_smul, mul_smul, hfix, inv_smul_smul]
  have hχinv : ∀ i, ∀ w ∈ Cyc (c i), χ i w⁻¹ = - χ i w := by
    intro i w hw
    have h1 := hT i w⁻¹ w hw
    have h2 := hT i 1 w⁻¹ ((Cyc (c i)).inv_mem hw)
    rw [inv_mul_cancel] at h1
    rw [one_mul] at h2
    rw [h2] at h1
    linear_combination -h1
  have hJ : ∀ i x, ∀ w ∈ Cyc (c i), J i (x * w) = J i x - θ i * χ i w := by
    intro i x w hw
    have ht := hΨc i true w hw
    have ho := hΨc i false w hw
    have hθw := hθ i w⁻¹ ((Cyc (c i)).inv_mem hw)
    have hft : w • t (baseEdge c i) = t (baseEdge c i) := smul_terminal_eq_of_mem_cyc c t het i w hw
    have hfo : w • o (baseEdge c i) = o (baseEdge c i) := by rw [← heo, smul_baseEdge_of_mem_cyc c i w hw]
    show Ψ (x * w)⁻¹ (t (baseEdge c i)) - Ψ (x * w)⁻¹ (o (baseEdge c i)) = _
    rw [mul_inv_rev, hΨ, hΨ, inv_inv, hft, hfo]
    show Ψ w⁻¹ (baseEdgeEndpoint c o t (i, true)) + _ - (Ψ w⁻¹ (baseEdgeEndpoint c o t (i, false)) + _) = _
    rw [ht, ho]
    rw [hχinv i w hw] at hθw
    show _ = (Ψ x⁻¹ (t (baseEdge c i)) - Ψ x⁻¹ (o (baseEdge c i))) - θ i * χ i w
    linear_combination hθw
  let μf : procyclicCosetSpace c → R := fun e => Quotient.liftOn' e.2 (fun x => θ e.1 * T e.1 x + J e.1 x)
    (fun x y hxy => by
      rw [QuotientGroup.leftRel_apply] at hxy
      have e1 : y = x * (x⁻¹ * y) := by group
      show θ e.1 * T e.1 x + J e.1 x = θ e.1 * T e.1 y + J e.1 y
      rw [e1, hT _ _ _ hxy, hJ _ _ _ hxy]
      ring)
  have hμ : ∀ (i : Fin k) (x : F), μf ⟨i, (x : F ⧸ Cyc (c i))⟩ = θ i * T i x + J i x := fun _ _ => rfl
  have hΨlc : ∀ w : V, IsLocallyConstant fun g : F => Ψ g w :=
    fun w => isLocallyConstant_of_mul_right_invariant hUo (fun x u hu => by rw [hΨU x u hu])
  have hμlc : IsLocallyConstant μf := isLocallyConstant_edge_of_forall c μf (fun i => by
    show IsLocallyConstant fun x : F => θ i * T i x + (Ψ x⁻¹ (t (baseEdge c i)) - Ψ x⁻¹ (o (baseEdge c i)))
    exact (IsLocallyConstant.mul (IsLocallyConstant.const _) (hTl i)).add
      (((hΨlc _).comp_continuous continuous_inv).sub ((hΨlc _).comp_continuous continuous_inv)))
  let μ : LocallyConstant (procyclicCosetSpace c) R := ⟨μf, hμlc⟩
  let M := L μ
  let ψ := normalisedLift L v0 (edgeCocycle c T χ hT hTl θ)
  let κ : F → R := fun g => ψ g v0 - Ψ g v0 - (M v0 - M (g⁻¹ • v0))
  have key : ∀ g v, ψ g v = Ψ g v + (M v - M (g⁻¹ • v)) + κ g := by
    intro g
    let A : LocallyConstant V R := ψ g - Ψ g -
      (M - M.comap ⟨fun v => g⁻¹ • v, continuous_const_smul _⟩) - LocallyConstant.const V (κ g)
    have hA : ∀ v, A v = ψ g v - Ψ g v - (M v - M (g⁻¹ • v)) - κ g := fun v => rfl
    have hz := eq_zero_of_jumps_eq_zero_of_apply_eq_zero v0 hker A (fun e => by
      obtain ⟨i, x, rfl⟩ := exists_edge_eq_mk c e
      rw [hA, hA]
      have h1 : ψ g (x • t (baseEdge c i)) - ψ g (x • o (baseEdge c i)) = θ i * (T i x - T i (g⁻¹ * x)) := by
        rw [← het, ← heo, ← edge_mk_eq_smul_base]; exact psi_jump L v0 hL _ g _
      have h2 : M (x • t (baseEdge c i)) - M (x • o (baseEdge c i)) = θ i * T i x + J i x := by
        rw [← het, ← heo, ← edge_mk_eq_smul_base]; exact hL μ _
      have h3 : M (g⁻¹ • x • t (baseEdge c i)) - M (g⁻¹ • x • o (baseEdge c i)) =
          θ i * T i (g⁻¹ * x) + J i (g⁻¹ * x) := by
        rw [← mul_smul, ← mul_smul, ← het, ← heo, ← edge_mk_eq_smul_base]; exact hL μ _
      have eJ : J i (g⁻¹ * x) = Ψ (x⁻¹ * g) (t (baseEdge c i)) - Ψ (x⁻¹ * g) (o (baseEdge c i)) := by
        show Ψ (g⁻¹ * x)⁻¹ _ - Ψ (g⁻¹ * x)⁻¹ _ = _
        rw [mul_inv_rev, inv_inv]
      have eJ' : J i x = Ψ x⁻¹ (t (baseEdge c i)) - Ψ x⁻¹ (o (baseEdge c i)) := rfl
      rw [edge_mk_eq_smul_base c i x, het, heo, crossed_smul Ψ hΨ g x, crossed_smul Ψ hΨ g x]
      linear_combination h1 - h2 + h3 + eJ - eJ') (by rw [hA]; show ψ g v0 - Ψ g v0 - (M v0 - M (g⁻¹ • v0)) - (ψ g v0 - Ψ g v0 - (M v0 - M (g⁻¹ • v0))) = 0; ring)
    intro v
    have := hz v
    rw [hA] at this
    linear_combination this
  refine ⟨κ, ?_, fun x y => ?_⟩
  · show IsLocallyConstant fun g => ψ g v0 - Ψ g v0 - (M v0 - M (g⁻¹ • v0))
    have hψ0 : ∀ g, ψ g v0 = 0 := fun g => psi_v0 L v0 _ g
    simp only [hψ0]
    exact ((IsLocallyConstant.const _).sub (hΨlc v0)).sub ((IsLocallyConstant.const _).sub
      (M.isLocallyConstant.comp_continuous (continuous_inv.smul continuous_const)))
  · rw [b_change v0 ψ Ψ M κ key, b_crossed v0 Ψ hΨ, zero_add]
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
