import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.DefectCoboundary

namespace AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {R : Type} [CommRing R]
  {k : ℕ} (c : Fin k → F) {V : Type} [TopologicalSpace V] [MulAction F V] [ContinuousSMul F V]
  (o t : procyclicCosetSpace c → V)

theorem exists_vertex_homs_jump_eq_of_defect_coboundary (heo : ∀ (g : F) e, o (g • e) = g • o e) (het : ∀ (g : F) e, t (g • e) = g • t e)
    (v0 : V) (ψ : F → LocallyConstant V R) (hc : DefectConstant₂ ψ) {U : Subgroup F} (hUo : IsOpen (U : Set F))
    (hψU : ∀ g, ∀ u ∈ U, ψ (g * u) = ψ g) (κ : F → R) (hκ : IsLocallyConstant κ)
    (hb : ∀ x y, cocycleDefect v0 ψ x y = κ x + κ y - κ (x * y))
    {NR : ℕ} (r : Fin NR → V) (ωs : Fin k × Bool → Fin NR) (xs : Fin k × Bool → F)
    (hxs : ∀ f, xs f • r (ωs f) = baseEdgeEndpoint c o t f) :
    ∃ h : Fin NR → F → R, (∀ ω, IsLocallyConstant (fun x : stabilizer F (r ω) => h ω x) ∧
      ∀ x ∈ stabilizer F (r ω), ∀ y ∈ stabilizer F (r ω), h ω (x * y) = h ω x + h ω y) ∧
      ∀ i, h (ωs (i, true)) ((xs (i, true))⁻¹ * c i * xs (i, true)) -
        h (ωs (i, false)) ((xs (i, false))⁻¹ * c i * xs (i, false)) =
        ψ (c i) (t (baseEdge c i)) - ψ (c i) (o (baseEdge c i)) := by
  let ψ₁ : F → LocallyConstant V R := fun g => ψ g - LocallyConstant.const V (κ g)
  have h₁ : ∀ g v, ψ₁ g v = ψ g v - κ g := fun _ _ => rfl
  have hc₁ : DefectConstant₂ ψ₁ := by
    intro g g' v w
    simp only [h₁]
    have := hc g g' v w
    linear_combination this
  have hb₁ : ∀ x y, cocycleDefect v0 ψ₁ x y = 0 := by
    intro x y
    have := b_change v0 ψ₁ ψ (fun _ => 0) (fun g => - κ g) (fun g v => by rw [h₁]; ring) x y
    rw [this, hb]; ring
  have hcr := crossed_of v0 ψ₁ hc₁ hb₁
  refine ⟨fun ω y => ψ₁ y (r ω), fun ω => ⟨?_, ?_⟩, fun i => ?_⟩
  · have hl : IsLocallyConstant fun g : F => ψ₁ g (r ω) := by
      have : (fun g : F => ψ₁ g (r ω)) = fun g => ψ g (r ω) - κ g := funext fun g => h₁ g _
      rw [this]
      exact (isLocallyConstant_of_mul_right_invariant hUo (fun x u hu => by rw [hψU x u hu])).sub hκ
    exact hl.comp_continuous continuous_subtype_val
  · intro x _ y hy
    show ψ₁ (x * y) (r ω) = ψ₁ x (r ω) + ψ₁ y (r ω)
    rw [hcr]
    have : x⁻¹ • r ω = r ω := by
      rw [inv_smul_eq_iff]; exact (mem_stabilizer_iff.mp ‹x ∈ stabilizer F (r ω)›).symm
    rw [this]
  · have hfix : ∀ b : Bool, c i • (xs (i, b) • r (ωs (i, b))) = xs (i, b) • r (ωs (i, b)) := by
      intro b
      rw [hxs]
      cases b
      · show c i • o (baseEdge c i) = o (baseEdge c i)
        rw [← heo, smul_baseEdge_of_mem_cyc c i _ (edgeGenerator_mem_cyc c i)]
      · exact smul_terminal_eq_of_mem_cyc c t het i _ (edgeGenerator_mem_cyc c i)
    show ψ₁ _ (r _) - ψ₁ _ (r _) = _
    rw [crossed_conj ψ₁ hcr _ _ _ (hfix true), crossed_conj ψ₁ hcr _ _ _ (hfix false), hxs, hxs,
      h₁, h₁]
    show ψ (c i) (t (baseEdge c i)) - κ (c i) - (ψ (c i) (o (baseEdge c i)) - κ (c i)) = _
    ring
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
