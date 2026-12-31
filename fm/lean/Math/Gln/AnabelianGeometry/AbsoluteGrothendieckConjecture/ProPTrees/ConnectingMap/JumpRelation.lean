import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.NormalisedLifts

namespace AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {R : Type} [CommRing R]
  {k : ℕ} (c : Fin k → F) {V : Type} [TopologicalSpace V] [MulAction F V] [ContinuousSMul F V]
  (o t : procyclicCosetSpace c → V)

theorem edgeGenerator_mem_cyc (i : Fin k) : c i ∈ Cyc (c i) :=
  (Subgroup.le_topologicalClosure _) (Subgroup.mem_zpowers (c i))

theorem smul_terminal_eq_of_mem_cyc (het : ∀ (g : F) e, t (g • e) = g • t e) (i : Fin k) (z : F) (hz : z ∈ Cyc (c i)) :
    z • t (baseEdge c i) = t (baseEdge c i) := by rw [← het, smul_baseEdge_of_mem_cyc c i z hz]

theorem jump_cyc (het : ∀ (g : F) e, t (g • e) = g • t e) (heo : ∀ (g : F) e, o (g • e) = g • o e)
    (T χ : Fin k → F → R) (hT : ∀ i x, ∀ y ∈ Cyc (c i), T i (x * y) = T i x + χ i y)
    (hTl : ∀ i, IsLocallyConstant (T i)) (hχ : ∀ i, χ i (c i) = 1)
    {NR : ℕ} (r : Fin NR → V) (ωs : Fin k × Bool → Fin NR) (xs : Fin k × Bool → F)
    (hxs : ∀ f, xs f • r (ωs f) = baseEdgeEndpoint c o t f) (h : Fin NR → F → R)
    (hh1 : ∀ ω, IsLocallyConstant (fun x : stabilizer F (r ω) => h ω x))
    (hh2 : ∀ ω, ∀ x ∈ stabilizer F (r ω), ∀ y ∈ stabilizer F (r ω), h ω (x * y) = h ω x + h ω y)
    (i : Fin k) : ∀ z ∈ Cyc (c i),
      h (ωs (i, true)) ((xs (i, true))⁻¹ * z * xs (i, true)) -
        h (ωs (i, false)) ((xs (i, false))⁻¹ * z * xs (i, false)) =
      (h (ωs (i, true)) ((xs (i, true))⁻¹ * c i * xs (i, true)) -
        h (ωs (i, false)) ((xs (i, false))⁻¹ * c i * xs (i, false))) * χ i z := by
  have hst : ∀ (b : Bool) (z : F), z ∈ Cyc (c i) →
      (xs (i, b))⁻¹ * z * xs (i, b) ∈ stabilizer F (r (ωs (i, b))) := by
    intro b z hz
    rw [mem_stabilizer_iff, mul_smul, mul_smul, hxs]
    have hfix : z • baseEdgeEndpoint c o t (i, b) = baseEdgeEndpoint c o t (i, b) := by
      cases b
      · show z • o (baseEdge c i) = o (baseEdge c i)
        rw [← heo, smul_baseEdge_of_mem_cyc c i z hz]
      · exact smul_terminal_eq_of_mem_cyc c t het i z hz
    rw [hfix, ← hxs, inv_smul_smul]
  have hlc : ∀ b : Bool, IsLocallyConstant fun z : Cyc (c i) =>
      h (ωs (i, b)) ((xs (i, b))⁻¹ * z * xs (i, b)) := by
    intro b
    let φ : Cyc (c i) → stabilizer F (r (ωs (i, b))) := fun z => ⟨_, hst b z z.2⟩
    have hφ : Continuous φ := Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
    exact (hh1 _).comp_continuous hφ
  have hadd : ∀ b : Bool, ∀ x ∈ Cyc (c i), ∀ y ∈ Cyc (c i),
      h (ωs (i, b)) ((xs (i, b))⁻¹ * (x * y) * xs (i, b)) =
        h (ωs (i, b)) ((xs (i, b))⁻¹ * x * xs (i, b)) + h (ωs (i, b)) ((xs (i, b))⁻¹ * y * xs (i, b)) := by
    intro b x hx y hy
    have e : (xs (i, b))⁻¹ * (x * y) * xs (i, b) =
        ((xs (i, b))⁻¹ * x * xs (i, b)) * ((xs (i, b))⁻¹ * y * xs (i, b)) := by group
    rw [e, hh2 _ _ (hst b x hx) _ (hst b y hy)]
  have hχ1 : ∀ z ∈ Cyc (c i), χ i z = T i z - T i 1 := by
    intro z hz; have := hT i 1 z hz; rw [one_mul] at this; rw [this]; ring
  have hχlc : IsLocallyConstant fun z : Cyc (c i) => χ i z := by
    have : (fun z : Cyc (c i) => χ i z) = fun z : Cyc (c i) => T i z - T i 1 := by
      funext z; exact hχ1 z z.2
    rw [this]
    exact ((hTl i).comp_continuous continuous_subtype_val).sub (IsLocallyConstant.const _)
  refine additive_eqOn_cyc_of_apply_eq (c i) _ _ ((hlc true).sub (hlc false))
    (IsLocallyConstant.mul (IsLocallyConstant.const _) hχlc) ?_ ?_ ?_
  · intro x hx y hy
    rw [hadd true x hx y hy, hadd false x hx y hy]; ring
  · intro x hx y hy
    have e : χ i (x * y) = χ i x + χ i y := by
      rw [hχ1 _ ((Cyc (c i)).mul_mem hx hy), hT i x y hy, hχ1 x hx]; ring
    rw [e]; ring
  · rw [hχ i, mul_one]
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
