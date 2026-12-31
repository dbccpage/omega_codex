import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part13

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.IR AbsoluteGrothendieck.MarkedGraphOfGroups Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped MvPowerSeries.WithPiTopology

section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h : ℕ} {χ : O →* SurfacePowerSeriesRing p h} {ev : SurfacePowerSeriesRing p h →+* ℂ_[p]} (cev : Continuous ev)
include cev

theorem eval_comp_mem_cocycles₃ {c : O → SurfacePowerSeriesRing p h} (hc : c ∈ ContinuousTwistedCocycles χ) : ev ∘ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) :=
  mem_Zc_iff_continuous_cocycle.2 ⟨cev.comp (mem_Zc_iff_continuous_cocycle.1 hc).1, fun a b => by simp [(mem_Zc_iff_continuous_cocycle.1 hc).2]⟩

theorem eval_comp_mem_boundingCocycles {𝓑 : Set (Subgroup Q)} {c : O → SurfacePowerSeriesRing p h} (hc : c ∈ MemberwiseBoundingCocycles χ 𝓑) : ev ∘ c ∈ MemberwiseBoundingCocycles (ev.toMonoidHom.comp χ) 𝓑 :=
  ⟨eval_comp_mem_cocycles₃ cev hc.1, fun A hA y z hy hz => by
    have := congrArg ev (hc.2 A hA y z hy hz)
    simpa using this⟩

theorem k2_key {𝓑 𝓑' : Set (Subgroup Q)} {ρ : Module.End ℂ_[p] (IR.TwistedFirstCohomology (ev.toMonoidHom.comp χ))}
    (hρ : ∀ c : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), (c.1 ∈ MemberwiseBoundingCocycles (ev.toMonoidHom.comp χ) 𝓑 → ρ (Submodule.Quotient.mk c) = 0) ∧ (c.1 ∈ MemberwiseBoundingCocycles (ev.toMonoidHom.comp χ) 𝓑' → ρ (Submodule.Quotient.mk c) = Submodule.Quotient.mk c))
    {k : O → O} {A : Module.End ℂ_[p] (IR.TwistedFirstCohomology (ev.toMonoidHom.comp χ))} (hA : IsActionOnCohomology (ev.toMonoidHom.comp χ) k A) (cm : Commute ρ A) {w : O → SurfacePowerSeriesRing p h} (hw : w ∈ MemberwiseBoundingCocycles χ 𝓑) {d : SurfacePowerSeriesRing p h} {a1 a2 : O → SurfacePowerSeriesRing p h}
    (h1 : a1 ∈ MemberwiseBoundingCocycles χ 𝓑) (h2 : a2 ∈ MemberwiseBoundingCocycles χ 𝓑') (e : d • (w ∘ k) = a1 + a2) {B : Subgroup Q} (hB : B ∈ 𝓑) {y z : O} (hy : y.1 ∈ B) (hz : z.1 ∈ B) :
    ev d * ev ((w ∘ k) y * (χ z - 1) - (w ∘ k) z * (χ y - 1)) = 0 := by
  obtain ⟨W', eW', aW'⟩ := hA ⟨ev ∘ w, (eval_comp_mem_boundingCocycles cev hw).1⟩
  have r0 : ρ (Submodule.Quotient.mk W') = 0 := by
    rw [← aW', ← Module.End.mul_apply, cm.eq, Module.End.mul_apply, (hρ _).1 (eval_comp_mem_boundingCocycles cev hw), map_zero]
  have ee : ∀ y, ev d * ev (w (k y)) = ev (a1 y) + ev (a2 y) := fun y => by
    have := congrArg ev (congrFun e y)
    simpa using this
  have eq : ev d • W' = (⟨ev ∘ a1, (eval_comp_mem_boundingCocycles cev h1).1⟩ + ⟨ev ∘ a2, (eval_comp_mem_boundingCocycles cev h2).1⟩ : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)) := Subtype.ext (funext fun y => by
    show ev d * W'.1 y = ev (a1 y) + ev (a2 y)
    rw [eW']
    exact ee y)
  have t0 := congrArg (fun v => ρ (Submodule.Quotient.mk v)) eq
  simp only [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_add, map_smul, map_add, r0, smul_zero, (hρ ⟨ev ∘ a1, (eval_comp_mem_boundingCocycles cev h1).1⟩).1 (eval_comp_mem_boundingCocycles cev h1), (hρ ⟨ev ∘ a2, (eval_comp_mem_boundingCocycles cev h2).1⟩).2 (eval_comp_mem_boundingCocycles cev h2), zero_add] at t0
  have m2 := (Submodule.Quotient.mk_eq_zero _).1 t0.symm
  have m3 : ev ∘ a2 ∈ TwistedCoboundaries (ev.toMonoidHom.comp χ) := m2
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 m3
  have E : ∀ y, ev (a2 y) = t * (ev (χ y) - 1) := fun y => (congrFun ht y).symm
  have E3 := congrArg ev (h1.2 B hB y z hy hz)
  simp only [map_sub, map_mul, map_one] at E3
  have E1 := ee y
  have E2 := ee z
  rw [E] at E1 E2
  simp only [map_sub, map_mul, map_one, Function.comp_apply]
  linear_combination (ev (χ z) - 1) * E1 - (ev (χ y) - 1) * E2 + E3
end

section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group E] [TopologicalSpace E] [Pf E] {α : E →* MulAut Q} {O : Subgroup Q} {o : IsOpen (O : Set Q)} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
  (p2 : p ≠ 2) (hQ : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q) (u : IsUniversalSurfaceCharacter x χ) {ev : SurfacePowerSeriesRing p h →+* ℂ_[p]} (cev : Continuous ev) (n1 : (ev.toMonoidHom.comp χ) ≠ 1) {d : SurfacePowerSeriesRing p h} (d0 : ev d ≠ 0)
  {𝓑 𝓑' : Set (Subgroup Q)} (mvd : ∀ c ∈ ContinuousTwistedCocycles χ, ∃ a ∈ MemberwiseBoundingCocycles χ 𝓑, d • c - a ∈ MemberwiseBoundingCocycles χ 𝓑') {π : Module.End ℂ_[p] (IR.TwistedFirstCohomology (ev.toMonoidHom.comp χ))}
  (hπ : ∀ c : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), (c.1 ∈ MemberwiseBoundingCocycles (ev.toMonoidHom.comp χ) 𝓑 → π (Submodule.Quotient.mk c) = 0) ∧ (c.1 ∈ MemberwiseBoundingCocycles (ev.toMonoidHom.comp χ) 𝓑' → π (Submodule.Quotient.mk c) = Submodule.Quotient.mk c))
include p2 hQ u cev n1 d0 mvd hπ

omit [Group E] [TopologicalSpace E] [Pf E] in
theorem k2_idem : IsIdempotentElem π := by
  have zeq := (VirtuallySolubleAction.cocycles_eq_g3Z_and_finrank p2 hQ u cev n1).1
  have gen : ∀ c0 ∈ ContinuousTwistedCocycles χ, ∀ m : ev ∘ c0 ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), π (π (Submodule.Quotient.mk ⟨ev ∘ c0, m⟩)) = π (Submodule.Quotient.mk ⟨ev ∘ c0, m⟩) := fun c0 h0 m => by
    obtain ⟨a, ha, ha'⟩ := mvd c0 h0
    have eq : ev d • (⟨ev ∘ c0, m⟩ : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)) = ⟨ev ∘ a, (eval_comp_mem_boundingCocycles cev ha).1⟩ + ⟨ev ∘ (d • c0 - a), (eval_comp_mem_boundingCocycles cev ha').1⟩ := Subtype.ext (funext fun y => by
      show ev d * ev (c0 y) = ev (a y) + ev (d * c0 y - a y)
      rw [map_sub, map_mul]
      ring)
    have q1 : ev d • π (Submodule.Quotient.mk ⟨ev ∘ c0, m⟩) = Submodule.Quotient.mk ⟨ev ∘ (d • c0 - a), (eval_comp_mem_boundingCocycles cev ha').1⟩ := by
      rw [← map_smul, ← Submodule.Quotient.mk_smul, eq, Submodule.Quotient.mk_add, map_add, (hπ ⟨ev ∘ a, (eval_comp_mem_boundingCocycles cev ha).1⟩).1 (eval_comp_mem_boundingCocycles cev ha),
        (hπ ⟨ev ∘ (d • c0 - a), (eval_comp_mem_boundingCocycles cev ha').1⟩).2 (eval_comp_mem_boundingCocycles cev ha'), zero_add]
    have q2 : ev d • π (π (Submodule.Quotient.mk ⟨ev ∘ c0, m⟩)) = Submodule.Quotient.mk ⟨ev ∘ (d • c0 - a), (eval_comp_mem_boundingCocycles cev ha').1⟩ := by
      rw [← map_smul, q1, (hπ ⟨ev ∘ (d • c0 - a), (eval_comp_mem_boundingCocycles cev ha').1⟩).2 (eval_comp_mem_boundingCocycles cev ha')]
    have q3 := congrArg ((ev d)⁻¹ • ·) (q2.trans q1.symm)
    simpa only [smul_smul, inv_mul_cancel₀ d0, one_smul] using q3
  have le : Submodule.span ℂ_[p] ((ev ∘ ·) '' (ContinuousTwistedCocycles χ : Set (O → SurfacePowerSeriesRing p h))) ≤
      (LinearMap.ker ((π * π - π) ∘ₗ Submodule.mkQ ((TwistedCoboundaries (ev.toMonoidHom.comp χ)).submoduleOf (ContinuousTwistedCocycles (ev.toMonoidHom.comp χ))))).map (ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)).subtype :=
    Submodule.span_le.2 (by
      rintro _ ⟨c0, h0, rfl⟩
      exact ⟨⟨ev ∘ c0, eval_comp_mem_cocycles₃ cev h0⟩, sub_eq_zero.2 (gen c0 h0 _), rfl⟩)
  refine LinearMap.ext fun v => ?_
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have hc : c.1 ∈ cocycleImageSpan ev χ := zeq ▸ c.2
  obtain ⟨c', hc', e⟩ := le hc
  obtain rfl : c' = c := Subtype.ext e
  exact sub_eq_zero.1 hc'

theorem k2_core (cα : Continuous fun z : E × Q => α z.1 z.2) (hψ : ∀ (s : k2N p α O o) y, (ev.toMonoidHom.comp χ) (inducedActionHom s y) = (ev.toMonoidHom.comp χ) y) {b : ℕ}
    (kb : ∀ (N W : Type) [Group N] [AddCommGroup W] [Module ℂ_[p] W] [FiniteDimensional ℂ_[p] W] (τ : N →* Module.End ℂ_[p] W) (U : Subgroup N) (C : Subalgebra ℂ_[p] (Module.End ℂ_[p] W)) s, ∀ π ∈ C,
      Module.finrank ℂ_[p] W ≤ 2 * h - 1 → U.index ≠ 0 → (∀ u c, (τ u).HasEigenvalue c → ‖c - 1‖ < 1) → (∀ f ∈ C, ∀ u, τ u * f * τ u⁻¹ ∈ C ∧ (u ∈ U → Commute f (τ u))) → IsIdempotentElem π → Commute π (τ s) →
      (∀ f ∈ C, Commute f (τ (s ^ b)) → Commute f π) → ∀ u, Commute π (τ (u ^ b)))
    (near : ∀ᶠ e in 𝓝 1, SurfaceElementCondition α π e) (s0 : k2N p α O o) (c0 : SurfaceElementCondition α π s0.1) (mx : ∀ f, (∀ᶠ e in 𝓝 1, SurfaceElementCondition α f e) → SurfaceElementCondition α f (s0.1 ^ b) → Commute f π) (s : k2N p α O o) :
    Commute π (k2T cα hψ (s ^ b)) := by
  have fr := (VirtuallySolubleAction.cocycles_eq_g3Z_and_finrank p2 hQ u cev n1).2
  have h2 := u.2.1.1
  have : FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)) := Module.finite_of_finrank_pos (by omega)
  obtain ⟨U, hU, cU⟩ := exists_finiteIndex_commute_commutantNearOne cα hψ
  exact kb _ _ (k2T cα hψ) U (commutantNearOne α _) s0 π near ((Submodule.finrank_quotient_le _).trans fr.le) hU (fun v c hc => k2_e2 p2 hQ u cev v⁻¹ (inducedEndInv_compatible cα hψ v) hc)
    (fun f hf v => ⟨cohomologyOperator_conj_mem_commutantNearOne cα hψ hf v, cU f hf v⟩) (k2_idem p2 hQ u cev n1 d0 mvd hπ) ((k2_cm cα hψ s0).1 c0)
    (fun f hf c => mx f hf ((k2_cm cα hψ (s0 ^ b)).2 c)) s
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
