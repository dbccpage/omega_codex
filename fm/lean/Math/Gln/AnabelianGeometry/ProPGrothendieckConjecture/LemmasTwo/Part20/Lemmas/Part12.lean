import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part11

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.IR AbsoluteGrothendieck.MarkedGraphOfGroups Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped MvPowerSeries.WithPiTopology

theorem k2_on {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ψ : V →* R} (k : V →* V) (ck : Continuous k)
    (e : ∀ y, ψ (k y) = ψ y) : ∃ A, IsActionOnCohomology ψ k A := by
  have m : ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ k ∈ ContinuousTwistedCocycles ψ := fun c hc => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 hc).1.comp ck, fun a b => by simp [(mem_Zc_iff_continuous_cocycle.1 hc).2, e]⟩
  let T : ContinuousTwistedCocycles ψ →ₗ[R] ContinuousTwistedCocycles ψ := { toFun := fun c => ⟨c.1 ∘ k, m _ c.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hB : (TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ) ≤ ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ)).comap T := fun c hc => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (show c.1 ∈ TwistedCoboundaries ψ from hc)
    show c.1 ∘ k ∈ TwistedCoboundaries ψ
    refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
    rw [← ha]
    funext y
    simp [e]
  exact ⟨Submodule.mapQ _ _ T hB, fun c => ⟨T c, rfl, Submodule.mapQ_apply _ _ _ _⟩⟩

section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}
theorem k2_nil {ev : SurfacePowerSeriesRing p h →+* ℂ_[p]} (c : Continuous ev) {β : SurfacePowerSeriesRing p h} (b : MvPowerSeries.constantCoeff β = 0) : ‖ev β‖ < 1 := by
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  have t := (c.tendsto 0).comp (MvPowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero b)
  simpa [Function.comp_def, map_pow] using t

open Classical in
theorem k2_cc {a : Fin h ⊕ Fin h → SurfacePowerSeriesRing p h} {i} (e : ∑ j, a j * MvPowerSeries.X j = MvPowerSeries.X i) (j) :
    MvPowerSeries.constantCoeff (a j - if j = i then 1 else 0) = 0 := by
  have t := congrArg (MvPowerSeries.coeff (Finsupp.single j 1)) e
  have hX : ∀ j, (MvPowerSeries.X j : SurfacePowerSeriesRing p h) = MvPowerSeries.monomial (Finsupp.single j 1) 1 := fun _ => rfl
  rw [map_sum, MvPowerSeries.coeff_X, Finset.sum_eq_single j] at t
  · rw [hX j, MvPowerSeries.coeff_mul_monomial, if_pos le_rfl, tsub_self, mul_one, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at t
    rw [map_sub, t]
    by_cases q : j = i
    · simp [q]
    · have : Finsupp.single j 1 ≠ (Finsupp.single i 1 : Fin h ⊕ Fin h →₀ ℕ) := fun z => q (Finsupp.single_left_injective one_ne_zero z)
      simp [q, this]
  · intro b _ bj
    rw [hX b, MvPowerSeries.coeff_mul_monomial, if_neg]
    rw [Finsupp.single_le_iff, Finsupp.single_apply, if_neg (Ne.symm bj)]
    simp
  · simp
end

section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group E] {α : E →* MulAut Q} {O : Subgroup Q} {o : IsOpen (O : Set Q)} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
  (p2 : p ≠ 2) (hQ : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q) (u : IsUniversalSurfaceCharacter x χ) {ev : SurfacePowerSeriesRing p h →+* ℂ_[p]} (cev : Continuous ev)
include p2 hQ u cev

open Classical in
theorem k2_e1 (s : k2N p α O o) {w : O → ℂ_[p]} (hw : w ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)) (w0 : w ≠ 0) {c : ℂ_[p]} (e : w ∘ inducedActionHom s = c • w) : ‖c - 1‖ < 1 := by
  choose a ha hs using fun i => VirtuallySolubleAction.exists_foxVector p2 hQ u (inducedActionHom s (x i))
  have hs' : ∀ i, ∑ j, a i j * MvPowerSeries.X j = MvPowerSeries.X i := fun i => by rw [hs, universal_character_inducedActionHom p2 hQ u, u.2.2.2 i, add_sub_cancel_left]
  have key : ∀ i, (c - 1) * w (x i) = ∑ j, ev (a i j - if j = i then 1 else 0) * w (x j) := fun i => by
    have t := ha i ℂ_[p] ev cev w hw
    have t' : w (inducedActionHom s (x i)) = c * w (x i) := congrFun e (x i)
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, apply_ite ev, map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← t, t']
  have : Nonempty (Fin h ⊕ Fin h) := ⟨Sum.inl ⟨0, lt_of_lt_of_le two_pos u.2.1.1⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖w (x i)‖) Finset.univ_nonempty
  have M0 : 0 < ‖w (x i)‖ := by
    by_contra q
    refine w0 (funext fun y => ?_)
    obtain ⟨b, f, -⟩ := VirtuallySolubleAction.exists_foxVector p2 hQ u y
    rw [f ℂ_[p] ev cev w hw]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ‖w (x j)‖ ≤ 0 := (hi j (Finset.mem_univ _)).trans (not_lt.1 q)
    rw [norm_le_zero_iff.1 this, mul_zero]
  obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le Finset.univ fun j => ev (a i j - if j = i then 1 else 0) * w (x j)
  rw [← key, norm_mul, norm_mul] at hj
  exact lt_of_le_of_lt (le_of_mul_le_mul_right (hj.trans (mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (norm_nonneg _))) M0) (k2_nil cev (k2_cc (hs' i) j))

theorem k2_e2 (s : k2N p α O o) {A : Module.End ℂ_[p] (IR.TwistedFirstCohomology (ev.toMonoidHom.comp χ))} (hA : IsActionOnCohomology (ev.toMonoidHom.comp χ) (inducedActionHom s) A) {c : ℂ_[p]} (hc : A.HasEigenvalue c) : ‖c - 1‖ < 1 := by
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have av := hv.apply_eq_smul
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨w', e', a'⟩ := hA w
  rw [a', ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at av
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (show (w' - c • w).1 ∈ TwistedCoboundaries (ev.toMonoidHom.comp χ) from av)
  by_contra q
  have c1 : c - 1 ≠ 0 := fun z => q (by rw [z]; simp)
  have cψ : Continuous (ev.toMonoidHom.comp χ) := cev.comp u.2.2.1
  refine q (k2_e1 p2 hQ u cev s (w := w.1 + (t / (c - 1)) • fun y => (ev.toMonoidHom.comp χ) y - 1) (add_mem w.2 (Submodule.smul_mem _ _ (character_sub_one_mem_Zc cψ))) (fun z => ?_) (funext fun y => ?_))
  · refine hv.2 ((Submodule.Quotient.mk_eq_zero _).2 (show w.1 ∈ TwistedCoboundaries (ev.toMonoidHom.comp χ) from Submodule.mem_span_singleton.2 ⟨-(t / (c - 1)), ?_⟩))
    rw [neg_smul]
    exact (eq_neg_of_add_eq_zero_left z).symm
  · have t1 : t * ((ev.toMonoidHom.comp χ) y - 1) = w.1 (inducedActionHom s y) - c * w.1 y := by
      have e2 : (w' - c • w).1 y = w.1 (inducedActionHom s y) - c * w.1 y := by
        show w'.1 y - c * w.1 y = _
        rw [e']
        rfl
      exact (congrFun ht y).trans e2
    have t2 : (ev.toMonoidHom.comp χ) (inducedActionHom s y) = (ev.toMonoidHom.comp χ) y := congrArg ev (universal_character_inducedActionHom p2 hQ u s y)
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [t2, eq_add_of_sub_eq' t1.symm]
    field_simp
    ring
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
