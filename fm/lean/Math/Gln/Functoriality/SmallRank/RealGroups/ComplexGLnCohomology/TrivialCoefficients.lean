import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.ArchimedeanComponent.WeightZero
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.TemperedCochainBound
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GeometricLemma
section
open NumberField Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ExteriorWeightCohomology
open UnitaryTraceComparison UnitaryTraceComparison.Arc SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL.Loc
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem kFiniteCoefficientSpan_eq (Y : URep (GL (Fin n) ℂ)) (u : Y.E) : kFiniteCoefficientSpan Y u = MatrixCoefficientModule Y u := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, funext fun g => by simp [cf, URep.co]⟩
  · rintro _ ⟨v, rfl⟩
    exact Submodule.subset_span ⟨v.1, v.2, funext fun g => by simp [cf, URep.co]⟩
theorem continuous_complexConjGL_fin : Continuous (Loc.cjG : GL (Fin n) ℂ → GL (Fin n) ℂ) :=
  Units.continuous_map (continuous_id.matrix_map Complex.continuous_conj)
def conjTwistRep (σ : URep (GL (Fin n) ℂ)) : URep (GL (Fin n) ℂ) :=
  { E := σ.E, ρ := σ.ρ.comp Loc.cjG, cont := fun x => (σ.cont x).comp continuous_complexConjGL_fin, nontriv := σ.nontriv,
    irr := fun W h1 h2 => σ.irr W h1 fun g x hx => by
      have := h2 (Loc.cjG g) x hx
      rwa [MonoidHom.comp_apply, Loc.conjGL_conjGL₃] at this }
theorem conjugateRep_apply (σ : URep (GL (Fin n) ℂ)) (g x) : (conjTwistRep σ).ρ g x = σ.ρ (Loc.cjG g) x := rfl
theorem ueq_of_homG_ne_bot {σ σ' : URep (GL (Fin n) ℂ)} (h : BoundedIntertwiners σ (ur σ') (MonoidHom.id _) ≠ ⊥) : UEq σ σ' := by
  have := σ.nontriv
  obtain ⟨a, ha⟩ := exists_ne (0 : σ.E)
  obtain ⟨x, hx⟩ := hom_co h a
  exact unitaryEquiv_of_coefficient_eq σ σ' ha hx
theorem maps_core (π : Cusp K (Fin n)) (w) {P M : Submodule ℂ (GL (Fin n) ℂ → ℂ)} (hP : ShintaniLocalBaseChange.Comp (jC w) π.1 P)
    (hM : ShintaniLocalBaseChange.Comp (jC w) π.1 M) : Maps (MonoidHom.id _) P M := by
  obtain ⟨M0, -, i, k⟩ := coreC π w
  exact maps_comp i ((k _ hP.1.1).1 hP.2) (BadulescuRenardClassification.maps_symm hM.1 i ((k _ hM.1.1).1 hM.2))
theorem unitaryEquiv_of_components {π π' : Cusp K (Fin n)} {w} {X X' : URep (GL (Fin n) ℂ)} (hS : ∃ M, ShintaniLocalBaseChange.Comp (jC w) π.1 M ∧ ShintaniLocalBaseChange.Comp (jC w) π'.1 M)
    (h : ∀ u₀ ≠ 0, ShintaniLocalBaseChange.Comp (jC w) π.1 (Submodule.span ℂ {f | ∃ u, X.IsKFiniteVector (UnitaryMaximalCompact ℂ (Fin n)) u ∧ f = X.co u u₀}))
    (h' : ∀ u₀ ≠ 0, ShintaniLocalBaseChange.Comp (jC w) π'.1 (Submodule.span ℂ {f | ∃ u, X'.IsKFiniteVector (UnitaryMaximalCompact ℂ (Fin n)) u ∧ f = X'.co u u₀})) : UEq X X' := by
  have := X.nontriv
  have := X'.nontriv
  obtain ⟨a, ha⟩ := exists_ne (0 : X.E)
  obtain ⟨a', ha'⟩ := exists_ne (0 : X'.E)
  obtain ⟨M, c, c'⟩ := hS
  have e := h a ha
  have e' := h' a' ha'
  have s := kFiniteCoefficientSpan_eq X a
  have s' := kFiniteCoefficientSpan_eq X' a'
  simp only [kFiniteCoefficientSpan] at s s'
  rw [s] at e
  rw [s'] at e'
  refine ueq_of_homG_ne_bot (hom_of_maps X X' G.ch1 ha ha' ?_)
  exact maps_comp c.1 (maps_core π w e c) (maps_core π' w c' e')
theorem w5 : Wt.W5 := fun hA hH K _ _ n c _ _ μ _ D hD hn hc hT X X' π π' w κ a t t' u u' hκ wa wa' o o' => by
  have hS := (hH K n π π' u u' fun τ => ((wa τ).2).trans ((wa' τ).2).symm).2 w
  rcases hκ with rfl | rfl
  · have e := fun (X : URep (GL (Fin n) ℂ)) π t o u₀ h0 => hA K n c μ D hD hn hc X π w _ t (.inl rfl) o u₀ h0
    simp only [MonoidHom.comp_id] at e
    exact unitaryEquiv_of_components hS (e X π t (by simpa using o)) (e X' π' t' (by simpa using o'))
  · have tw : ∀ (X : URep (GL (Fin n) ℂ)) (π : Cusp K (Fin n)), SimpleTraceFormula.Triv c π →
        (∃ T ∈ LocalHarmonicAnalysis.BoundedIntertwiners X (SimpleTraceFormula.LC (SimpleTraceFormula.AdelicUnipotentRadicals K n) hD) ((AutomorphicRepresentationsGL.jC w).comp (Matrix.GeneralLinearGroup.map (starRingEnd ℂ))),
          T ≠ 0 ∧ ∀ u, T u ∈ LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) π.1) → ∀ u₀ ≠ 0, ShintaniLocalBaseChange.Comp (jC w) π.1
          (Submodule.span ℂ {f | ∃ u, (conjTwistRep X).IsKFiniteVector (UnitaryMaximalCompact ℂ (Fin n)) u ∧ f = (conjTwistRep X).co u u₀}) := fun X π t ⟨T, hT, T0, hu⟩ u₀ h0 => by
      have := hA K n c μ D hD hn hc (conjTwistRep X) π w (MonoidHom.id _) t (.inl rfl)
        ⟨T, fun g u => ?_, T0, hu⟩ u₀ h0
      · simpa using this
      · have := hT (Loc.cjG g) u
        have e : Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Loc.cjG g) = g := Loc.conjGL_conjGL₃ g
        rw [MonoidHom.comp_apply, e] at this
        exact this
    obtain ⟨e, he⟩ := unitaryEquiv_of_components hS (tw X π t o) (tw X' π' t' o')
    refine ⟨e, fun g x => ?_⟩
    have h2 : e (X.ρ (Loc.cjG (Loc.cjG g)) x) = X'.ρ (Loc.cjG (Loc.cjG g)) (e x) := he (Loc.cjG g) x
    rwa [Loc.conjGL_conjGL₃] at h2
end UnitaryBaseChange.ExteriorWeightCohomology
end
end
section
open Matrix Complex Module
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ExteriorWeightCohomology
open SymplecticTransfer
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis UnitaryBaseChange.Sy UnitaryBaseChange.Wt UnitaryBaseChange.ExteriorMultiplicationMatrices
variable {n : ℕ}
theorem ex_perm {f g : Fin n → ℂ} (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ π : Equiv.Perm (Fin n), ∀ i, f i = g (π i) := by
  classical
  rw [Fin.univ_val_map, Fin.univ_val_map] at h
  exact LocalHarmonicAnalysis.GeometricLemma.ofFn_perm.1 (Multiset.coe_eq_coe.1 h)
theorem parameter_eq_twoRhoArrangement_of_weight_zero {b : Fin n → ℤ × ℂ} (hr : ∀ i, |(b i).2.re| < 1 / 2)
    (e1 : pz (Finset.univ.val.map b) = entryMultiset fun j => -((((0 : Fin n → ℤ) j : ℤ) : ℂ) + rhoB n j))
    (e2 : antiholomorphicExponents (Finset.univ.val.map b) = entryMultiset fun j => (((0 : Fin n → ℤ) j : ℤ) : ℂ) + rhoB n j) :
    (∀ i, (b i).2 = 0) ∧ ∃ π : Equiv.Perm (Fin n), ∀ c, -(b c).1 = twoRhoArrangement π c := by
  have m1 : ∀ i, ∃ j : Fin n, (b i).2 + ((b i).1 : ℂ) / 2 = -rhoB n j := fun i => by
    have : (b i).2 + ((b i).1 : ℂ) / 2 ∈ pz (Finset.univ.val.map b) :=
      Multiset.mem_map.2 ⟨b i, Multiset.mem_map.2 ⟨i, by simp, rfl⟩, rfl⟩
    rw [e1] at this
    obtain ⟨j, -, e⟩ := Multiset.mem_map.1 this
    exact ⟨j, by simpa using e.symm⟩
  have m2 : ∀ i, ∃ j : Fin n, (b i).2 - ((b i).1 : ℂ) / 2 = rhoB n j := fun i => by
    have : (b i).2 - ((b i).1 : ℂ) / 2 ∈ antiholomorphicExponents (Finset.univ.val.map b) :=
      Multiset.mem_map.2 ⟨b i, Multiset.mem_map.2 ⟨i, by simp, rfl⟩, rfl⟩
    rw [e2] at this
    obtain ⟨j, -, e⟩ := Multiset.mem_map.1 this
    exact ⟨j, by simpa using e.symm⟩
  have z : ∀ i, (b i).2 = 0 := fun i => by
    obtain ⟨j, h1⟩ := m1 i
    obtain ⟨j', h2⟩ := m2 i
    have s : (b i).2 = (((j : ℤ) - (j' : ℤ) : ℤ) : ℂ) / 2 := by
      have := congrArg₂ (· + ·) h1 h2
      simp only [rhoB] at this
      push_cast
      linear_combination (1 / 2 : ℂ) * this
    have r := hr i
    rw [s] at r
    have r' : |(((j : ℤ) - (j' : ℤ) : ℤ) : ℝ)| < 1 := by
      have : ((((j : ℤ) - (j' : ℤ) : ℤ) : ℂ) / 2).re = (((j : ℤ) - (j' : ℤ) : ℤ) : ℝ) / 2 := by
        rw [show ((((j : ℤ) - (j' : ℤ) : ℤ) : ℂ) / 2) = (((((j : ℤ) - (j' : ℤ) : ℤ) : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
      rw [this, abs_div] at r
      norm_num at r
      norm_num
      linarith
    have q : (j : ℤ) - (j' : ℤ) = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast r')
    rw [s, q]; simp
  refine ⟨z, ?_⟩
  have e3 : Finset.univ.val.map (fun i => ((b i).1 : ℂ) / 2) = Finset.univ.val.map fun j => -rhoB n j := by
    have := e1
    simp only [pz, entryMultiset, Multiset.map_map, Function.comp_def, z, zero_add] at this
    simpa using this
  obtain ⟨π, hπ⟩ := ex_perm e3
  refine ⟨π, fun c => ?_⟩
  have := hπ c
  simp only [rhoB] at this
  have q : (((b c).1 : ℤ) : ℂ) = ((-((n : ℤ) - 1 - 2 * ((π c : ℕ) : ℤ)) : ℤ) : ℂ) := by
    push_cast
    linear_combination 2 * this
  have q' := Int.cast_injective q
  simp only [twoRhoArrangement]
  omega
variable {d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ}
theorem coefficientSystem_trivial_of_weight_zero (hξ : DefiniteUnitaryGroup.IsHighestWeightRep (0 : Fin n → ℤ) ξ) : d = 1 ∧ ∀ x, (generalLinearCoefficientSystem hξ).W x = 1 := by
  obtain ⟨h1, h2⟩ := hw0 (isHW_xiU hξ) (xiU_unitary hξ)
  refine ⟨h1, fun x => ?_⟩
  rw [generalLinearCoefficientSystem_W, Wm_eq_kronecker, h2, h2]
  simp
theorem w4 (h3 : W3S) : W4S := fun W N d ξ hξ Y cl u₀ h0 φ hp hr => by
  by_cases z : ∃ x ∈ SmoothVectorEstimates.SmoothInvariantCochains (ur Y) (generalLinearCoefficientSystem hξ), x ≠ 0
  · obtain ⟨e1, e2⟩ := h3 W N d 0 ξ hξ Y z cl u₀ h0 φ hp
    obtain ⟨b, -, rfl, m⟩ := hp
    obtain ⟨hb, π, hk⟩ := parameter_eq_twoRhoArrangement_of_weight_zero (fun i => hr _ (Multiset.mem_map.2 ⟨i, by simp, rfl⟩)) e1 e2
    obtain ⟨d1, hW⟩ := coefficientSystem_trivial_of_weight_zero hξ
    rw [kFiniteCoefficientSpan_eq] at m
    simp only [hb] at m
    obtain ⟨fd, rk⟩ := co_bound (k := fun i => (b i).1) (w := generalLinearCoefficientSystem hξ) h0 π hk m fun x _ => hW x
    let L : SmoothVectorEstimates.SmoothInvariantCochains (ur Y) (generalLinearCoefficientSystem hξ) →ₗ[ℂ] (generalLinearCoefficientSystem hξ).RelativeLieCochains (ur Y) :=
      (SmoothVectorEstimates.val.domRestrict _).codRestrict _ fun x => x.2
    have inj : Function.Injective L := fun x y e =>
      Subtype.ext (SmoothVectorEstimates.val_inj (congrArg Subtype.val e))
    refine ⟨FiniteDimensional.of_injective L inj, (LinearMap.finrank_le_finrank_of_injective inj).trans ?_⟩
    simpa [d1] using rk
  · have : SmoothVectorEstimates.SmoothInvariantCochains (ur Y) (generalLinearCoefficientSystem hξ) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      by_contra q
      exact z ⟨x, hx, q⟩
    rw [this]
    exact ⟨inferInstance, by simp⟩
end UnitaryBaseChange.ExteriorWeightCohomology
end
end
