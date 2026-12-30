import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.CentralCharacterTwist
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal Topology GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.Spectrum
open GeneralLinearForms.MultOne (gen IsInvariant generatedCuspForms CuspRep Agree IsEigenform)
open GeneralLinearForms.RankinSelbergDefinitions (IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow AdeleTopologyProperties)
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0 IsPositiveScalarInvariant cv)
open GeneralLinearForms.GodementJacquet (ct)
open GeneralLinearForms.ClassicalMaassForms (tw)
open GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {μ : Measure (G k n ⧸ RationalTimesCentre k n)} {η : (Ad k)ˣ →* ℂ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] {U : G k n →* H ≃ₗᵢ[ℂ] H} {J : (G k n → ℂ) →ₗ[ℂ] H}
namespace FormGeneratedSpace
omit [CompleteSpace H] [SecondCountableTopology H] [AdeleTopologyProperties k]
theorem gen_sub (hs : IsCuspidalSpace μ η U J) {φ : G k n → ℂ} (h : IsL2Cusp μ η φ) : ∀ w ∈ gen {φ}, IsL2Cusp μ η w := by
  obtain ⟨P, hP⟩ := hs.linear
  refine fun w m => (hP w).1 (Submodule.span_le.2 ?_ m)
  rintro _ ⟨_, rfl, y, rfl⟩
  exact (hP _).2 (hs.act _ y h).1
theorem dist_sq (hs : IsCuspidalSpace μ η U J) {w ψ : G k n → ℂ} (a : IsL2Cusp μ η w) (b : IsL2Cusp μ η ψ) :
    ∫ y, ‖w y.out⁻¹ - ψ y.out⁻¹‖ ^ 2 ∂μ = dist (J ψ) (J w) ^ 2 := by
  obtain ⟨P, hP⟩ := hs.linear
  have d := (hP _).1 (P.sub_mem ((hP _).2 a) ((hP _).2 b))
  have := hs.product _ _ d d
  simp only [inner_self_eq_norm_sq_to_K, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal, Pi.sub_apply] at this
  rw [dist_comm, dist_eq_norm, ← map_sub]
  exact Complex.ofReal_injective (this.symm.trans (by simp))
end FormGeneratedSpace

open FormGeneratedSpace in
theorem cusp_form_generated_space (hn : 0 < n) (hμ : IsInvariant μ) (hη : IsUnitary η) (h2 : QuotientProbabilityMeasure μ) (h3 : SquareIntegrableConstantTerms n η) (h4 : CuspSpaceDictionary μ η) (h9 : St_or n η) (hs : IsCuspidalSpace μ η U J) : St_vec η U J := by
  have L : ∀ {φ}, IsCuspForm φ → Central η φ → IsL2Cusp μ η φ := fun a b => ((h4.1.forms _).1 ⟨a, b⟩).1
  have le : ∀ {φ : G k n → ℂ} {W : Submodule ℂ H}, IsClosed (W : Set H) → (∀ y, J (fun g => φ (g * y)) ∈ W) → cyc J φ ≤ W := fun c m => by
    refine Submodule.topologicalClosure_minimal _ (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)) c
    rintro _ ⟨_, rfl, y, rfl⟩
    exact m y
  have mem : ∀ (φ : G k n → ℂ) y, J (fun g => φ (g * y)) ∈ cyc J φ := fun φ y =>
    Submodule.le_topologicalClosure _ ⟨_, Submodule.subset_span ⟨φ, rfl, y, rfl⟩, rfl⟩
  have V : ∀ φ, IsCuspForm φ → Central η φ → ∀ ψ, ψ ∈ generatedCuspForms φ ↔ IsCuspForm ψ ∧ Central η ψ ∧ J ψ ∈ cyc J φ := fun φ a b ψ => by
    refine ⟨fun ⟨c, d, e⟩ => ⟨c, fun z => d z _ (b z), Metric.mem_closure_iff.2 fun ε hε => ?_⟩, fun ⟨c, d, e⟩ => ⟨c, fun z t ht g => ?_, fun μ' hμ' ε hε => ?_⟩⟩
    · obtain ⟨w, m, l⟩ := e μ hμ (ε ^ 2) (by positivity)
      rw [dist_sq hs (gen_sub hs (L a b) w m) (L c fun z => d z _ (b z))] at l
      exact ⟨_, ⟨w, m, rfl⟩, lt_of_pow_lt_pow_left₀ 2 hε.le l⟩
    · obtain ⟨x, hx⟩ := Function.ne_iff.1 a.ne
      rw [d, mul_right_cancel₀ hx ((b z x).symm.trans (ht x))]
    · obtain rfl := (MultOne.multiplicityOne k n hn).1.unique hμ hμ'
      obtain ⟨_, ⟨w, m, rfl⟩, l⟩ := Metric.mem_closure_iff.1 e _ (Real.sqrt_pos.2 hε)
      refine ⟨w, m, ?_⟩
      rw [dist_sq hs (gen_sub hs (L a b) w m) (L c d)]
      exact (Real.lt_sqrt dist_nonneg).1 l
  refine ⟨fun φ a b => ⟨fun e => a.ne ?_, ⟨Submodule.isClosed_topologicalClosure _, fun x ξ m => ?_⟩, fun W hW => ⟨fun h => ?_, fun h => le hW.1 fun y => ?_⟩, V φ a b⟩, ?_⟩
  · have := (h4.2.2.1 _).1 ((hs.same φ 0 (L a b) (gen_sub hs (L a b) 0 (zero_mem _))).1 (e.trans (map_zero J).symm))
    exact (Continuous.ae_eq_iff_eq _ a.cont continuous_const).1 this
  · refine le (W := (cyc J φ).comap (U x).toLinearEquiv.toLinearMap) ((Submodule.isClosed_topologicalClosure _).preimage (U x).continuous) (fun y => ?_) m
    show U x _ ∈ cyc J φ
    rw [(hs.act _ x (hs.act _ y (L a b)).1).2]
    simpa only [mul_assoc] using mem φ (x * y)
  · simpa only [mul_one] using h (mem φ 1)
  · rw [← (hs.act _ y (L a b)).2]
    exact hW.2 y _ h
  rintro ⟨⟨_, ψ, i, rfl⟩, c⟩ φ m
  have e := (i.2 φ m).symm
  refine ⟨e, le_antisymm (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (Submodule.isClosed_topologicalClosure _))
    (le (Submodule.isClosed_topologicalClosure _) fun y => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, e.ge (h9 φ y m.1).1, rfl⟩))⟩
  rintro _ ⟨χ, t, rfl⟩
  exact ((V φ m.1 (c φ m) χ).1 (e.le t)).2.2
end GeneralLinearForms.Spectrum
