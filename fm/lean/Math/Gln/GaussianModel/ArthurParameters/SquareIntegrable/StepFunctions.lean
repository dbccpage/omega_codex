import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Defs
import Gln.GaussianModel.ArthurParameters.SquareIntegrable.PositiveMatrices

noncomputable section

namespace ArthurParameters

open RamanujanBound MeasureTheory UniformSpace

variable {Ω : Type} [MeasurableSpace Ω] (𝒞 : Colours Ω) (Γ : Type) [Group Γ] [MulAction Γ Ω]

def steps (E : Type) [AddCommGroup E] [Module ℂ E] : Submodule ℂ (Ω → E) where
  carrier := {f | 𝒞.IsStep f}
  zero_mem' := Colours.IsStep.const 0
  add_mem' a b := Colours.IsStep.comp₂ a b (· + ·)
  smul_mem' c _ a := Colours.IsStep.comp a (c • ·)

variable {𝒞} in
theorem Square.memLp_step {E : Type} [NormedAddCommGroup E] {f : Ω → E} (h : 𝒞.IsStep f) (p) : MemLp f p 𝒞.μ :=
  SimpleFunc.memLp_of_isFiniteMeasure ⟨f, fun _ => 𝒞.measurable _ (h.mem _), h.finite⟩ ..

variable {𝒞} in
theorem Square.integrable_step {E : Type} [NormedAddCommGroup E] {f : Ω → E} (h : 𝒞.IsStep f) : Integrable f 𝒞.μ :=
  memLp_one_iff_integrable.1 (memLp_step h 1)

variable {𝒞} in
theorem Square.step_comap {α : Type} {f : Ω → α} (h : 𝒞.IsStep f) {u : Ω → Ω} (hu : ∀ B ∈ 𝒞.sets, u ⁻¹' B ∈ 𝒞.sets) : 𝒞.IsStep fun ω => f (u ω) :=
  ⟨h.finite.subset (Set.range_comp_subset_range u f), fun t => hu _ (h.mem t)⟩

def Step : Type := steps 𝒞 ℂ

namespace Step

instance instAddCommGroup : AddCommGroup (Step 𝒞) := inferInstanceAs (AddCommGroup (steps 𝒞 ℂ))
instance : Module ℂ (Step 𝒞) := inferInstanceAs (Module ℂ (steps 𝒞 ℂ))

variable {𝒞}

def fn : Step 𝒞 →ₗ[ℂ] Ω → ℂ := (steps 𝒞 ℂ).subtype
def mk {f : Ω → ℂ} (h : 𝒞.IsStep f) : Step 𝒞 := ⟨f, h⟩
theorem isStep (f : Step 𝒞) : 𝒞.IsStep f.fn := f.2
@[simp] theorem fn_mk {f : Ω → ℂ} (h : 𝒞.IsStep f) : (mk h).fn = f := rfl
@[ext] theorem ext {f g : Step 𝒞} (h : ∀ ω, f.fn ω = g.fn ω) : f = g := Subtype.ext (funext h)

def toLp : Step 𝒞 →ₗ[ℂ] Lp ℂ 2 𝒞.μ := ⟨⟨fun f => (Square.memLp_step f.isStep 2).toLp, fun _ _ => rfl⟩, fun _ _ => rfl⟩

instance : SeminormedAddCommGroup (Step 𝒞) := .induced _ _ toLp
instance : InnerProductSpace ℂ (Step 𝒞) := .induced toLp

theorem coe_toLp (f : Step 𝒞) : f.toLp =ᵐ[𝒞.μ] f.fn := (Square.memLp_step f.isStep 2).coeFn_toLp
theorem norm_toLp (f : Step 𝒞) : ‖f.toLp‖ = ‖f‖ := rfl
theorem eLpNorm_fn (f : Step 𝒞) : eLpNorm f.fn 2 𝒞.μ = ‖f‖₊ := (Lp.enorm_toLp (Square.memLp_step f.isStep 2)).symm

theorem norm_sq (f : Step 𝒞) : ‖f‖ ^ 2 = ∫ ω, ‖f.fn ω‖ ^ 2 ∂𝒞.μ := by
  rw [← norm_toLp, ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (f.coe_toLp.mono fun _ e => by simp only [e, real_inner_self_eq_norm_sq])

variable (𝒞) [𝒞.Invariant Γ]

def rep : Representation ℂ Γ (Step 𝒞) where
  toFun γ := ⟨⟨fun f => mk (Square.step_comap f.isStep (Colours.preimage_smul_mem γ⁻¹)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_smul]; rfl

variable {𝒞 Γ}

@[simp] theorem fn_rep (γ : Γ) (f ω) : (rep 𝒞 Γ γ f).fn ω = f.fn (γ⁻¹ • ω) := rfl

theorem norm_rep (γ : Γ) (f) : ‖rep 𝒞 Γ γ f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq, norm_sq, ← Complex.ofReal_inj, ← integral_complex_ofReal, ← integral_complex_ofReal]
  exact (f.isStep.comp fun z => ((‖z‖ ^ 2 : ℝ) : ℂ)).regulated.integral_comap (Colours.preimage_smul_mem γ⁻¹)
    fun B h => Set.preimage_smul γ⁻¹ B ▸ Colours.Invariant.measure_smul _ _ h

end Step

abbrev L2 : Type := Completion (Step 𝒞)

variable [𝒞.Invariant Γ]

def L2.rep : Representation ℂ Γ (L2 𝒞) where
  toFun γ := (LinearIsometry.toContinuousLinearMap ⟨Step.rep 𝒞 Γ γ, Step.norm_rep γ⟩).completion
  map_one' := LinearMap.ext (Completion.ext' (ContinuousLinearMap.continuous _) continuous_id (by simp))
  map_mul' _ _ := congrArg ContinuousLinearMap.toLinearMap (a₂ := .comp _ _) <|
    ContinuousLinearMap.ext (Completion.ext' (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (by simp))

variable {𝒞 Γ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ρ : Representation ℂ Γ H}

@[simp] theorem L2.rep_coe (γ : Γ) (f : Step 𝒞) : L2.rep 𝒞 Γ γ f = Step.rep 𝒞 Γ γ f := ContinuousLinearMap.completion_apply_coe ..

theorem weaklyContained_iff : WeaklyContained 𝒞 ρ ↔ Square.Dominates (Step.rep 𝒞 Γ) ρ := by
  have e {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ Γ M) (a : Γ →₀ ℂ) (v) :
      ρ.asAlgebraHom (.ofCoeff a) v = a.sum fun γ z => z • ρ γ v := by simp [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply]
  have e' (a : Γ →₀ ℂ) (f : Step 𝒞) : (fun ω => a.sum fun γ z => z * f.fn (γ⁻¹ • ω)) = ((Step.rep 𝒞 Γ).asAlgebraHom (.ofCoeff a) f).fn := by
    ext; simp [e, Finsupp.sum]
  have k (f g : Step 𝒞) (c : NNReal) : eLpNorm g.fn 2 𝒞.μ ≤ c * eLpNorm f.fn 2 𝒞.μ ↔ ‖g‖ ≤ c * ‖f‖ := by
    rw [Step.eLpNorm_fn, Step.eLpNorm_fn]; exact ENNReal.coe_le_coe
  refine ⟨fun h ⟨a⟩ c b v => e ρ a v ▸ h a c (fun f s => ?_) v, fun h a c b v => e ρ a v ▸ h _ c (fun f => ?_) v⟩
  · exact (e' a (.mk s) ▸ (k ..).2 (b (.mk s)) :)
  · rw [← k, ← e']; exact b _ f.isStep

theorem WeaklyContained.norm_eq (h : WeaklyContained 𝒞 ρ) (γ v) : ‖ρ γ v‖ = ‖v‖ := (weaklyContained_iff.1 h).norm_eq Step.norm_rep γ v

theorem WeaklyContained.of_dense (j : Step 𝒞 →ₗᵢ[ℂ] H) (d : DenseRange j) (c : ∀ γ, Continuous (ρ γ)) (e : ∀ γ f, ρ γ (j f) = j (Step.rep 𝒞 Γ γ f)) :
    WeaklyContained 𝒞 ρ := weaklyContained_iff.2 fun a b l v => by
  have : Continuous (ρ.asAlgebraHom a) ∧ ∀ f, ρ.asAlgebraHom a (j f) = j ((Step.rep 𝒞 Γ).asAlgebraHom a f) := by
    clear l
    induction a using MonoidAlgebra.induction_linear with
    | zero => simpa using! continuous_const (y := (0 : H))
    | add _ _ a b => simpa [a.2, b.2] using! a.1.add b.1
    | single γ a => simpa [e] using! (c γ).const_smul a
  exact d.induction_on v (isClosed_le this.1.norm (by fun_prop)) (by simpa [this.2] using l)

theorem L2.weaklyContained : WeaklyContained 𝒞 (L2.rep 𝒞 Γ) :=
  .of_dense Completion.toComplₗᵢ Completion.denseRange_coe (fun _ => Completion.continuous_map) L2.rep_coe

theorem WeaklyContained.of_Lp (all : ∀ B, MeasurableSet B → B ∈ 𝒞.sets) {ρ : Representation ℂ Γ (Lp ℂ 2 𝒞.μ)}
    (e : ∀ γ f, ρ γ f =ᵐ[𝒞.μ] fun ω => f (γ⁻¹ • ω)) : WeaklyContained 𝒞 ρ := by
  have m (γ : Γ) : Measurable (γ • · : Ω → Ω) := fun B h => 𝒞.measurable _ (Colours.preimage_smul_mem γ B (all B h))
  have p (γ : Γ) : MeasurePreserving (γ • ·) 𝒞.μ 𝒞.μ := ⟨m γ, Measure.ext fun B h => by
    rw [Measure.map_apply (m γ) h, Set.preimage_smul, Colours.Invariant.measure_smul _ _ (all B h)]⟩
  have k (γ) : ⇑(ρ γ) = Lp.compMeasurePreserving _ (p γ⁻¹) := funext fun f => Lp.ext ((e γ f).trans (Lp.coeFn_compMeasurePreserving ..).symm)
  refine .of_dense ⟨Step.toLp, Step.norm_toLp⟩ ((Lp.simpleFunc.denseRange (by simp)).mono (Set.range_subset_iff.2 fun f => ?_))
    (fun γ => k γ ▸ (Lp.isometry_compMeasurePreserving _).continuous) fun γ _ => congrFun (k γ) _
  let g := Lp.simpleFunc.toSimpleFunc f
  exact ⟨.mk ⟨g.finite_range, fun s => all _ (g.measurableSet_preimage s)⟩, Lp.ext ((Step.coe_toLp _).trans (Lp.simpleFunc.toSimpleFunc_eq_toFun f))⟩

end ArthurParameters
