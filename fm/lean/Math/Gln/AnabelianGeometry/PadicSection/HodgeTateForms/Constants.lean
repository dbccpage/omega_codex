import Gln.AnabelianGeometry.PadicSection.Basic.Padic
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.PadicClosure

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {v : ValuationSubring X.Ω}

variable (X) in
theorem exists_closureEquiv : ∃ e : X.constants ≃+* PadicAlgCl p,
    ∀ a : ℚ_[p], e (algebraMap X.k _ (algebraMap ℚ_[p] X.k a)) = algebraMap ℚ_[p] _ a := by
  let := ((algebraMap X.k X.constants).comp (algebraMap ℚ_[p] X.k)).toAlgebra
  have : IsScalarTower ℚ_[p] X.k X.constants := .of_algebraMap_eq' rfl
  let e := IsAlgClosure.equivOfAlgebraic ℚ_[p] X.k X.constants (PadicAlgCl p)
  exact ⟨e, e.commutes⟩

variable (X) in
def closureEquiv : X.constants ≃+* PadicAlgCl p := (exists_closureEquiv X).choose

theorem closureEquiv_algebraMap (a : ℚ_[p]) :
    closureEquiv X (algebraMap X.k _ (algebraMap ℚ_[p] X.k a)) = algebraMap ℚ_[p] _ a :=
  (exists_closureEquiv X).choose_spec a

theorem closureEquiv_symm_algebraMap (a : ℚ_[p]) :
    (closureEquiv X).symm (algebraMap ℚ_[p] _ a) = algebraMap X.k _ (algebraMap ℚ_[p] X.k a) :=
  (closureEquiv X).symm_apply_eq.2 (closureEquiv_algebraMap a).symm

theorem exists_closureEquiv_image (K : IntermediateField X.k X.constants) [FiniteDimensional X.k K] :
    ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L ∧
      Module.finrank ℚ_[p] L = Module.finrank ℚ_[p] X.k * Module.finrank X.k K ∧
      ∀ a ∈ K, closureEquiv X a ∈ L := by
  let := ((algebraMap X.k K).comp (algebraMap ℚ_[p] X.k)).toAlgebra
  have : IsScalarTower ℚ_[p] X.k K := .of_algebraMap_eq' rfl
  have : FiniteDimensional ℚ_[p] K := .trans ℚ_[p] X.k K
  let f : K →ₐ[ℚ_[p]] PadicAlgCl p :=
    ⟨(closureEquiv X).toRingHom.comp K.val.toRingHom, closureEquiv_algebraMap⟩
  let e : K ≃ₗ[ℚ_[p]] f.fieldRange := (AlgEquiv.ofInjectiveField f).toLinearEquiv
  exact ⟨f.fieldRange, e.finiteDimensional, by rw [Module.finrank_mul_finrank, e.finrank_eq],
    fun a ha => ⟨⟨a, ha⟩, rfl⟩⟩

variable (X) in
@[irreducible] def toComplex : X.constants →+* ℂ_[p] :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).comp (closureEquiv X).toRingHom

theorem toComplex_apply (a : X.constants) : toComplex X a = closureEquiv X a := by
  rw [toComplex]
  rfl

theorem norm_toComplex_eq (a : X.constants) : ‖toComplex X a‖ = ‖closureEquiv X a‖ := by
  rw [toComplex_apply, PadicComplex.norm_extends]

theorem toComplex_algebraMap (a : ℚ_[p]) :
    toComplex X (algebraMap X.k _ (algebraMap ℚ_[p] X.k a)) = algebraMap ℚ_[p] ℂ_[p] a := by
  rw [toComplex_apply, closureEquiv_algebraMap]
  rfl

theorem range_toComplex : Set.range (toComplex X) = Set.range (algebraMap (PadicAlgCl p) ℂ_[p]) := by
  rw [toComplex]
  exact (closureEquiv X).surjective.range_comp (algebraMap (PadicAlgCl p) ℂ_[p])

variable (X) in
theorem denseRange_toComplex : DenseRange (toComplex X) := by
  rw [DenseRange, range_toComplex]
  exact UniformSpace.Completion.denseRange_coe

theorem mem_iff_norm_le (hv : X.IsPadic v) (a : X.constants) : (a : X.Ω) ∈ v ↔ ‖toComplex X a‖ ≤ 1 := by
  have := mem_iff_spectralNorm_le (p := p)
    (v := v.comap ((algebraMap X.constants X.Ω).comp (closureEquiv X).symm.toRingHom))
    (fun c => by simpa [closureEquiv_symm_algebraMap] using hv c) (closureEquiv X a)
  simpa [norm_toComplex_eq] using this

theorem valuation_le_iff_norm_le (hv : X.IsPadic v) (a b : X.constants) :
    v.valuation a ≤ v.valuation b ↔ ‖toComplex X a‖ ≤ ‖toComplex X b‖ := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rw [← div_le_one₀ (v.valuation.pos_iff.2 (by simpa using hb)), ← map_div₀, v.valuation_le_one_iff,
    ← div_le_one₀ (by simpa using hb), ← norm_div, ← map_div₀]
  exact mem_iff_norm_le hv (a / b)

theorem mem_nonunits_iff_norm_lt (hv : X.IsPadic v) (a : X.constants) :
    (a : X.Ω) ∈ v.nonunits ↔ ‖toComplex X a‖ < 1 := by
  simpa [v.mem_nonunits_iff] using (valuation_le_iff_norm_le hv 1 a).not

theorem exists_norm_max (K : IntermediateField X.k X.constants) [FiniteDimensional X.k K] {ι : Type}
    [Nonempty ι] {a : ι → X.constants} (ha : ∀ i, a i ∈ K) {M : ℝ} (hM : ∀ i, ‖toComplex X (a i)‖ ≤ M) :
    ∃ i, ∀ j, ‖toComplex X (a j)‖ ≤ ‖toComplex X (a i)‖ := by
  obtain ⟨L, _, -, hL⟩ := exists_closureEquiv_image K
  simp only [norm_toComplex_eq] at hM ⊢
  exact exists_norm_max_of_isCompact (isCompact_closure_range L (fun i => hL _ (ha i)) hM)

theorem sub_mem_nonunits_of_fixes_rootsOfUnity (hv : X.IsPadic v) {σ : X.Galois}
    (hσ : ∀ (n : ℕ) (ζ : X.Ω), n ≠ 0 → ζ ^ n = 1 → σ ζ = ζ) {a : X.Ω} (h : a ∈ v)
    (ha : IsAlgebraic X.k a) : σ a - a ∈ v.nonunits := by
  lift a to X.constants using mem_algebraicClosure_iff.2 ha
  rw [mem_iff_norm_le hv, norm_toComplex_eq] at h
  obtain ⟨ζ, hnear, hζ⟩ := (closureEquiv X).surjective.exists.1 (exists_rootOfUnity_near h)
  rw [← map_sub, ← norm_toComplex_eq, ← mem_nonunits_iff_norm_lt hv] at hnear
  have hfix : σ ζ = ζ := by
    rcases hζ with hζ | ⟨n, hn, hζ⟩
    · simp [(closureEquiv X).map_eq_zero_iff.1 hζ]
    · rw [← map_pow, (closureEquiv X).map_eq_one_iff] at hζ
      exact hσ n ζ hn (congrArg Subtype.val hζ)
  rw [show σ a - a = σ (a - ζ : X.constants) - (a - ζ : X.constants) by simp [hfix]]
  refine sub_mem ?_ hnear
  rwa [v.mem_nonunits_iff, hv.valuation_apply σ (mem_algebraicClosure_iff.1 (a - ζ).2)]

variable (X) in
theorem exists_complexAction : ∃ α : X.Galois →* (ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p]), ∀ σ,
    (∀ a, α σ (toComplex X a) = toComplex X (X.restrictConstants σ a)) ∧ ∀ x, ‖α σ x‖ = ‖x‖ := by
  have (σ : X.constants ≃ₐ[X.k] X.constants) : ∃ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      ∀ a, τ (closureEquiv X a) = closureEquiv X (σ a) :=
    ⟨.ofRingEquiv (f := (closureEquiv X).symm.trans (σ.toRingEquiv.trans (closureEquiv X))) fun a => by
      simp [closureEquiv_symm_algebraMap, closureEquiv_algebraMap], fun a => by simp⟩
  choose β hβ using this
  obtain ⟨α, hα⟩ := exists_completionAction p
  refine ⟨α.comp (.mk' (fun σ => β (X.restrictConstants σ)) fun σ τ => AlgEquiv.ext ?_),
    fun σ => ⟨fun a => ?_, (hα _).2⟩⟩
  · exact (closureEquiv X).surjective.forall.2 fun a => by simp only [map_mul, AlgEquiv.mul_apply, hβ]
  · rw [toComplex_apply, toComplex_apply, ← hβ]
    exact (hα _).1 _

variable (X) in
def complexAction : X.Galois →* (ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p]) := (exists_complexAction X).choose

theorem complexAction_toComplex (σ : X.Galois) (a : X.constants) :
    complexAction X σ (toComplex X a) = toComplex X (X.restrictConstants σ a) :=
  ((exists_complexAction X).choose_spec σ).1 a

@[simp] theorem norm_complexAction (σ : X.Galois) (x : ℂ_[p]) : ‖complexAction X σ x‖ = ‖x‖ :=
  ((exists_complexAction X).choose_spec σ).2 x

end MainClauses.AnabelianReciprocity.PadicSection.Forms
