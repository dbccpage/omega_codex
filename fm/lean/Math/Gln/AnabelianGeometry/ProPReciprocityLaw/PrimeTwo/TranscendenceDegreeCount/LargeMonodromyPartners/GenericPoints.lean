import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Periods
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Steps
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Embeddings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Partners
open Filter Topology Matrix ProP.Family ProP.Count ProP.Index
open MvPolynomial (aeval)

variable {g : ℕ} {I J J' : Type} {x y : J → ℂ}

def SpecialisesTo (x y : J → ℂ) : Prop :=
  ∀ P : MvPolynomial J (algebraicClosure ℚ ℂ), P.aeval x = 0 → P.aeval y = 0

variable (J) in
theorem countable_mvPolynomial [Countable J] : Countable (MvPolynomial J (algebraicClosure ℚ ℂ)) := by
  have : Countable (algebraicClosure ℚ ℂ) :=
    ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1).to_subtype
  exact Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans (by simp))

namespace SpecialisesTo
variable (h : SpecialisesTo x y)
include h

protected theorem comp (e : J' → J) : SpecialisesTo (fun j => x (e j)) fun j => y (e j) := fun P => by
  simpa only [MvPolynomial.aeval_rename, Function.comp_def] using h (P.rename e)

protected theorem ne_zero {j : J} (hj : y j ≠ 0) : x j ≠ 0 := fun e => hj (by simpa [e] using h (.X j))

protected theorem div (d : J → J) (hd : ∀ j, y (d j) ≠ 0) :
    SpecialisesTo (fun j => x j / x (d j)) fun j => y j / y (d j) := fun P hP => by
  obtain ⟨A, B, ne, e⟩ : ∃ A B : MvPolynomial J (algebraicClosure ℚ ℂ), aeval y B ≠ 0 ∧ ∀ z : J → ℂ,
      (∀ j, z (d j) ≠ 0) → aeval z A = aeval (fun j => z j / z (d j)) P * aeval z B := by
    clear hP
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨.C c, 1, by simp⟩
    | add P Q hP hQ =>
      obtain ⟨⟨A, B, ne, e⟩, A', B', ne', e'⟩ := And.intro hP hQ
      refine ⟨A * B' + A' * B, B * B', by simp [ne, ne'], fun z hz => ?_⟩
      simp only [map_add, map_mul, e z hz, e' z hz]
      ring
    | mul_X P j hP =>
      obtain ⟨A, B, ne, e⟩ := hP
      refine ⟨A * .X j, B * .X (d j), by simp [ne, hd], fun z hz => ?_⟩
      simp only [map_mul, MvPolynomial.aeval_X, e z hz]
      field_simp [hz j]
  simpa [e y hd, e x fun j => h.ne_zero (hd j), hP, ne] using h A

theorem exists_conj [Countable J] (h' : SpecialisesTo y x) :
    ∃ σ : ℂ ≃+* ℂ, FixesAlgebraic σ ∧ ∀ j, σ (x j) = y j := by
  let f (z : J → ℂ) : MvPolynomial J (algebraicClosure ℚ ℂ) →+* ℂ := (aeval z).toRingHom
  have := countable_mvPolynomial J
  have := (Ideal.Quotient.mk_surjective (I := RingHom.ker (f x))).countable
  obtain ⟨σ, e⟩ := Forms.Prym.Embeddings.exists_conj (f x).kerLift (Ideal.Quotient.lift _ (f y) h)
    (f x).kerLift_injective (RingHom.lift_injective_of_ker_le_ideal _ _ h')
  replace e (P : MvPolynomial J (algebraicClosure ℚ ℂ)) : σ (aeval x P) = aeval y P := e (Ideal.Quotient.mk _ P)
  exact ⟨σ, fun c hc => by simpa using e (.C ⟨c, mem_algebraicClosure_iff.2 hc⟩), fun j => by simpa using e (.X j)⟩

end SpecialisesTo

theorem exists_specialisesTo {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Countable J]
    {U : Set E} (hU : IsOpen U) (connected : IsConnected U) {f : E → J → ℂ}
    (hf : ∀ j, AnalyticOnNhd ℂ (f · j) U) : ∃ z ∈ U, ∀ w ∈ U, SpecialisesTo (f z) (f w) := by
  have := countable_mvPolynomial J
  have := hU.baireSpace
  have := connected.nonempty.to_subtype
  have key (P : MvPolynomial J (algebraicClosure ℚ ℂ)) :
      ∀ᶠ z : U in residual U, aeval (f z) P = 0 → ∀ w ∈ U, aeval (f w) P = 0 := by
    by_cases h : ∀ w ∈ U, aeval (f w) P = 0
    · exact .of_forall fun _ _ => h
    have analytic : AnalyticOnNhd ℂ (fun z => aeval (f z) P) U := .aeval_mvPolynomial hf P
    refine mem_of_superset (residual_of_dense_open (isOpen_ne_fun analytic.continuousOn.domRestrict
      (continuous_const (y := 0))) fun z => mem_closure_iff_frequently.2 fun k => ?_) fun _ ne e => (ne e).elim
    refine h (analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero connected.2 z.2 ?_)
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq]
    exact k.mono fun _ => not_not.1
  obtain ⟨z, hz⟩ := (dense_of_mem_residual (eventually_countable_forall.2 key)).nonempty
  exact ⟨z, z.2, fun w hw P hP => hz P hP w hw⟩

def symmetrise : Mat g ℂ →ₗ[ℂ] Mat g ℂ := (2 : ℂ)⁻¹ • (.id + (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap)

theorem symmetrise_apply (M : Mat g ℂ) : symmetrise M = (2 : ℂ)⁻¹ • (M + Mᵀ) := rfl

theorem symmetrise_eq_self {M : Mat g ℂ} (h : M.IsSymm) : symmetrise M = M := by
  rw [symmetrise_apply, h]
  module

def imaginaryValue (v : Fin g → ℝ) : Mat g ℂ →ₗ[ℝ] ℝ :=
  (LinearMap.applyₗ v ∘ₗ LinearMap.applyₗ v ∘ₗ toBilin'.toLinearMap) ∘ₗ Complex.imLm.mapMatrix ∘ₗ
    symmetrise.restrictScalars ℝ

theorem imaginaryValue_apply (v : Fin g → ℝ) (M : Mat g ℂ) :
    imaginaryValue v M = v ⬝ᵥ (symmetrise M).map Complex.im *ᵥ v := toBilin'_apply' ((symmetrise M).map Complex.im) v v

theorem isPeriodMatrix_symmetrise {M : Mat g ℂ} :
    IsPeriodMatrix (symmetrise M) ↔ ∀ v ∈ Metric.sphere 0 1, 0 < imaginaryValue v M := by
  have symm : (symmetrise M).IsSymm := (isSymm_add_transpose_self M).smul (2 : ℂ)⁻¹
  simp only [imaginaryValue_apply]
  refine ⟨fun h v hv => h.2.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere hv one_ne_zero),
    fun h => ⟨symm, .of_dotProduct_mulVec_pos (symm.map Complex.im) fun v hv => ?_⟩⟩
  simpa [mulVec_smul, hv] using h (‖v‖⁻¹ • v) (by simp [norm_smul, hv])

theorem isOpen_isPeriodMatrix : IsOpen {M : Mat g ℂ | IsPeriodMatrix (symmetrise M)} := by
  have : Continuous fun z : Mat g ℂ × (Fin g → ℝ) => imaginaryValue z.2 z.1 := by
    simp only [imaginaryValue_apply, symmetrise_apply]
    fun_prop
  simp only [isPeriodMatrix_symmetrise]
  exact isOpen_iff_mem_nhds.2 fun M h => (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    fun v hv => (this.tendsto (M, v)).eventually_const_lt (h v hv)

theorem convex_isPeriodMatrix : Convex ℝ {M : Mat g ℂ | IsPeriodMatrix (symmetrise M)} := by
  simp only [isPeriodMatrix_symmetrise, Set.ofPred_forall]
  exact convex_iInter₂ fun v _ => convex_halfSpace_gt (imaginaryValue v).isLinear 0

structure IsGenericSiegelTuple (N : ℕ) (Z : I → Mat g ℂ) : Prop where
  isPeriodMatrix : ∀ i, IsPeriodMatrix (Z i)
  specialisesTo : ∀ W : I → Mat g ℂ, (∀ i, IsPeriodMatrix (W i)) →
    SpecialisesTo (J := I × (Fin (g + g) → ℤ) × Quarter g) (fun j => torsionPoint (Z j.1) N j.2.1 j.2.2)
      fun j => torsionPoint (W j.1) N j.2.1 j.2.2

open scoped Matrix.Norms.Elementwise in
theorem exists_isGenericSiegelTuple [Finite I] (N : ℕ) {Ω : I → Mat g ℂ} (hΩ : ∀ i, IsPeriodMatrix (Ω i)) :
    ∃ Z : I → Mat g ℂ, IsGenericSiegelTuple N Z := by
  have := Fintype.ofFinite I
  choose F e analytic using Continuation.exists_analytic_coord (g := g)
  let U : Set (I → Mat g ℂ) := Set.univ.pi fun _ => {M | IsPeriodMatrix (symmetrise M)}
  have mem {W : I → Mat g ℂ} (h : ∀ i, IsPeriodMatrix (W i)) : W ∈ U := fun i _ => by
    simpa [symmetrise_eq_self (h i).1] using h i
  obtain ⟨Z, hZ, generic⟩ := exists_specialisesTo (J := I × (Fin (g + g) → ℤ) × Quarter g) (U := U)
    (f := fun Z j => F (fun a => 8 * j.2.1 a / N) j.2.2 (symmetrise (Z j.1)))
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_isPeriodMatrix)
    ((convex_pi fun _ _ => convex_isPeriodMatrix).isConnected ⟨Ω, mem hΩ⟩) fun j Z hZ =>
      (analytic _ _ _ (hZ j.1 trivial)).comp (f := fun Z : I → Mat g ℂ => symmetrise (Z j.1))
        ((symmetrise ∘ₗ LinearMap.proj j.1 : (I → Mat g ℂ) →ₗ[ℂ] _).toContinuousLinearMap.analyticAt Z)
  replace hZ (i) : IsPeriodMatrix (symmetrise (Z i)) := hZ i trivial
  refine ⟨_, hZ, fun W hW => ?_⟩
  simpa only [torsionPoint, e _ _ _ (hZ _), e _ _ _ (hW _), symmetrise_eq_self (hW _).1] using generic W (mem hW)

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Partners
