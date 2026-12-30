import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.Statements
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.MatrixLebesgueMeasure
open scoped NumberField Matrix Topology Classical ComplexConjugate
open NumberField MeasureTheory Matrix
open AutomorphicRepresentationsGL (GA Cusp coE CP)
open SimpleTraceFormula LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SmoothedCuspFormBound
open UnitaryBaseChange.MatrixLatticeDatum
theorem ext_zero {T X : Type} [TopologicalSpace T] [NormedAddCommGroup X] [NormedSpace ℝ X] [T2Space X] {e : T → X}
    (he : Topology.IsOpenEmbedding e) {a : T → ℂ} (hc : HasCompactSupport a)
    (h : ∀ x, ∃ G : X → ℂ, ContDiff ℝ (⊤ : ℕ∞) G ∧ ∀ᶠ y in 𝓝 x, a y = G (e y)) :
    ∃ Ψ : X → ℂ, ContDiff ℝ (⊤ : ℕ∞) Ψ ∧ ∀ y, a y = Ψ (e y) := by
  refine ⟨Function.extend e a 0, contDiff_iff_contDiffAt.2 fun m => ?_,
    fun y => (he.injective.extend_apply _ _ y).symm⟩
  by_cases hm : m ∈ e '' tsupport a
  · obtain ⟨x, -, rfl⟩ := hm
    obtain ⟨G, hG, ev⟩ := h x
    refine hG.contDiffAt.congr_of_eventuallyEq ?_
    rw [Filter.EventuallyEq, ← he.map_nhds_eq, Filter.eventually_map]
    exact ev.mono fun y hy => by rw [he.injective.extend_apply, hy]
  · have cl : IsClosed (e '' tsupport a) := (hc.isCompact.image he.continuous).isClosed
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [cl.isOpen_compl.mem_nhds hm] with m' hm'
    by_cases hr : ∃ y, e y = m'
    · obtain ⟨y, rfl⟩ := hr
      rw [he.injective.extend_apply]
      exact image_eq_zero_of_notMem_tsupport fun c => hm' ⟨y, c, rfl⟩
    · rw [Function.extend_apply' _ _ _ hr]; rfl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
theorem isOpenEmbedding_entries : Topology.IsOpenEmbedding (fun (x : A.ArchimedeanGLProduct) (i : A.I) (a b : Fin N) => (x i).val a b) :=
  Topology.IsOpenEmbedding.piMap fun _ => RankinSelbergTheory.GodementJacquetTestFunction₂.isOpenEmbedding_vL (𝕜 := ℂ) (n := N)
def twE (gi : A.I → GL (Fin N) ℂ) (m : CP E → Fin N → Fin N → ℂ) (i : A.I) (a b : Fin N) : ℂ :=
  ∑ c, ∑ e, (gi i).val a c * (if A.φ i = coE (wI A i) then m (wI A i) c e else conj (m (wI A i) c e)) * ((gi i)⁻¹).val e b
theorem contDiff_twistedEntries (gi : A.I → GL (Fin N) ℂ) : ContDiff ℝ (⊤ : ℕ∞) (twE A gi) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  refine ContDiff.sum fun c _ => ContDiff.sum fun e _ => (contDiff_const.mul ?_).mul contDiff_const
  have h : ContDiff ℝ (⊤ : ℕ∞) fun m : CP E → Fin N → Fin N → ℂ => m (wI A i) c e :=
    (contDiff_apply ℝ ℂ e).comp ((contDiff_apply ℝ _ c).comp (contDiff_apply ℝ _ (wI A i)))
  split_ifs
  · exact h
  · exact Complex.conjCLE.contDiff.comp h
theorem eI_entry_eq_twE (gi : A.I → GL (Fin N) ℂ) (x : SimpleTraceFormula.ArchimedeanGL₄ E N) (i : A.I) (a b : Fin N) :
    (eI A gi x i).val a b = twE A gi (fun w c e => (x.2 w).val c e) i a b := by
  have hs : ∀ c e, (sw A i (x.2 (wI A i))).val c e =
      if A.φ i = coE (wI A i) then (x.2 (wI A i)).val c e else conj ((x.2 (wI A i)).val c e) := fun c e => by
    unfold sw; split_ifs <;> simp [cj]
  rw [archCoordinates_apply, twE]
  simp only [Units.val_mul, Matrix.mul_apply, Finset.sum_mul, hs]
  rw [Finset.sum_comm]
theorem smooth_comp_archCoordinates (gi : A.I → GL (Fin N) ℂ) {a : A.ArchimedeanGLProduct → ℂ} (hc : HasCompactSupport a)
    (h : ∀ x, ∃ G : (A.I → Fin N → Fin N → ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) G ∧ ∀ᶠ y in 𝓝 x, a y = G fun i a b => (y i).val a b) :
    SmI fun x : SimpleTraceFormula.ArchimedeanGL₄ E N => a (eI A gi x) := by
  obtain ⟨Ψ, hΨ, e⟩ := ext_zero (isOpenEmbedding_entries A) hc h
  refine ⟨hc.comp_homeomorph (eI A gi).toHomeomorph, fun p => Ψ (twE A gi p.2),
    hΨ.comp ((contDiff_twistedEntries A gi).comp contDiff_snd), fun x => ?_⟩
  show a (eI A gi x) = Ψ (twE A gi fun w i j => (x.2 w).val i j)
  rw [e]
  congr 1
  funext i a b
  exact eI_entry_eq_twE A gi x i a b
end UnitaryBaseChange.SmoothedCuspFormBound
namespace UnitaryBaseChange.MatrixLatticeDatum
open UnitaryBaseChange.SmoothedCuspFormBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅} {A₁ : Arc (E := E) 𝔅 (2 * n + 1)} (d : LatticeDatumChoices₂ A₁ Z)
  {A' ι κ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ]
theorem clSmt (S : Sym A₁.ArchimedeanGLProduct A' ι κ) : HasBoundedSmoothedCuspForms d S := by
  rintro ⟨L, hL, hr⟩ a f hc ha hf φ hφ
  have sa : SmI fun x : SimpleTraceFormula.ArchimedeanGL₄ E (2 * n + 1) => a (eI A₁ d.q.gi x) := by
    refine smooth_comp_archCoordinates A₁ d.q.gi hc fun x => ?_
    obtain ⟨F, hF, ev⟩ := ha x
    exact ⟨F ∘ L, hF.comp hL, ev.mono fun y hy => by rw [hy, hr]; rfl⟩
  have sf : IsLocallyConstantCompactSupport₂ fun x => f (d.q.e.symm x) :=
    ⟨hf.1.comp_continuous d.q.e.symm.continuous, hf.2.comp_homeomorph d.q.e.symm.toHomeomorph⟩
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  obtain ⟨C, hC⟩ := d.secondHypothesis E _ _ d.μ d.D (d.hD _) (Nat.succ_pos _) LatticeDatumChoices₂.two_pos _ _ sa sf φ hφ
  exact ⟨C, fun y => hC y⟩
end UnitaryBaseChange.MatrixLatticeDatum
