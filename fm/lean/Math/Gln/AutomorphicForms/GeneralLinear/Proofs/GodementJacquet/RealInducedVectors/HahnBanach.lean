import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealInducedVectors.UnitOfMatrix

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionRealPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {n : ℕ}

abbrev O (n : ℕ) : Type := {x : GL (Fin n) ℝ // transposeInverse₃ x = x}
abbrev BoundedLengthWord (n N : ℕ) : Type := Σ k : Fin (N + 1), (Fin k → Fin n × Fin n)
def wl' {N : ℕ} (s : BoundedLengthWord n N) : List (Fin n × Fin n) := List.ofFn s.2

theorem wl'_len {N : ℕ} (s : BoundedLengthWord n N) : (wl' s).length ≤ N := by
  rw [wl', List.length_ofFn]; exact Nat.lt_succ_iff.mp s.1.isLt

theorem wl'_surj {N : ℕ} (w : List (Fin n × Fin n)) (hw : w.length ≤ N) : ∃ s : BoundedLengthWord n N, wl' s = w :=
  ⟨⟨⟨w.length, Nat.lt_succ_of_le hw⟩, fun i => w.get i⟩, List.ofFn_get w⟩

variable [CompactSpace (O n)] {N : ℕ}

def ph (N : ℕ) (F : GL (Fin n) ℝ → ℂ) : BoundedLengthWord n N → C(O n, ℂ) := fun s =>
  if h : Continuous (wd (wl' s) F) then ⟨fun o => wd (wl' s) F o.1, h.comp continuous_subtype_val⟩ else 0

section r1
variable (h1 : ConverseTheoremPreliminaries.St_r1)
include h1

theorem wordDerivFamily_apply {F : GL (Fin n) ℝ → ℂ} (hF : IsSmoothOnRealGroup F) (s : BoundedLengthWord n N) (o : O n) : ph N F s o = wd (wl' s) F o.1 := by
  rw [ph, dif_pos (cont_wd h1 hF _)]; rfl

theorem wordDerivFamily_smul_add {F F' : GL (Fin n) ℝ → ℂ} (hF : IsSmoothOnRealGroup F) (hF' : IsSmoothOnRealGroup F') (c : ℂ) :
    ph N (c • F + F') = c • ph N F + ph N F' := by
  funext s; ext o
  rw [wordDerivFamily_apply h1 (smooth_smul_add₂ h1 hF hF' c), wd_add h1 hF hF']
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    wordDerivFamily_apply h1 hF, wordDerivFamily_apply h1 hF']

theorem wordDerivFamily_smul {F : GL (Fin n) ℝ → ℂ} (hF : IsSmoothOnRealGroup F) (c : ℂ) : ph N (c • F) = c • ph N F := by
  funext s; ext o
  rw [wordDerivFamily_apply h1 (smooth_smul_function h1 hF c), wd_smul h1 hF]
  simp only [Pi.smul_apply, ContinuousMap.smul_apply, wordDerivFamily_apply h1 hF]

theorem norm_wordDerivFamily_le {F : GL (Fin n) ℝ → ℂ} (hF : IsSmoothOnRealGroup F) {B : ℝ} (hB : 0 ≤ B) (h : HasOrthogonalDerivativeBound N F B) : ‖ph N F‖ ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun s => (ContinuousMap.norm_le _ hB).2 fun o => ?_
  rw [wordDerivFamily_apply h1 hF]; exact h _ (wl'_len s) _ o.2

theorem PB_norm_ph {F : GL (Fin n) ℝ → ℂ} (hF : IsSmoothOnRealGroup F) : HasOrthogonalDerivativeBound N F ‖ph N F‖ := by
  intro w hw x hx
  obtain ⟨s, rfl⟩ := wl'_surj (N := N) w hw
  have := (ContinuousMap.norm_coe_le_norm (ph N F s) ⟨x, hx⟩).trans (norm_le_pi_norm (ph N F) s)
  rwa [wordDerivFamily_apply h1 hF] at this

theorem hb {V : Set (GL (Fin n) ℝ → ℂ)} (hs : ∀ f ∈ V, IsSmoothOnRealGroup f) (hsp : (Submodule.span ℂ V : Set _) = V)
    {l : (GL (Fin n) ℝ → ℂ) →ₗ[ℂ] ℂ} (hl : IsBoundedByDerivativesOnOrthogonal V l) :
    ∃ N, ∃ L : (BoundedLengthWord n N → C(O n, ℂ)) →L[ℂ] ℂ, ∀ f ∈ V, l f = L (ph N f) := by
  obtain ⟨N, C, hC⟩ := hl
  have hC' : ∀ f ∈ V, ‖l f‖ ≤ C * ‖ph N f‖ := fun f hf => hC f hf _ (PB_norm_ph h1 (hs f hf))
  set P := Submodule.span ℂ V
  have memV : ∀ p : P, (p : GL (Fin n) ℝ → ℂ) ∈ V := fun p => by
    have := p.2; rw [← SetLike.mem_coe, hsp] at this; exact this
  let Φ : P →ₗ[ℂ] (BoundedLengthWord n N → C(O n, ℂ)) :=
    { toFun := fun p => ph N p
      map_add' := fun p q => by
        have := wordDerivFamily_smul_add h1 (N := N) (hs _ (memV p)) (hs _ (memV q)) 1
        rw [one_smul, one_smul] at this; exact this
      map_smul' := fun c p => wordDerivFamily_smul h1 (hs _ (memV p)) c }
  have hker : LinearMap.ker Φ ≤ LinearMap.ker (l ∘ₗ P.subtype) := fun p hp => by
    rw [LinearMap.mem_ker] at hp ⊢
    have := hC' p (memV p)
    change ph N (p : GL (Fin n) ℝ → ℂ) = 0 at hp
    rw [hp, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  let L0 : LinearMap.range Φ →ₗ[ℂ] ℂ :=
    (LinearMap.ker Φ).liftQ (l ∘ₗ P.subtype) hker ∘ₗ (LinearMap.quotKerEquivRange Φ).symm.toLinearMap
  have hL0 : ∀ p : P, L0 ⟨Φ p, LinearMap.mem_range_self Φ p⟩ = l p := fun p => by
    simp only [L0, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply,
      Submodule.coe_subtype]
  have hbd : ∀ y, ‖L0 y‖ ≤ C * ‖y‖ := by
    rintro ⟨y, p, rfl⟩
    rw [hL0 p]; exact hC' p (memV p)
  obtain ⟨L, hL, -⟩ := exists_extension_norm_eq (LinearMap.range Φ) (LinearMap.mkContinuous L0 C hbd)
  refine ⟨N, L, fun f hf => ?_⟩
  have := hL ⟨Φ ⟨f, Submodule.subset_span hf⟩, LinearMap.mem_range_self Φ _⟩
  rw [LinearMap.mkContinuous_apply, hL0] at this
  exact this.symm

end r1

end GeneralLinearForms.GodementJacquet.ConvolutionRealPlace
