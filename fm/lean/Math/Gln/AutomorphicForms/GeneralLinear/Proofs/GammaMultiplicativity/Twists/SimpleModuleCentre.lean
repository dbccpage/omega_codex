import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemoval
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Classes.ConvolutionNonvanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.SimpleModuleCentralAction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.KernelConvolutionRules GeneralLinearForms.Proofs₂.LocalZetaClassNonvanishing

theorem scalarMatrix_mul_comm₁₀ {A : Type} [CommRing A] {n : ℕ} (t : Aˣ) (g : GL (Fin n) A) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  ext a b
  simp [blockScalarDiagonal, diagonal_mul, mul_diagonal, mul_comm]

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem jc (C : AdelicGLComponentProperties k n) (v : Pl k) (x : (v.adicCompletion k)ˣ) (g : G k n) : finitePlaceEmbedding v (blockScalarDiagonal n x) * g = g * finitePlaceEmbedding v (blockScalarDiagonal n x) := by
  refine C.ext _ _ (by simp only [map_mul, (C.jF v _).1, one_mul, mul_one]) fun w => ?_
  by_cases e : w = v
  · subst e; simp only [map_mul, (C.jF w _).2.1]; exact scalarMatrix_mul_comm₁₀ _ _
  · simp only [map_mul, (C.jF v _).2.2 w e, one_mul, mul_one]

theorem central_invariant_of_mem_span (z : G k n) (hz : ∀ g, z * g = g * z) (S : Finset (Pl k)) (φ ψ : G k n → ℂ) (h : ∀ y, φ (y * z) = φ y) (hψ : ψ ∈ spn S φ) :
    ∀ y, ψ (y * z) = ψ y := by
  unfold spn at hψ
  induction hψ using Submodule.span_induction with
  | mem ψ hm =>
    obtain ⟨y0, -, rfl⟩ := hm
    intro y
    show φ (y * z * y0) = φ (y * y0)
    rw [mul_assoc, hz, ← mul_assoc, h]
  | zero => intro y; rfl
  | add a b _ _ ha hb => intro y; simp only [Pi.add_apply, ha y, hb y]
  | smul c a _ ha => intro y; simp only [Pi.smul_apply, ha y]

theorem first [AdeleTopologyProperties k] (hb : ConverseTheoremPreliminaries.St_base) (hh : ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute) (f : Form k) (hf : Eigen f) : ∃ (α : G k f.n → ℝ) (M₀ : (Ad k)ˣ),
    InCuspidalClass f (cv α f.φ) ∧ IsModulus₂ Set.univ M₀ ∧ Lev Set.univ M₀ (cv α f.φ) := by
  have hfin : {v : Pl k | ¬ ∃ a, Sat v f.φ a}.Finite := hf
  have C := hb.cmp k f.n
  have hFc : Continuous f.φ := f.cusp.cont
  obtain ⟨g₀, hg₀⟩ : ∃ g, f.φ g ≠ 0 := by
    by_contra h
    push Not at h
    exact f.cusp.ne (funext h)
  have hU₁ : {y : G k f.n | ‖f.φ (g₀ * y) - f.φ g₀‖ < ‖f.φ g₀‖ / 2} ∈ 𝓝 (1 : G k f.n) := by
    have c : Continuous fun y : G k f.n => ‖f.φ (g₀ * y) - f.φ g₀‖ := ((hFc.comp (continuous_const.mul continuous_id)).sub continuous_const).norm
    refine (c.isOpen_preimage _ isOpen_Iio).mem_nhds ?_
    show ‖f.φ (g₀ * 1) - f.φ g₀‖ < ‖f.φ g₀‖ / 2
    rw [mul_one, sub_self, norm_zero]
    exact half_pos (norm_pos_iff.2 hg₀)
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G k f.n)
  obtain ⟨ε, M₀, hε, hMd0, hn⟩ := C.nhd' _ (Filter.inter_mem hU₁ hK1)
  have hKr := Kr_al hb.bas hb.cmp M₀ hMd0.2.1 ε hε K hK fun y hy => (hn y hy).2
  obtain ⟨α, hα⟩ : ∃ α : G k f.n → ℝ, α = al (hb.bas k) (hb.cmp k f.n) M₀ ε := ⟨_, rfl⟩
  rw [← hα] at hKr
  have hc : Continuous (cv α f.φ) := continuous_convolution_kernel hKr.cont hKr.cpt hFc
  have hne : cv α f.φ ≠ 0 := fun h => p_nz hKr hFc g₀ hg₀ (fun y hy => (hn y (Near_univ_of_al_ne_zero _ _ M₀ ε y (hα ▸ hy))).1.le) (by rw [h]; rfl)
  have hcf : IsCuspForm (cv α f.φ) := (hb.cusp k f.n _).2 hc (cuspidal_convolution₂ hb hKr hFc ((hb.cusp k f.n _).1 f.cusp))
    (fun z => by
      obtain ⟨c, hc⟩ := f.cusp.cen z
      exact ⟨c, p_cen _ c hc⟩)
    (by
      obtain ⟨B, hB⟩ := f.cusp.bdd
      exact ⟨_, p_bd hKr B hB⟩) hne
  have hl0 : Lev Set.univ M₀ (cv α f.φ) := p_lev hKr
  refine ⟨α, M₀, ⟨hcf, ?_, M₀, hMd0, hl0⟩, hMd0, hl0⟩
  show ∀ᶠ v in cofinite, _
  filter_upwards [hfin.compl_mem_cofinite] with v hv
  have hv' : ∃ a, Sat v f.φ a := by
    by_contra h
    exact hv h
  obtain ⟨a, ha⟩ := hv'
  exact ⟨a, ha, p_sat hb hh hKr hFc v _ ha⟩

theorem core : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → LocalZetaFunction.SimpleVectorExists → LocalZetaFunction.ClassClosedUnderSpan → SimpleVectorKeepsCentralInvariance := by
  intro hb hh hsmp hsp k _ _ _ _ v f hf
  obtain ⟨α, M₀, hCl, hMd0, hl0⟩ := first hb hh f hf
  have hlev : Lev {v} M₀ (cv α f.φ) := fun y g hy => hl0 y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  obtain ⟨φ', hE, hne', hS⟩ := hsmp k v f (cv α f.φ) M₀ hCl hlev
  refine ⟨φ', M₀, hsp k f _ φ' {v} hCl hE.1 hne', hMd0.2.1 v, hS, fun x hx => ?_⟩
  refine central_invariant_of_mem_span _ (jc (hb.cmp k f.n) v x) {v} (cv α f.φ) φ' (fun g => ?_) hE.1
  unfold cv
  congr 1; funext y
  rw [mul_assoc, jc (hb.cmp k f.n) v x, ← mul_assoc, hx]

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → LocalZetaFunction.SimpleVectorExists → LocalZetaFunction.ClassClosedUnderSpan → ReductionTheory.St_mat → AdelicAnalysis.St_cmp → SimpleVectorKeepsCentralInvariance :=
  fun hb hh _ _ hsmp hsp _ _ => core hb hh hsmp hsp

end GeneralLinearForms.Proofs₂.SimpleModuleCentralAction
