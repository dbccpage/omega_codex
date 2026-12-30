import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Classes.ConvolutionNonvanishing
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaClassNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.KernelConvolutionRules

theorem exists_modulus_with_local_norms {k : Type} [Field k] [NumberField k] (hmv : ModulusWithGivenComponent) (t : ∀ u : Pl k, u.adicCompletion k) (T : Finset (Pl k)) :
    (∀ u ∈ T, t u ≠ 0 ∧ ‖t u‖ ≤ 1) → ∃ N : (Ad k)ˣ, IsModulus₂ (T : Set (Pl k)) N ∧ ∀ u ∈ T, ‖pv u N.val‖ = ‖t u‖ := by
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨1, ⟨by simp, fun v => by simp, fun v _ => by simp⟩, fun u hu => absurd hu (Finset.notMem_empty u)⟩
  | insert v T hv ih =>
    intro ht
    obtain ⟨N, hN, hNn⟩ := ih fun u hu => ht u (Finset.mem_insert_of_mem hu)
    obtain ⟨Mv, hMv, hMt⟩ := hmv k v (t v) (ht v (Finset.mem_insert_self v T)).1 (ht v (Finset.mem_insert_self v T)).2
    have hvT : ‖pv v N.val‖ = 1 := hN.2.2 v (by simpa using hv)
    refine ⟨N * Mv, ⟨?_, fun w => ?_, fun w hw => ?_⟩, fun u hu => ?_⟩
    · rw [Units.val_mul, map_mul, hN.1, hMv.1, one_mul]
    · rw [Units.val_mul, map_mul, norm_mul]
      exact mul_le_one₀ (hN.2.1 w) (norm_nonneg _) (hMv.2.1 w)
    · have h1 : w ≠ v := fun e => hw (by simp [e])
      have h2 : w ∉ T := fun e => hw (by simp [e])
      rw [Units.val_mul, map_mul, norm_mul, hN.2.2 w (by simpa using h2), hMv.2.2 w (by simpa using h1), one_mul]
    · rw [Units.val_mul, map_mul, norm_mul]
      by_cases e : u = v
      · subst e
        rw [hvT, hMt, one_mul]
      · rw [hNn u ((Finset.mem_insert.1 hu).resolve_left e), hMv.2.2 u (by simpa using e), mul_one]

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → LocalZetaFunction.St_mod → ModulusWithGivenComponent → ClassNonemptyWithParameters := by
  intro hb hh hmod hmv k _ _ _ f S β hPar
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
  have hsat : ∀ u ∉ S, Sat u (cv α f.φ) (β u) := fun u hu => p_sat hb hh hKr hFc u _ (hPar u hu)
  have hl0 : Lev Set.univ M₀ (cv α f.φ) := p_lev hKr
  obtain ⟨S', M', -, hMd', hle, hlt⟩ := hmod k S M₀ M₀
  obtain ⟨M, hMd, hMn⟩ := exists_modulus_with_local_norms hmv (fun u => pv u M'.val) S fun u _ => ⟨(M'.isUnit.map (pv u)).ne_zero, hMd'.2.1 u⟩
  refine ⟨cv α f.φ, M, ⟨hcf, ?_, M₀, hMd0, hl0⟩, hMd, fun u hu => by rw [hMn u hu]; exact hlt u hu, ?_, hsat⟩
  · show ∀ᶠ v in cofinite, _
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
    exact ⟨β v, hPar v (by simpa using hv), hsat v (by simpa using hv)⟩
  · refine C.lev Set.univ M _ hc fun v _ y g hy => ?_
    have hy1 : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))
    by_cases hv : v ∈ S
    · refine hl0 y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, fun w => ⟨(hy.2.2 w).1, fun a b => ?_⟩⟩
      by_cases e : w = v
      · subst e
        exact ((hy.2.2 w).2 a b).trans (by rw [hMn w hv]; exact (hle w).1)
      · rw [hy.2.1 w (by simpa using e)]
        simp
    · have e : y = finitePlaceEmbedding v (gv v y) := by
        refine C.ext _ _ (by rw [hy1, (C.jF v _).1]) fun w => ?_
        by_cases e : w = v
        · subst e; rw [(C.jF w _).2.1]
        · rw [(C.jF v _).2.2 w e, hy.2.1 w (by simpa using e)]
      rw [e]
      exact (hsat v hv).2.1 _ (hy.2.2 v).1 g

end GeneralLinearForms.Proofs₂.LocalZetaClassNonvanishing
