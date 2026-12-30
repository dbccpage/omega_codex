import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedEverywhere.UOperator.RayEigenvector

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedEverywhere_t1u
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc

theorem main : NumberFieldPlaces.St_q1 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_char → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → ConverseTheoremPreliminaries.St_f1 → IwahoriForms.St_res → IwahoriForms.ScalarTranslationCentralCharacter → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → IwahoriForms.St_vPt → TemperedEverywhere.ExponentBoundOfHeckeEigenvalueBound := by
  intro hq hsU hb hc hpsi hch hmat co1 co2 f1 hr descentField1 hlevj hclsp hvPt k _ _ hT _ v f δ α hB hR
  obtain ⟨ψ, ⟨hcu, hS, -⟩, h1, h2⟩ := vec (hb k) hc hpsi hmat co1 co2 f1 hr hlevj hclsp hvPt hR
  have q1 := q_gt v
  have q0 : 0 < q v := one_pos.trans q1
  have hB' : SatakeSystemBackground.Bdd (⟨f.n, f.pos, ψ, hcu⟩ : Form k) δ := by
    filter_upwards [hB, hS] with u ⟨a, ha, ha'⟩ ⟨b, hb1, hb2⟩
    exact ⟨a, hsU k f u _ _ hb1 ha ▸ hb2, ha'⟩
  suffices h : ‖α‖ ≤ q v ^ δ by
    rw [ht, div_le_iff₀ (Real.log_pos q1), ← Real.log_rpow q0]
    exact Real.log_le_log (norm_pos_iff.2 hR.1) h
  by_cases hn : 1 < f.n
  · have := hT v ⟨f.n, f.pos, ψ, hcu⟩ δ _ hn hB' h1 h2
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
    exact le_of_mul_le_mul_left this (pow_pos (Real.sqrt_pos.2 q0) _)
  obtain ⟨n, pos, φ, hφ⟩ := f
  obtain rfl : n = 1 := by simp only at hn; omega
  obtain ⟨η, hη, e1, e2⟩ := (hch k).1 ⟨1, pos, ψ, hcu⟩
  have := (hq k).2.1
  obtain ⟨u, a, ha, ha'⟩ := hB'.exists
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 ha.1
  have hz := ha' z (Multiset.mem_singleton_self z)
  rw [show ‖z‖ = 1 by simpa using (e2 u _ ha).2] at hz
  have hδ : 0 ≤ δ := by
    by_contra h
    exact absurd (Real.rpow_lt_one_of_one_lt_of_neg (q_gt u) (not_le.1 h)) (not_lt.2 hz)
  refine le_trans (le_of_eq ?_) (Real.one_le_rpow q1.le hδ)
  obtain ⟨-, -, ϖ, -, h3⟩ := h2
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hcu.ne
  have h4 := h3 g
  have : IsEmpty (Blk 1 1) := ⟨fun p => by have := p.2; have := p.1.2.2; omega⟩
  have hu : ∀ x : Blk 1 1 → v.adicCompletion k, (uni x : GL (Fin 1) _) = 1 := fun x => by
    refine Units.ext ?_
    show 1 + blk x = 1
    rw [add_eq_left]; ext a b
    rw [blk, of_apply, dif_neg fun h => this.false ⟨(a, b), h⟩]; rfl
  rw [finsum_unique, hu, one_mul, descentField1 k v 1 ψ η e1] at h4
  have h5 := congrArg norm (mul_right_cancel₀ hg h4)
  rw [show ‖GammaMultiplicativity.cu η v ϖ‖ = 1 from hη.abs _] at h5
  simpa using h5.symm

end GeneralLinearForms.Proofs₂.TemperedEverywhere_t1u
