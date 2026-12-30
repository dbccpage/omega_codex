import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.GlobalIntegral.AutomorphicVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalIntegralChoice
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g

theorem main : NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → SmoothVectors₃.SmoothVectorFamilyExistence → SmoothVectors₃.St_kf → RankinSelbergIntegrals.RankinSelbergAuxiliaryStatement → ForcedZeros.St_gCh := by
  intro _ hB _ _ hKi hKf hfit k _ _ _ m n d ε hd hε
  have hVi : ∀ w ∈ d.V, IsInvariantRationalUnipotentFromRow n w ∧ ∀ y, RightTranslationOperator₂ (jE y) w ∈ d.V := fun w hw => ⟨(hd.mem w hw).1.1.1, hd.inf w hw⟩
  obtain ⟨vv, hv⟩ := hKi k k m n d.X d.h d.V d.φ ε hd.pos hε hd.cl hVi hd.phi.1 hd.phi.2
  obtain ⟨C, hC⟩ := hfit k k d.X d.D d.M₁ 1 d.S one_pos hd.md
  obtain ⟨M, hM, -⟩ := hC d.S subset_rfl
  have hlt := UnequalRankTestFamily.m_lt (hB k) hM.lt
  rcases Nat.lt_or_ge m n with hmn | hmn
  · obtain ⟨e, he, hkf⟩ := hKf m
    obtain ⟨T, hT⟩ := hkf k k m n d.X d.h d.S M d.D le_rfl hmn hd.dif hM.md hlt hM.th
    exact ⟨⟨ε, vv, M, e, m, T, fun _ => True⟩, rfl, hε, hv, hM, he, hT, Or.inr ⟨hmn, rfl, rfl⟩⟩
  · have hmn' : m = n := le_antisymm d.h hmn
    have hpos := hd.pos
    obtain ⟨e, he, hkf⟩ := hKf (m - 1)
    obtain ⟨T, hT⟩ := hkf k k m n d.X d.h d.S M d.D (Nat.sub_le m 1) (by omega) hd.dif hM.md hlt hM.th
    refine ⟨⟨ε, vv, M, e, m - 1, T, cut (M ^ e * d.Mv)⟩, rfl, hε, hv, hM, he, hT, Or.inl ⟨hmn', by show m - 1 + 1 = m; omega, rfl, ?_⟩⟩
    intro i hi
    exact hd.last _ (by show i.val + 1 = n; omega)

end GeneralLinearForms.Proofs₂.GlobalIntegralChoice
