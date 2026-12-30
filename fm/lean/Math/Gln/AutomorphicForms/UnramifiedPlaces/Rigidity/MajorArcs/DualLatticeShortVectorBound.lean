import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.MajorArcs.LineStabiliser
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.MajorArcs.ShortVectorDualLattice

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator Pointwise

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.Steinberg (AdicGeneralLinear cv)
open GeneralLinearForms.Steinberg.Base
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.ConverseTheoremPreliminaries (wl IsTrivialOffPlaces)
open GeneralLinearForms.Arcs (Bump)
open Major

theorem s_major (Hl : St_local) (H : HilbertPeterssonConvolutionStatement) (Hp : PoincareSeriesProperty) : St_major := by
  intro r hr S P 𝒯 f hP hf
  obtain ⟨D, hD⟩ := good Hp hr
  obtain ⟨L₀, hL₀⟩ := (hD.fi f hf.cc).1
  obtain ⟨ε, ε0, hε⟩ := Major.size Hl hf
  refine ⟨ε, ε0, fun β₀ β n₀ n₁ w hw μ hμ => ?_⟩
  obtain ⟨T₀, M, C, M1, hs⟩ := hε β₀ β n₀ n₁ w hw μ.support hμ
  have A := H (r + 1) r.succ_pos
  have inf (b : BumpFunctionData (r + 1)) (hb : Bump b) : ∃ L, IsRightConvolutionProduct D S (InverseSupportSet b) L (sm b) := by
    obtain ⟨L, h⟩ := A.opInf b hb |((1 - (r + 1 : ℕ)) / 2 : ℂ).re|
    exact ⟨L, op_of H (h b _ hb (fun _ => le_rfl) le_rfl) fun x hx v _ => hx.1 v id⟩
  obtain ⟨L₁, O₁⟩ := inf β n₁.1
  obtain ⟨L₄, O₄⟩ := inf β₀ n₀.1
  have O₂ : IsRightConvolutionProduct D S _ _ (act μ) := op_of H (A.opAct μ) fun x hx v hv => (hμ x hx).2 v (Finset.mem_insert_of_mem hv)
  refine ⟨M * M, max (C + (r + 1) * ((T₀.card + 1) * Real.log M)) (L₁ * mass μ * L₄ * L₀.toReal), fun j T hT => ?_⟩
  have J := (adelicAnalysis_aux_three_holds ℚ (r + 1)).jF w
  have sp (x) (hx : x ∈ ((T.mapDomain (up r.le_succ)).mapDomain (finitePlaceEmbedding w : _ → G ℚ (r + 1))).support) : ∃ t ∈ T.support, finitePlaceEmbedding w (up r.le_succ t) = x := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
    exact ⟨t, ht, rfl⟩
  have O₃ : IsRightConvolutionProduct D S _ _ (blockAction w T) := op_of H (A.opAct _) fun x hx v hv => by
    obtain ⟨t, -, rfl⟩ := sp x hx
    exact (J _).2.2 v fun e => hw (e ▸ hv)
  have em : mass ((T.mapDomain (up r.le_succ)).mapDomain (finitePlaceEmbedding w : _ → G ℚ (r + 1))) = mass T := by
    rw [mass, Finsupp.sum_mapDomain_index_inj (Function.LeftInverse.injective fun y => (J y).2.1), Finsupp.sum_mapDomain_index_inj up_inj, mass]
  rw [em] at O₃
  have O := O₁.comp (O₂.comp (O₃.comp O₄))
  have c := cut_cc Hl w (2 * j) hf.cc
  have ok := O.ok _ (isBoundedContinuous_of_compactSupport c) (hD.fi _ c).1
  have sz (g) (z : sm β (act μ (blockAction w T (sm β₀ (truncateAt w (2 * j) f)))) g ≠ 0) : Size S T₀ M (lc g) ∧ lnd g ≤ C - j * Real.log (q w) := by
    obtain ⟨_, ⟨x₁, m₁, _, ⟨x₂, m₂, _, ⟨x₃, m₃, x₄, m₄, rfl⟩, rfl⟩, rfl⟩, z⟩ := O.supp z
    obtain ⟨t, ht, rfl⟩ := sp x₃ m₃
    exact hs j t (hT t ht) x₁ m₁ x₂ m₂ x₄ m₄ g z
  refine ⟨fun y h => D.part (sQ r) (sm β (act μ (blockAction w T (sm β₀ (truncateAt w (2 * j) f))))) (up r.le_succ h * RankinSelbergDefinitions.col r y),
    (O.part hD c _).cont.comp ((cont_up.comp continuous_snd).mul ((cont_col r).comp continuous_fst)), test Hl H hr hD O hP hf hw _, fun y h => ?_, fun y h z => ?_, fun y h => ?_⟩
  · have le := O.le _ (up r.le_succ h * RankinSelbergDefinitions.col r y) _ ENNReal.toReal_nonneg fun x _ => D.part_le (hL₀.mono (F' := truncateAt w (2 * j) f) fun g => by
      rw [truncateAt]; split_ifs <;> simp) (sQ r) _
    rw [← ok.2] at le
    exact le.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (le_max_right _ _) O₃.pos))
  · obtain ⟨p, hp, z⟩ := D.part_ne z
    obtain ⟨a, ha, la⟩ := hD.line hp h
    obtain ⟨s, l⟩ := sz _ z
    rw [← mul_assoc, lc_mul, ha, col_inv] at s
    obtain ⟨a1, a2⟩ := s.arc M1 (y := y) (a := a) (by rw [col_l, Pi.single_eq_same])
      fun i => by rw [col_c, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.castSucc_ne_last _), zero_add, Pi.neg_apply]
    rw [logNormDet_mul₈, logNormDet_mul₈, la, logNormDet_blockEmbedding₂, logNormDet_column] at l
    have := mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ r + 1 by positivity)
    exact ⟨a1, by linarith [le_max_left (C + (r + 1) * ((T₀.card + 1) * Real.log M)) (L₁ * mass μ * L₄ * L₀.toReal)]⟩
  · rw [show series w (2 * j) f = _ from (hD.fi _ c).2]
    exact (congrFun (ok.2 _) _).symm.trans (hD.unfold (O.bc _ (isBoundedContinuous_of_compactSupport c)).cont ok.1 (fun g z => (sz g z).1.ne) y h)

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
