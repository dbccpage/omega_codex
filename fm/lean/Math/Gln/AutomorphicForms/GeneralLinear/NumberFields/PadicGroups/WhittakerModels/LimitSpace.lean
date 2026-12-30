import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.Spaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.UniformBound

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

namespace RegularSpaceLimit
open GeneralLinearForms.Pairs
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {L : Place v} {n : ℕ} {ι : Type} {U : Ultrafilter ι} {A : ι → Space L n} {w : GLv v n → ℂ}

theorem move (h : w ∈ limits U A) (ν) : act ν w ∈ limits U A := by
  obtain ⟨e, x, hx, t⟩ := h
  obtain ⟨s, s0, hs⟩ := exists_smoothOfLevel_act ν e.2.1
  obtain ⟨e', he, -⟩ := exists_level s0 s0
  exact ⟨e', fun i => act ν (x i), fun i => ⟨(A i).move _ (hx i).1 ν, smoothOfLevel_mono (hs _ (hx i).2) he⟩,
    tendsto_pi_nhds.2 fun g => tendsto_finsetSum _ fun y _ => (tendsto_pi_nhds.1 t _).const_mul _⟩
theorem tempered (R : ∀ i, (A i).Regular) (h : w ∈ limits U A) : L.Tempered w := fun σ σ0 Ω hΩ => by
  have one (y : GLv v n) : ∃ C, ∀ l, ‖w (diagPow L.ϖ l * y)‖ ≤ C * q v ^ (σ * ∑ i, |(l i : ℝ)| - twoRhoPairing l / 2) := by
    obtain ⟨e, x, hx, t⟩ := move h (Finsupp.single y 1)
    obtain ⟨S, H⟩ := (s_uniform L).bound n e
    obtain ⟨C, H⟩ := H σ σ0
    refine ⟨C * ∑ g ∈ S, ‖w (g * y)‖, fun l => ?_⟩
    simpa only [act_single, one_mul, mul_one, mul_right_comm C] using le_of_tendsto_of_tendsto' (tendsto_pi_nhds.1 t _).norm
      ((tendsto_finsetSum _ fun g _ => (tendsto_pi_nhds.1 t g).norm).const_mul _) fun i => (H _ (R i) _ (hx i).1 (hx i).2).2 l 1 (one_mem _)
  choose C hC using one
  obtain ⟨e, x, hx, t⟩ := h
  obtain ⟨T, hT⟩ := hΩ.elim_finite_subcover (fun y => (y⁻¹ * ·) ⁻¹' PrincipalCongruenceSubgroup₉ v n e.1) (fun y => (isOpen_Kl e.2.1).preimage (continuous_const_mul _))
    fun y _ => Set.mem_iUnion.2 ⟨y, show y⁻¹ * y ∈ congr v n e.1 by simp⟩
  refine ⟨∑ y ∈ T, |C y|, fun l o ho => ?_⟩
  obtain ⟨y, hy, ho⟩ := Set.mem_iUnion₂.1 (hT ho)
  have := hC y l
  rw [← smoothOfLevel_iff.1 (hasLevel_of_tendsto (fun i => (hx i).2) t) _ ho, mul_assoc, mul_inv_cancel_left] at this
  exact this.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (fun y _ => abs_nonneg (C y)) hy)) (Real.rpow_nonneg (one_pos.trans one_lt_q).le _))
end RegularSpaceLimit
open Pairs

theorem s_limitSpace {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_limitSpace L := by
  rintro n ι U A R ⟨w₀, h₀, w0⟩
  choose ω h1 hω using fun i => (A i).centre
  choose η _ hη using fun z => (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds (U.map (ω · z)) (tendsto_principal.2 (.of_forall fun i => mem_sphere_zero_iff_norm.2 (h1 i z)))
  replace hη z : Tendsto (ω · z) U (𝓝 (η z)) := hη z
  refine ⟨⟨⟨⟨⟨limits U A, ?_⟩, h₀.imp fun e _ => ⟨0, fun i => ⟨zero_mem _, fun _ _ _ _ => rfl⟩, tendsto_const_nhds⟩⟩, ?_⟩, (A U.neBot.nonempty.some).pos, (Submodule.ne_bot_iff _).2 ⟨w₀, h₀, w0⟩,
    fun w h => ⟨?_, RegularSpaceLimit.tempered R h⟩, fun w => RegularSpaceLimit.move, ?_, ⟨⟨η, tendsto_nhds_unique (hη 1) (by simp)⟩, fun y z => tendsto_nhds_unique (hη _) (by simpa using (hη y).mul (hη z))⟩,
    fun z => tendsto_nhds_unique (hη z).norm (by simp [h1]), ?_⟩, rfl⟩
  · rintro w w' ⟨e, x, hx, t⟩ ⟨e', x', hx', t'⟩
    obtain ⟨d, a, b⟩ := exists_level e.2.1 e'.2.1
    exact ⟨d, x + x', fun i => ⟨add_mem (hx i).1 (hx' i).1, fun k c c' g => congrArg₂ (· + ·) (smoothOfLevel_mono (hx i).2 a k c c' g) (smoothOfLevel_mono (hx' i).2 b k c c' g)⟩, t.add t'⟩
  · rintro a w ⟨e, x, hx, t⟩
    exact ⟨e, a • x, fun i => ⟨(A i).W.smul_mem a (hx i).1, fun k c c' g => congrArg (a * ·) ((hx i).2 k c c' g)⟩, t.const_smul a⟩
  · obtain ⟨e, x, hx, t⟩ := h
    exact ⟨fun u g hu => tendsto_nhds_unique (tendsto_pi_nhds.1 t _) (((tendsto_pi_nhds.1 t g).const_mul _).congr fun i => (Space.left (hx i).1 u g hu).symm), e.1, e.2.1, hasLevel_of_tendsto (fun i => (hx i).2) t⟩
  · rintro w ⟨e, x, hx, t⟩
    exact ⟨e, _, fun i => ⟨(A i).flip _ (hx i).1, hasLevel_star_sharp (hx i).2⟩, tendsto_pi_nhds.2 fun g => by simpa only [Pi.star_apply, sharp_eq le_rfl] using (tendsto_pi_nhds.1 t _).star⟩
  · rintro w ⟨e, x, hx, t⟩ z g
    exact tendsto_nhds_unique (tendsto_pi_nhds.1 t _) (((hη z).mul (tendsto_pi_nhds.1 t g)).congr fun i => (hω i _ (hx i).1 z g).symm)

end GeneralLinearForms.LocalBijection
