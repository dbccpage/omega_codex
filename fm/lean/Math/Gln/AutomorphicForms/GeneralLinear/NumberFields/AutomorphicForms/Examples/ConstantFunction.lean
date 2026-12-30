import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.RankTwoLemmas
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg MeasureTheory Matrix
open scoped Classical

namespace GeneralLinearForms.Examples₂
open GeneralLinearForms.Main.Top
namespace Const

theorem elementaryDeriv_const {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (a b : Fin n) (c : ℂ) (g : H) : elementaryLieDerivative j a b (fun _ => c) g = 0 := by
  simp [elementaryLieDerivative, lie]

theorem inf_one {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] (j : GL (Fin 1) 𝕜 →* H) : InfAt j (fun _ => 1) {0} :=
  ⟨rfl, fun _ => ⟨fun _ => 1, contDiffOn_const, fun _ => rfl⟩, fun u g => by simp [capelli, elementaryDeriv_const, List.finRange_succ]⟩

theorem inf_two {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] (j : GL (Fin 2) 𝕜 →* H) : InfAt j (fun _ => 1) {1 / 2, -(1 / 2)} := by
  refine ⟨rfl, fun _ => ⟨fun _ => 1, contDiffOn_const, fun _ => rfl⟩, fun u g => ?_⟩
  have : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [capelli, this, Finset.sum_pair (by decide)]
  simp [elementaryDeriv_const, List.finRange_succ]
  ring

theorem not_l2 {K : Type} [Field K] [NumberField K] {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] [NoncompactSpace k]
    [LocallyCompactSpace (GL (Fin 2) k)] (j : GL (Fin 2) k →* G K 2) : ¬HasAlmostSquareIntegrableCoefficient j fun _ => 1 := by
  rintro ⟨μ, _, -, h⟩
  let S := (GeneralLinearGroup.det : GL (Fin 2) k →* kˣ).ker
  have cl : IsClosed (S : Set (GL (Fin 2) k)) := by
    have : (S : Set (GL (Fin 2) k)) = {g | g.val.det = 1} := by
      ext g; simp [S, MonoidHom.mem_ker, Units.ext_iff]
    rw [this]; exact isClosed_eq Units.continuous_val.matrix_det continuous_const
  have : LocallyCompactSpace S := cl.locallyCompactSpace
  have : BorelSpace S := ⟨rfl⟩
  have : NoncompactSpace S := not_compactSpace_iff.1 fun _ => by
    have c : Continuous fun g : S => g.val.val 0 1 := (Units.continuous_val.comp continuous_subtype_val).matrix_elem 0 1
    refine noncompact_univ k ?_
    rw [← Function.Surjective.range_eq (f := fun g : S => g.val.val 0 1) fun x => ⟨⟨GeneralLinearGroup.upperRightHom x, ?_⟩, by simp⟩]
    · exact isCompact_range c
    · simp [S, MonoidHom.mem_ker, Units.ext_iff]
  have := h Measure.haar inferInstance 3 (by norm_num)
  simp only [star_one, mul_one, integral_const, probReal_univ, one_smul] at this
  rw [memLp_const_iff (by simp) (by simp), measure_univ_of_isMulLeftInvariant] at this
  simp at this

end Const
open GeneralLinearForms.Examples₂.Const

theorem s_const (K : Type) [Field K] [NumberField K] (h1 : St_cos K) : St_const K := by
  refine ⟨⟨⟨1, one_pos, fun _ => 1, Proofs₂.TrivialCuspForm₂.cusp_one K⟩, rfl, fun v => ⟨rfl, fun _ _ _ => rfl, fun ϖ _ i hi g => ?_⟩, fun τ => ⟨fun _ => inf_one _, fun _ _ _ => inf_one _⟩⟩,
    fun h => ?_, fun v => ⟨(h1 v _ _ _).2 ⟨fun _ _ _ => rfl, fun ϖ _ g => ?_⟩, ?_⟩, fun τ => ⟨fun _ => inf_two _, fun _ _ _ => inf_two _⟩, fun j => not_l2 j⟩
  · have h6 := (s_Ve_uniformiserAndDetCompatibility K 1 v).2.2.2.2.2 (fun _ : G K 1 => (1 : ℂ)) ϖ (fun _ _ _ => rfl) g
    interval_cases i
    · rw [h6.2]; simp [Multiset.esymm]
    · rw [h6.1]; simp [Multiset.esymm, Multiset.powersetCard_one]
  · have := s_Ra_adelesLocallyCompact K
    have := (adelicAnalysis_average_holds K (Blk 2 1)).prob
    simpa [RankinSelbergDefinitions.avg] using ((adelicAnalysis_cusp_holds K 2 _).1 h).2 1 one_pos one_lt_two 1
  · have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
    have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
    have n : Fintype.card (𝓞 K ⧸ v.asIdeal) = nm v := by rw [nm, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    have p : 0 < nm v := n ▸ Fintype.card_pos
    have z : rt (nm v) ≠ 0 := by simpa [rt] using p.ne'
    have sq : rt (nm v) * rt (nm v) = nm v := by rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
    have b : Fintype.card (Blk 2 1) = 1 := by decide
    refine ⟨?_, by rw [mul_inv_cancel₀ z, one_mul]⟩
    rw [opU, opV, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, b, n, mul_add, sq, mul_inv_cancel₀ z]
    simp
  · obtain ⟨-, c, o⟩ := s_converseTheoremPreliminaries_St_f1 K v 2
    obtain ⟨J, -, o, le, -⟩ := o (1 / 2) (by norm_num) (by norm_num)
    have := c.locallyCompactSpace_of_mem_nhds_of_group ((Subgroup.isOpen_mono le o).mem_nhds (KO v 2).one_mem)
    have : NoncompactSpace (v.adicCompletion K) :=
      letI := Valued.toNontriviallyNormedField (v.adicCompletion K) (WithZero (Multiplicative ℤ))
      inferInstance
    exact not_l2 _

end GeneralLinearForms.Examples₂
