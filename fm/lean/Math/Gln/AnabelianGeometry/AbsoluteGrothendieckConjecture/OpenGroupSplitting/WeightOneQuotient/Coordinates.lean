import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.FreeBasisDense
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Statement

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate

open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem cl_cont_of_lc {X : Type} [TopologicalSpace X] (f : X → ℤ_[p])
    (hf : ∀ k, IsLocallyConstant fun x => PadicInt.toZModPow k (f x)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  filter_upwards [((hf k).isOpen_fiber (PadicInt.toZModPow k (f x))).mem_nhds rfl] with y hy
  rw [dist_eq_norm]
  have hmem : f y - f x ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hy
  refine lt_of_le_of_lt ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr hmem) ?_
  rwa [zpow_neg, zpow_natCast, ← inv_pow]

variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {R : ℕ} {b : Fin R → V}

theorem cl_ab_cont (hb : IsFreeProPBasis p V R b) : Continuous (padicAbelianization hb) :=
  continuous_pi fun i => cl_cont_of_lc p _ fun k => padicAbelianization_lc hb k i

theorem cl_ab_inv (hb : IsFreeProPBasis p V R b) (v : V) : padicAbelianization hb v⁻¹ = -padicAbelianization hb v := by
  have h := padicAbelianization_mul hb v⁻¹ v
  rw [inv_mul_cancel, padicAbelianization_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem cl_ab_onto [IsTopologicalGroup F] [CompactSpace F] (hV : IsOpen (V : Set F))
    (hb : IsFreeProPBasis p V R b) (a : Fin R → ℤ_[p]) : ∃ v : V, padicAbelianization hb v = a := by
  have : CompactSpace V :=
    isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  let S : AddSubgroup (Fin R → ℤ_[p]) :=
    { carrier := Set.range (padicAbelianization hb)
      add_mem' := by
        rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
        exact ⟨v * w, padicAbelianization_mul hb v w⟩
      zero_mem' := ⟨1, padicAbelianization_one hb⟩
      neg_mem' := by
        rintro _ ⟨v, rfl⟩
        exact ⟨v⁻¹, cl_ab_inv p hb v⟩ }
  have hS : IsClosed (S : Set (Fin R → ℤ_[p])) := (isCompact_range (cl_ab_cont p hb)).isClosed
  have hsm : ∀ x ∈ S, ∀ c : ℤ_[p], c • x ∈ S := by
    intro x hx c
    refine PadicInt.denseRange_natCast.induction_on c
      (hS.preimage (continuous_id.smul continuous_const)) fun n => ?_
    show ((n : ℤ_[p]) • x) ∈ S
    rw [Nat.cast_smul_eq_nsmul]
    exact S.nsmul_mem hx n
  have hsingle : ∀ r, Pi.single r (a r) ∈ S := by
    intro r
    have h := hsm _ ⟨b r, rfl⟩ (a r)
    rw [padicAbelianization_gen] at h
    convert h using 1
    ext j
    by_cases hj : j = r
    · subst hj; simp
    · simp [hj]
  have : a ∈ S := by
    rw [← Finset.univ_sum_single a]
    exact S.sum_mem fun r _ => hsingle r
  exact this

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
