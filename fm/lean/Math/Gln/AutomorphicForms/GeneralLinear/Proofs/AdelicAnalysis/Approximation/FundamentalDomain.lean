import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.ChineseRemainder

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicStrongApproximation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {k : Type} [Field k] [NumberField k]

theorem integralAdele_add_of_integralAdele (hb : GeneralLinearForms.AdelicAnalysis.AdeleComponentProperties k) {x y : Ad k} (hx : IsIntegralAdele₂ x) (hy : IsIntegralAdele₂ y) : IsIntegralAdele₂ (x + y) := fun v => by
  rw [map_add]; exact ((hb.nrm v _).2.2 _).2.trans (max_le (hx v) (hy v))

theorem integralAdele_neg_of_integralAdele {x : Ad k} (hx : IsIntegralAdele₂ x) : IsIntegralAdele₂ (-x) := fun v => by rw [map_neg, norm_neg]; exact hx v

theorem mem_span_int (o : 𝓞 k) :
    mixedEmbedding k (o : k) ∈ Submodule.span ℤ (Set.range (mixedEmbedding.latticeBasis k)) :=
  (mixedEmbedding.mem_span_latticeBasis k).mpr (LinearMap.mem_range.mpr ⟨o, rfl⟩)

theorem eq_of_both (hb : GeneralLinearForms.AdelicAnalysis.AdeleComponentProperties k) {ξ ξ' : k} {x : Ad k} (h : algebraMap k (Ad k) ξ + x ∈ D0 k)
    (h' : algebraMap k (Ad k) ξ' + x ∈ D0 k) : ξ = ξ' := by
  have hd : algebraMap k (Ad k) (ξ - ξ') = (algebraMap k (Ad k) ξ + x) + -(algebraMap k (Ad k) ξ' + x) := by
    rw [map_sub]; ring
  have hI : IsIntegralAdele₂ (algebraMap k (Ad k) (ξ - ξ')) := by rw [hd]; exact integralAdele_add_of_integralAdele hb h.2 (integralAdele_neg_of_integralAdele h'.2)
  obtain ⟨o, ho⟩ := (hb.alg (ξ - ξ')).2.2.mp hI
  set p' := pinf (algebraMap k (Ad k) ξ' + x)
  let w1 : Submodule.span ℤ (Set.range (mixedEmbedding.latticeBasis k)) := ⟨mixedEmbedding k (o : k), mem_span_int o⟩
  have hw1 : w1 +ᵥ p' ∈ ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis k) := by
    rw [Submodule.vadd_def, vadd_eq_add]
    have : pinf (algebraMap k (Ad k) ξ + x) = mixedEmbedding k (o : k) + p' := by
      rw [ho, ← (hb.alg (ξ - ξ')).1, ← map_add]; congr 1; rw [map_sub]; ring
    rw [← this]; exact h.1
  have hw0 : (0 : Submodule.span ℤ (Set.range (mixedEmbedding.latticeBasis k))) +ᵥ p' ∈
      ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis k) := by rw [zero_vadd]; exact h'.1
  have h10 := (ZSpan.exist_unique_vadd_mem_fundamentalDomain (mixedEmbedding.latticeBasis k) p').unique hw1 hw0
  have hm : mixedEmbedding k (o : k) = mixedEmbedding k 0 := by
    rw [map_zero]; exact congrArg Subtype.val h10
  have := mixedEmbedding_injective k hm
  rw [ho] at this; exact sub_eq_zero.mp this

theorem uniq (hb : GeneralLinearForms.AdelicAnalysis.AdeleComponentProperties k) (x : Ad k) : ∃! ξ : k, algebraMap k (Ad k) ξ + x ∈ D0 k := by
  obtain ⟨ξ0, h0⟩ := exists_rational_add_integralAdele hb x
  set p := pinf (algebraMap k (Ad k) ξ0 + x)
  obtain ⟨w, hw, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain (mixedEmbedding.latticeBasis k) p
  have hwl : (w : EE k) ∈ mixedEmbedding.integerLattice k := (mixedEmbedding.mem_span_latticeBasis k).mp w.2
  obtain ⟨o, ho⟩ := LinearMap.mem_range.mp hwl
  have ho' : mixedEmbedding k (o : k) = w := ho
  have hmem : algebraMap k (Ad k) ((o : k) + ξ0) + x ∈ D0 k := by
    have he : algebraMap k (Ad k) ((o : k) + ξ0) + x = algebraMap k (Ad k) (o : k) + (algebraMap k (Ad k) ξ0 + x) := by
      rw [map_add]; ring
    refine ⟨?_, ?_⟩
    · rw [he, map_add, (hb.alg _).1, ho']
      rw [Submodule.vadd_def, vadd_eq_add] at hw; exact hw
    · rw [he]; exact integralAdele_add_of_integralAdele hb ((hb.alg _).2.2.mpr ⟨o, rfl⟩) h0
  exact ⟨(o : k) + ξ0, hmem, fun ξ' h' => eq_of_both hb h' hmem⟩

theorem meas (hb : GeneralLinearForms.AdelicAnalysis.AdeleComponentProperties k) : MeasurableSet (D0 k) := by
  have : D0 k = pinf ⁻¹' ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis k) ∩ {x | IsIntegralAdele₂ x} := rfl
  rw [this]
  exact (hb.cont.1.measurable (ZSpan.fundamentalDomain_measurableSet _)).inter hb.opn.isOpen.measurableSet

theorem bdd : ∃ R, D0 k ⊆ box R := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (ZSpan.fundamentalDomain_isBounded (mixedEmbedding.latticeBasis k))
  exact ⟨C, fun x hx => ⟨hC _ hx.1, hx.2⟩⟩

theorem interior_D0_nonempty (hb : GeneralLinearForms.AdelicAnalysis.AdeleComponentProperties k) : (interior (D0 k)).Nonempty := by
  set b := mixedEmbedding.latticeBasis k
  set U := b.equivFunL ⁻¹' Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1) with hUd
  have hU : IsOpen U := (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage b.equivFunL.continuous
  have hUF : U ⊆ ZSpan.fundamentalDomain b := fun y hy => (ZSpan.mem_fundamentalDomain b).mpr fun i =>
    Set.Ioo_subset_Ico_self (by simpa using hy i (Set.mem_univ i))
  set p := b.equivFunL.symm (fun _ => (1 / 2 : ℝ))
  have hp : p ∈ U := by
    intro i _; simp only [p, ContinuousLinearEquiv.apply_symm_apply]; norm_num
  set W := pinf ⁻¹' U ∩ {x : Ad k | IsIntegralAdele₂ x}
  have hWo : IsOpen W := (hU.preimage hb.cont.1).inter hb.opn.isOpen
  have hWD : W ⊆ D0 k := fun y hy => ⟨hUF hy.1, hy.2⟩
  have hm : infiniteInclusion p ∈ W := ⟨by show pinf (infiniteInclusion p) ∈ U; rw [(hb.infiniteEmbeddingComponents p).1]; exact hp,
    fun v => by rw [(hb.infiniteEmbeddingComponents p).2 v, norm_zero]; exact zero_le_one⟩
  exact ⟨infiniteInclusion p, interior_maximal hWD hWo hm⟩

end GeneralLinearForms.Proofs₂.AdelicStrongApproximation
