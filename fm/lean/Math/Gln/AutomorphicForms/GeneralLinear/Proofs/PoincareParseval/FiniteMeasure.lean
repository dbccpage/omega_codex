import Gln.AutomorphicForms.GeneralLinear.Proofs.PoincareParseval.CongruenceSubgroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareUnipotentFiniteMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.Proofs₂.PoincareParseval_cut

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem fin_rat (B : St_base) {K : Set (G k n)} (hK : IsCompact K) : {γ : GL (Fin n) k | rat γ ∈ K}.Finite := by
  have hC : IsCompact (⋃ a, ⋃ b, (fun g : G k n => g.val a b) '' K) :=
    isCompact_iUnion fun a => isCompact_iUnion fun b => hK.image (Units.continuous_val.matrix_elem a b)
  have hF := (B.sa k).2.2.2.2.2 _ hC
  have := Set.Finite.pi' (fun _ : Fin n => Set.Finite.pi' fun _ : Fin n => hF)
  refine Set.Finite.of_finite_image (f := fun γ : GL (Fin n) k => (fun a b => γ.val a b)) (this.subset ?_) (fun a _ b _ h => Units.ext h)
  rintro _ ⟨γ, hγ, rfl⟩ a b
  exact Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨b, _, hγ, rfl⟩⟩

theorem main : ConverseTheoremPreliminaries.St_base → ReductionTheory.St_mod → PoincareParseval.UnipotentQuotientFiniteMeasure := by
  intro B hmod k _ _ _ n Ω hΩ
  have M := B.mat (Ad k) n
  constructor
  · obtain ⟨hm, hf⟩ := (hmod k n).2 2
    change MeasurableSet (UnipotentSaturation₂ (BoundedEntriesSet₂ 2 : Set (G k n))) at hm
    change qm k n 0 (UnipotentSaturation₂ (BoundedEntriesSet₂ 2 : Set (G k n))) < ⊤ at hf
    obtain ⟨T, -, hT⟩ := hΩ.elim_nhds_subcover (fun x => (fun g => g * x⁻¹) ⁻¹' BoundedEntriesSet₂ 2) fun x _ => by
      have := (continuous_mul_const x⁻¹).tendsto x
      rw [mul_inv_cancel] at this
      exact this (B.om k n).nhd
    have h1 : UnipotentSaturation₂ Ω ⊆ ⋃ x ∈ T, (fun g => g * x⁻¹) ⁻¹' UnipotentSaturation₂ (BoundedEntriesSet₂ 2) := by
      rintro g ⟨y, hy, h⟩
      obtain ⟨x, hx, h'⟩ := Set.mem_iUnion₂.1 (hT h)
      exact Set.mem_iUnion₂.2 ⟨x, hx, y, hy, by rw [← mul_assoc]; exact h'⟩
    refine (measure_mono h1).trans_lt (measure_biUnion_lt_top T.finite_toSet fun x _ => ?_)
    have := (B.right k n 0 ((UnipotentSaturation₂ (BoundedEntriesSet₂ 2)).indicator 1) (measurable_one.indicator hm) (fun γ g hγ => by
      simp only [Set.indicator, unipotent_mul_mem_unipotentSaturation_iff M _ (uni_rat (((B.mat k n).z0 _).1.2 hγ)), Pi.one_apply])).1 x⁻¹
    rw [lintegral_indicator_one hm] at this
    rw [← lintegral_indicator_one (hm.preimage (measurable_mul_const _))]
    exact lt_of_eq_of_lt this hf
  · have hc : IsCompact ((fun p : G k n × G k n => p.1 * p.2⁻¹) '' (Ω ×ˢ Ω)) := (hΩ.prod hΩ).image (by fun_prop)
    have hF := fin_rat B hc
    refine ⟨hF.toFinset.card, ENNReal.natCast_lt_top _, fun F hm hF0 => ?_⟩
    have mΩ : MeasurableSet Ω := hΩ.isClosed.measurableSet
    rw [← lintegral_indicator mΩ, (B.qm k n 0).2.2.1 _ (hm.indicator mΩ), ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    refine le_trans (lintegral_mono fun g => ?_) (lintegral_indicator_le _ _)
    by_cases h : ∃ γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, rat γ.1 * g ∈ Ω
    · obtain ⟨γ₀, h0⟩ := h
      rw [Set.indicator_of_mem (show g ∈ UnipotentSaturation₂ Ω from ⟨_, uni_rat (((B.mat k n).z0 _).1.2 γ₀.2), h0⟩)]
      have inj : Function.Injective fun γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ} => γ.1 * γ₀.1⁻¹ := fun a b h => Subtype.ext (mul_right_cancel h)
      calc _ ≤ ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, (fun δ => if δ ∈ hF.toFinset then F g else 0) (γ.1 * γ₀.1⁻¹) := by
            refine ENNReal.tsum_le_tsum fun γ => ?_
            by_cases h1 : rat γ.1 * g ∈ Ω
            · rw [Set.indicator_of_mem h1, hF0 _ _ γ.2]
              simp only
              rw [if_pos]
              rw [Set.Finite.mem_toFinset]
              exact ⟨(_, _), ⟨h1, h0⟩, by simp only [map_mul, map_inv]; group⟩
            · rw [Set.indicator_of_notMem h1]; exact zero_le
        _ ≤ ∑' δ, (fun δ => if δ ∈ hF.toFinset then F g else 0) δ := ENNReal.tsum_comp_le_tsum_of_injective inj (fun δ => if δ ∈ hF.toFinset then F g else 0)
        _ = _ := by
            rw [tsum_eq_sum (s := hF.toFinset) fun δ h => if_neg h, Finset.sum_congr rfl fun δ h => if_pos h]
            simp
    · rw [not_exists] at h
      simp [h]

end GeneralLinearForms.Proofs₂.PoincareUnipotentFiniteMeasure
