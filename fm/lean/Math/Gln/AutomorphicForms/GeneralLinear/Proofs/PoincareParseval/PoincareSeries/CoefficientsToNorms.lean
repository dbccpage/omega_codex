import Gln.AutomorphicForms.GeneralLinear.Proofs.PoincareParseval.PoincareSeries.Unfolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.ZonalFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParsevalPoincareSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.Proofs₂.PoincareParseval_cut GeneralLinearForms.Proofs₂.CentralAverage

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem idx (B : St_base) (hμ : LocalSphericalIntegrals.LocalHaarMeasureProperties) (u : Pl k) {t : u.adicCompletion k} (ht : t ≠ 0) : ∃ c r : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ f : G k m → ℝ≥0∞, Measurable f → IsInvariantRationalUnipotentFromRow 0 f →
    (∀ κ ∈ KO u m, ∀ g, f (g * finitePlaceEmbedding u κ) = f g) → (∀ g, f g ≠ 0 → NK u g) →
    c * ∫⁻ g, f g ∂qm k m 0 = r * ∫⁻ g, f g * (if gv u g ∈ UnipotentSaturation₂ (LocalZetaFunction.PrincipalCongruenceSubgroup₉ u m t) then 1 else 0) ∂qm k m 0 := by
  have := (hμ k u).1
  have : CompactSpace (KO u m) := isCompact_iff_compactSpace.1 (GeneralLinearForms.Proofs₂.ZonalSphericalFunction.isCompact_integralGL₈ (B.cmp k m) u)
  let H : Subgroup (KO u m) := (PrincipalCongruenceSubgroup₁₀ B u m t).subgroupOf (KO u m)
  have ho : IsOpen (H : Set (KO u m)) :=
    (Subgroup.isOpen_of_mem_nhds (PrincipalCongruenceSubgroup₁₀ B u m t) (GeneralLinearForms.Proofs₂.BigCellSupportInduction.kl_nhd (B.bas k) t ht)).preimage continuous_subtype_val
  have : Finite (KO u m ⧸ H) := Subgroup.quotient_finite_of_isOpen H ho
  have := Fintype.ofFinite (KO u m ⧸ H)
  let χ : GL (Fin m) (u.adicCompletion k) → ℝ≥0∞ := fun x => if x ∈ UnipotentSaturation₂ (LocalZetaFunction.PrincipalCongruenceSubgroup₉ u m t) then 1 else 0
  have χr : ∀ (x : GL (Fin m) (u.adicCompletion k)) (h : H), χ (x * h.1.1) = χ x := fun x h => by simp only [χ, mul_congruence_mem_unipotentSaturation_iff B (show h.1.1 ∈ LocalZetaFunction.PrincipalCongruenceSubgroup₉ u m t from h.2)]
  have mχ : Measurable fun g : G k m => χ (gv u g) := ((chi_lc B u ht).comp fun p : Prop => if p then (1 : ℝ≥0∞) else 0).continuous.measurable
  refine ⟨∑ q : KO u m ⧸ H, χ q.out.1, Fintype.card (KO u m ⧸ H), ?_, ?_, fun f mf fi fk fs => ?_⟩
  · refine fun h0 => ?_
    have h1 := Finset.sum_eq_zero_iff.1 h0 (QuotientGroup.mk 1) (Finset.mem_univ _)
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H 1
    rw [e, Subgroup.coe_mul, χr] at h1
    have : ((1 : KO u m) : GL (Fin m) (u.adicCompletion k)) ∈ UnipotentSaturation₂ (LocalZetaFunction.PrincipalCongruenceSubgroup₉ u m t) := ⟨1, uni_one, by rw [one_mul]; exact (PrincipalCongruenceSubgroup₁₀ B u m t).one_mem⟩
    simp only [χ, if_pos this] at h1
    exact one_ne_zero h1
  · exact ENNReal.sum_ne_top.2 fun q _ => by simp only [χ]; split_ifs <;> simp
  · have s1 : ∀ κ : KO u m, ∑ q : KO u m ⧸ H, χ (κ.1 * q.out.1) = ∑ q : KO u m ⧸ H, χ q.out.1 := fun κ => by
      rw [← Equiv.sum_comp (MulAction.toPerm κ) fun q : KO u m ⧸ H => χ q.out.1]
      refine Finset.sum_congr rfl fun q _ => ?_
      obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H (κ * q.out)
      have : (MulAction.toPerm κ) q = QuotientGroup.mk (κ * q.out) := (MulAction.Quotient.mk_smul_out H κ q).symm
      rw [this, e, Subgroup.coe_mul, χr, Subgroup.coe_mul]
    have s2 : ∀ g, (∑ q : KO u m ⧸ H, χ q.out.1) * f g = ∑ q : KO u m ⧸ H, f (g * finitePlaceEmbedding u q.out.1) * χ (gv u (g * finitePlaceEmbedding u q.out.1)) := fun g => by
      simp only [fun q : KO u m ⧸ H => fk _ q.out.2 g]
      by_cases h0 : f g = 0
      · simp [h0]
      obtain ⟨y, hy, hk⟩ := fs g h0
      rw [← Finset.mul_sum, mul_comm, ← s1 ⟨_, hk⟩]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [χ, map_mul, ((B.cmp k m).jF u _).2.1, mul_assoc, unipotent_mul_mem_unipotentSaturation_iff (B.mat _ m) _ hy]
    rw [← lintegral_const_mul _ mf]
    simp only [s2]
    rw [lintegral_finsetSum (f := fun (q : KO u m ⧸ H) g => f (g * finitePlaceEmbedding u q.out.1) * χ (gv u (g * finitePlaceEmbedding u q.out.1))) _ fun q _ => (mf.mul mχ).comp (measurable_mul_const _)]
    rw [Finset.sum_congr rfl fun q _ => (B.right k m 0 (fun g => f g * χ (gv u g)) (mf.mul mχ) (fun γ g hγ => by
      simp only [fi γ g hγ, χ, map_mul, unipotent_mul_mem_unipotentSaturation_iff (B.mat _ m) _ (unipotent_localComponent₆ u (uni_rat (((B.mat k m).z0 _).1.2 hγ)))])).1 _]
    simp [χ]

theorem lintegral_norm_le_of_coeff_le {ι : Type} [Fintype ι] {N₀ : ℝ → ℝ≥0∞} {N : ι → ℝ → ℝ≥0∞} {c₀ : ℕ → ℕ → ℝ → ℝ≥0∞} {c : ι → ℕ → ℕ → ℝ → ℝ≥0∞} {ω₀ : ℝ → ℝ≥0∞} {ω : ι → ℝ → ℝ≥0∞}
    (m0 : ∀ n j, Measurable (c₀ n j)) (m1 : ∀ i n j, Measurable (c i n j)) (w0 : Measurable ω₀) (w1 : ∀ i, Measurable (ω i))
    (h0 : ∀ x, N₀ x ≤ liminf (fun n => ∑' j, c₀ n j x) atTop) (h1 : ∀ i n x, ∑' j, c i n j x ≤ N i x)
    (h : ∀ n j, ∫⁻ x, c₀ n j x * ω₀ x ≤ ∑ i, ∫⁻ x, c i n j x * ω i x) : ∫⁻ x, N₀ x * ω₀ x ≤ ∑ i, ∫⁻ x, N i x * ω i x := by
  calc _ ≤ ∫⁻ x, liminf (fun n => (∑' j, c₀ n j x) * ω₀ x) atTop := by
        refine lintegral_mono fun x => ?_
        have := ENNReal.le_liminf_mul (f := atTop) (u := fun n => ∑' j, c₀ n j x) (v := fun _ : ℕ => ω₀ x)
        rw [liminf_const] at this
        exact (mul_le_mul_left (h0 x) _).trans this
    _ ≤ liminf (fun n => ∫⁻ x, (∑' j, c₀ n j x) * ω₀ x) atTop := lintegral_liminf_le fun n => (Measurable.ennreal_tsum (m0 n)).mul w0
    _ ≤ _ := by
        refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
        simp only [← ENNReal.tsum_mul_right]
        rw [lintegral_tsum (f := fun j x => c₀ n j x * ω₀ x) fun j => ((m0 n j).mul w0).aemeasurable]
        refine (ENNReal.tsum_le_tsum (h n)).trans ?_
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← lintegral_tsum (f := fun j x => c i n j x * ω i x) fun j => ((m1 i n j).mul (w1 i)).aemeasurable]
        refine lintegral_mono fun x => ?_
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_left (h1 i n x) _

end GeneralLinearForms.Proofs₂.ParsevalPoincareSeries
