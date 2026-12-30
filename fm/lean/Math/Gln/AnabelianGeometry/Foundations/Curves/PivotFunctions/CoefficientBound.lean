import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PivotFunctions.Statement
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.EchelonForm
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.FiniteGeneration
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Subalgebra
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.Multiplicativity
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val)
namespace SmallPolarReductionRegular
theorem mem_of_val {K L : Type} [Field K] [Field L] [Algebra K L] (P : HPlace K L) {x : L} {c : K}
    (h : Val P x c) : x ∈ P.1 := by
  have h' : P.1.valuation (x - algebraMap K L c) < 1 := h
  have h1 : x - algebraMap K L c ∈ P.1 := (P.1.valuation_le_one_iff _).1 h'.le
  have h2 := add_mem h1 (P.2.1 c)
  rwa [sub_add_cancel] at h2
theorem sum_lt {l : ℕ} [Fact l.Prime] {g : ℤ → ℂ_[l]} {s : ℂ_[l]} (hs : HasSum g s) (hlt : ∀ i, ‖g i‖ < 1)
    (hfin : {i | (1 / 2 : ℝ) ≤ ‖g i‖}.Finite) : ‖s‖ < 1 := by
  have := (ul_padicComplex l).1
  obtain ⟨C, hC1, hC0, hCg⟩ : ∃ C : ℝ, C < 1 ∧ 0 ≤ C ∧ ∀ i, ‖g i‖ ≤ C := by
    rcases hfin.toFinset.eq_empty_or_nonempty with he | hne
    · refine ⟨1 / 2, by norm_num, by norm_num, fun i => ?_⟩
      by_contra h
      have hm : i ∈ hfin.toFinset := hfin.mem_toFinset.2 (not_le.1 h).le
      rw [he] at hm
      simp at hm
    · refine ⟨max (1 / 2) (hfin.toFinset.sup' hne (fun i => ‖g i‖)),
        max_lt (by norm_num) ((Finset.sup'_lt_iff hne).2 fun i _ => hlt i), le_max_of_le_left (by norm_num), fun i => ?_⟩
      by_cases h : (1 / 2 : ℝ) ≤ ‖g i‖
      · exact le_max_of_le_right (Finset.le_sup' (fun i => ‖g i‖) (hfin.mem_toFinset.2 h))
      · exact le_max_of_le_left (le_of_lt (not_le.1 h))
  rw [← hs.tsum_eq]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC0 hCg) hC1
theorem sum_le {l : ℕ} [Fact l.Prime] {g : ℤ → ℂ_[l]} {s : ℂ_[l]} (hs : HasSum g s) (hle : ∀ i, ‖g i‖ ≤ 1) :
    ‖s‖ ≤ 1 := by
  have := (ul_padicComplex l).1
  rw [← hs.tsum_eq]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one hle
end SmallPolarReductionRegular
theorem smallPolarReductionRegular_isAwayFromConstantTerms (h0 : L0) (h1 : M1) : SmallPolarReductionRegular := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X m a _ ha1 hbox w hw
  obtain ⟨j, rfl⟩ := (X.pl.2.2.1 w).1 hw
  have hch : M.ch (X.w j) = M.t⁻¹ := by unfold GaussModel.ch; rw [if_neg hw]
  have huI : ∀ m : ℕ, M.t⁻¹ ^ m ∈ IntegralOverChart b M.t⁻¹ := fun m => by
    have h : IsIntegral (Subring.closure (insert M.t⁻¹ (algebraMap Ω F '' (b.O : Set Ω)))) M.t⁻¹ := IntegralClosureSubalgebra.mem_u _
    exact h.pow m
  have hreg : ∀ m : ℕ, ∀ P, M.PlaceReducesTo₂ P (X.w j) → M.t⁻¹ ^ m ∈ P.1 := fun m P hP => by
    obtain ⟨c, hv, -⟩ := hP _ (by rw [hch]; exact huI m)
    exact SmallPolarReductionRegular.mem_of_val P hv
  have hNm : ∀ m : ℕ, M.IsIntegralOnAllComponents (M.t⁻¹ ^ m) := fun m => (((h1 l Ω κ F b M M.t⁻¹ (Or.inr rfl)).1 _).1 (huI m)).1
  have hz : ∀ (m : ℕ) (i : ℤ), i < 0 → X.e (M.t⁻¹ ^ m) j i = 0 := fun m i hi =>
    ((X.xp.2 _).2.2 j).2.1.1 (hreg m) i hi
  have hle : ∀ (m : ℕ) (i : ℤ), ‖X.e (M.t⁻¹ ^ m) j i‖ ≤ 1 := fun m i => ((X.xp.2 _).2.2 j).1.1 (hNm m _) i
  have hord : ∀ i : ℤ, i < (DiscOrderInverseParameter X j : ℤ) → ‖X.e M.t⁻¹ j i‖ < 1 := by
    intro i hi
    by_cases hi0 : i < 0
    · have := hz 1 i hi0; rw [pow_one] at this; rw [this, norm_zero]; exact one_pos
    · have hle1 := hle 1 i
      rw [pow_one] at hle1
      refine lt_of_le_of_ne hle1 fun heq => ?_
      have hn : i.toNat < DiscOrderInverseParameter X j := by omega
      apply Nat.notMem_of_lt_sInf hn
      show ‖X.e M.t⁻¹ j (i.toNat : ℤ)‖ = 1
      rw [Int.toNat_of_nonneg (not_lt.1 hi0)]; exact heq
  have hpow : ∀ m : ℕ, ∀ i : ℤ, i < ((m * DiscOrderInverseParameter X j : ℕ) : ℤ) → ‖X.e (M.t⁻¹ ^ m) j i‖ < 1 := by
    intro m
    induction m with
    | zero =>
      intro i hi
      rw [hz 0 i (by simpa using hi), norm_zero]; exact one_pos
    | succ m ih =>
      intro i hi
      have hs := hasSum_expansion_mul h0 (ul_padicComplex l) X M.t⁻¹ (M.t⁻¹ ^ m) j i
      rw [← pow_succ'] at hs
      have hu1 := hz 1; simp only [pow_one] at hu1
      have hul := hle 1; simp only [pow_one] at hul
      refine SmallPolarReductionRegular.sum_lt hs (fun q => ?_) ((Set.finite_Icc 0 i).subset fun q hq => ?_)
      · rw [norm_mul]
        by_cases hq0 : q < 0
        · rw [hu1 q hq0, norm_zero, zero_mul]; exact one_pos
        by_cases hq1 : i - q < 0
        · rw [hz m _ hq1, norm_zero, mul_zero]; exact one_pos
        by_cases hq2 : q < (DiscOrderInverseParameter X j : ℤ)
        · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hord q hq2) (hle m _)
        · refine mul_lt_one_of_nonneg_of_lt_one_right (hul q) (norm_nonneg _) (ih _ ?_)
          push_cast at hi ⊢
          nlinarith
      · simp only [Set.mem_setOf_eq] at hq
        simp only [Set.mem_Icc]
        by_contra hc
        rcases not_and_or.1 hc with hc | hc
        · rw [hu1 q (by omega), zero_mul, norm_zero] at hq; norm_num at hq
        · rw [hz m (i - q) (by omega), mul_zero, norm_zero] at hq; norm_num at hq
  have hx := fun n => hasSum_expansion_mul h0 (ul_padicComplex l) X (M.t⁻¹ ^ m) a j n
  have hxle : ∀ n, ‖X.e (M.t⁻¹ ^ m * a) j n‖ ≤ 1 := fun n =>
    SmallPolarReductionRegular.sum_le (hx n) fun i => by rw [norm_mul]; exact mul_le_one₀ (hle m i) (norm_nonneg _) (ha1 j _)
  have hxV : M.t⁻¹ ^ m * a ∈ M.V (X.w j).1 := ((X.xp.2 _).2.2 j).1.2 hxle
  have hT := (echelonSpanning_dec h0 X a).2 j
  have hN : ∃ N : ℤ, ∀ i ≤ N, ‖X.e a j i‖ < 1 / 2 := by
    have := hT.eventually (Metric.ball_mem_nhds (0 : ℂ_[l]) (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨N, hN⟩ := Filter.eventually_atBot.1 this
    exact ⟨N, fun i hi => by simpa using hN i hi⟩
  obtain ⟨N, hN⟩ := hN
  have polarization_condition : ∀ n : ℤ, n < 0 → ‖X.e (M.t⁻¹ ^ m * a) j n‖ < 1 := by
    intro n hn
    refine SmallPolarReductionRegular.sum_lt (hx n) (fun i => ?_) ((Set.finite_Icc 0 (n - N)).subset fun i hi => ?_)
    · rw [norm_mul]
      by_cases hi0 : i < 0
      · rw [hz m i hi0, norm_zero, zero_mul]; exact one_pos
      by_cases hi1 : i < ((m * DiscOrderInverseParameter X j : ℕ) : ℤ)
      · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hpow m i hi1) (ha1 j _)
      · refine mul_lt_one_of_nonneg_of_lt_one_right (hle m i) (norm_nonneg _) ?_
        have hb := hbox (j, (i - n - 1).toNat) (by push_cast at hi1; simp only; omega)
        have hidx : -(((i - n - 1).toNat : ℤ) + 1) = n - i := by omega
        unfold po at hb
        simp only at hb
        rwa [hidx] at hb
    · simp only [Set.mem_setOf_eq] at hi
      simp only [Set.mem_Icc]
      by_contra hc
      rcases not_and_or.1 hc with hc | hc
      · rw [hz m i (by omega), zero_mul, norm_zero] at hi; norm_num at hi
      · have h2 := hN (n - i) (by omega)
        rw [norm_mul] at hi
        have h3 : ‖X.e (M.t⁻¹ ^ m) j i‖ * ‖X.e a j (n - i)‖ < 1 / 2 :=
          lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hle m i)) h2
        linarith
  obtain ⟨k', hk'⟩ := echelonSpanning_alg X (M.t⁻¹ ^ m * a)
  obtain ⟨c, hc, -⟩ := hk' j 0
  have hcO : c ∈ b.O := IntegralClosureFiniteness.mem_O_of_norm (by rw [hc]; exact hxle 0)
  have hval := (((X.xp.2 _).2.2 j).2.2 hxV ⟨c, hcO⟩).2 ⟨by
    show ‖X.e (M.t⁻¹ ^ m * a) j 0 - b.j c‖ < 1
    rw [hc, sub_self, norm_zero]; exact one_pos, polarization_condition⟩
  exact SmallPolarReductionRegular.mem_of_val _ hval
end PadicSections.G.LocalCurveModels
