import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.FiniteExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscExponentialNonPower

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def seriesCoeffMap {S : W4Base p Cp G} (σ : Cp → Cp) (f : S.PS) : S.PS := fun I => σ (coeff I f)

def isIsometricEmbeddingOver (F0 F : Subfield Cp) (σ : Cp → Cp) : Prop :=
  (∀ c ∈ F, ∀ d ∈ F, σ (c + d) = σ c + σ d ∧ σ (c * d) = σ c * σ d) ∧
    (∀ c ∈ F0, σ c = c) ∧ ∀ c ∈ F, ‖σ c‖ = ‖c‖

def hasTraceDualEmbeddings (F0 F : Subfield Cp) : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (e e' : ι → Cp) (σ : κ → Cp → Cp),
    (∀ i, e' i ∈ F) ∧ (∀ k, isIsometricEmbeddingOver F0 F (σ k)) ∧
    (∀ c ∈ F, c = ∑ i, (∑ k, σ k (c * e' i)) * e i) ∧
    ∀ c ∈ F, ∀ i, ∑ k, σ k (c * e' i) ∈ F0

def embeddingActsOnSpectralNorm (S : W4Base p Cp G) (F0 F : Subfield Cp) : Prop :=
  ∀ σ : Cp → Cp, isIsometricEmbeddingOver F0 F σ → ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
      (∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra F) →
      (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) →
      S.snorm (∑ b ∈ s, S.mono b (seriesCoeffMap σ (f b))) ≤ S.snorm (∑ b ∈ s, S.mono b (f b))

theorem mono_finset_sum (S : W4Base p Cp G) {κ : Type} (t : Finset κ) (a : padicRationalSpace p S.h)
    (h : κ → S.PS) : S.mono a (∑ k ∈ t, h k) = ∑ k ∈ t, S.mono a (h k) := by
  unfold W4Base.mono
  rw [← map_sum]
  congr 1
  exact map_sum (AddMonoidAlgebra.singleAddHom a) h t


theorem mono_mul_mono_eq_mono_add (S : W4Base p Cp G) (a b : padicRationalSpace p S.h) (u v : S.PS) :
    S.mono a u * S.mono b v = S.mono (a + b) (u * v) := by
  unfold W4Base.mono
  rw [← map_mul, AddMonoidAlgebra.single_mul_single]

theorem snorm_sum_le_of_mem_levelAlgebra (S : W4Base p Cp G) {κ : Type} (n : ℕ) (t : Finset κ) (y : κ → S.Ainf)
    (hy : ∀ k, y k ∈ S.A n ⊤) {B : ℝ} (hB : 0 ≤ B) (h : ∀ k, S.snorm (y k) ≤ B) :
    S.snorm (∑ k ∈ t, y k) ≤ B := by
  classical
  suffices H : (∑ k ∈ t, y k) ∈ S.A n ⊤ ∧ S.snorm (∑ k ∈ t, y k) ≤ B from H.2
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨zero_mem _, ?_⟩
    rw [Finset.sum_empty]
    have := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_C_mul S 0 (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.hasRep_zero S)
    rw [norm_zero, zero_mul, mul_zero] at this
    rw [this]; exact hB
  | insert j t hj ih =>
    rw [Finset.sum_insert hj]
    exact ⟨add_mem (hy j) ih.1, (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_add S (hy j) ih.1).trans
      (max_le (h j) ih.2)⟩

theorem spectralCoordBound_of (S : W4Base p Cp G) (F0 F : Subfield Cp) (hemb : hasTraceDualEmbeddings F0 F)
    (hact : embeddingActsOnSpectralNorm S F0 F) : spectralCoordBound S F0 F := by
  obtain ⟨ι, κ, hι, hκ, e, e', σ, he'F, hσ, hdec, hF0⟩ := hemb
  refine ⟨ι, hι, e, ∑ i, ‖e' i‖, fun n hT s f hf hd => ?_⟩
  have hfF : ∀ a ∈ s, ∀ I, coeff I (f a) ∈ F := fun a ha => (Subring.mem_inf.1 (hf a ha).2).2
  have hfR : ∀ a ∈ s, MvPowerSeries.IsRestricted S.rad (f a) := fun a ha =>
    (Subring.mem_inf.1 (hf a ha).2).1
  let g : ι → padicRationalSpace p S.h → S.PS := fun i a => fun I => ∑ k, σ k (coeff I (f a) * e' i)
  have hcg : ∀ i a I, coeff I (g i a) = ∑ k, σ k (coeff I (f a) * e' i) := fun _ _ _ => rfl
  have hnorm : ∀ i, ∀ a ∈ s, ∀ I, ‖coeff I (g i a)‖ ≤ ‖coeff I (f a)‖ * ‖e' i‖ := by
    intro i a ha I
    rw [hcg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun k _ => ?_
    rw [(hσ k).2.2 _ (mul_mem (hfF a ha I) (he'F i)), norm_mul]
  refine ⟨g, fun i a ha => ?_, fun a ha => ?_, fun i => ?_⟩
  · refine Subring.mem_inf.2 ⟨?_, fun I => ?_⟩
    · show MvPowerSeries.IsRestricted S.rad (g i a)
      have h2 := (hfR a ha).const_mul ‖e' i‖
      rw [mul_zero] at h2
      refine squeeze_zero_norm (fun I => ?_) h2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradius_prod_pow_pos₂ (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos S) I).le)]
      calc ‖coeff I (g i a)‖ * I.prod (S.rad · ^ ·) ≤ ‖coeff I (f a)‖ * ‖e' i‖ * I.prod (S.rad · ^ ·) :=
            mul_le_mul_of_nonneg_right (hnorm i a ha I)
              (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradius_prod_pow_pos₂ (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos S) I).le
        _ = ‖e' i‖ * (‖coeff I (f a)‖ * I.prod (S.rad · ^ ·)) := by ring
    · rw [hcg]; exact hF0 _ (hfF a ha I) i
  · ext I
    rw [map_sum]
    simp only [MvPowerSeries.coeff_C_mul, hcg]
    conv_lhs => rw [hdec _ (hfF a ha I)]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · set x := ∑ b ∈ s, S.mono b (f b)
    have hx : x ∈ S.A n ⊤ := sum_mem fun b hb => Subring.subset_closure
      ⟨b, (hf b hb).1, f b, AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_OP_top S (hf b hb).2, rfl⟩
    have hCe : (C (e' i) : S.PS) ∈ S.PolydiscTateAlgebra F := by
      refine Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C _ _, fun I => ?_⟩
      show coeff I (C (e' i) : S.PS) ∈ F
      rw [MvPowerSeries.coeff_C]; split_ifs
      · exact he'F i
      · exact zero_mem F
    have hf' : ∀ b ∈ s, b ∈ S.lat n ∧ f b * C (e' i) ∈ S.PolydiscTateAlgebra F := fun b hb =>
      ⟨(hf b hb).1, mul_mem (hf b hb).2 hCe⟩
    have hg : ∀ b, g i b = ∑ k, seriesCoeffMap (σ k) (f b * C (e' i)) := by
      intro b; ext I
      rw [hcg, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      show σ k (coeff I (f b) * e' i) = σ k (coeff I (f b * C (e' i)))
      rw [MvPowerSeries.coeff_mul_C]
    have hsum : ∑ b ∈ s, S.mono b (g i b) =
        ∑ k, ∑ b ∈ s, S.mono b (seriesCoeffMap (σ k) (f b * C (e' i))) := by
      simp_rw [hg, mono_finset_sum]
      exact Finset.sum_comm
    have hmono_e : ∑ b ∈ s, S.mono b (f b * C (e' i)) = S.mono 0 (C (e' i)) * x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mono_mul_mono_eq_mono_add, zero_add, mul_comm]
    have hx0 : 0 ≤ S.snorm x := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_nonneg₂ S _
    rw [hsum]
    refine snorm_sum_le_of_mem_levelAlgebra S n Finset.univ _ (fun k => ?_)
      (mul_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _) hx0) (fun k => ?_)
    · refine sum_mem fun b hb => Subring.subset_closure ⟨b, (hf b hb).1, _, ?_, rfl⟩
      refine Subring.mem_inf.2 ⟨?_, fun _ => Subfield.mem_top _⟩
      show MvPowerSeries.IsRestricted S.rad (seriesCoeffMap (σ k) (f b * C (e' i)))
      have hR := (Subring.mem_inf.1 (hf' b hb).2).1
      have hFm := (Subring.mem_inf.1 (hf' b hb).2).2
      unfold MvPowerSeries.IsRestricted at hR ⊢
      exact hR.congr fun I => by
        show ‖coeff I (f b * C (e' i))‖ * _ = ‖σ k (coeff I (f b * C (e' i)))‖ * _
        rw [(hσ k).2.2 _ (hFm I)]
    · calc S.snorm (∑ b ∈ s, S.mono b (seriesCoeffMap (σ k) (f b * C (e' i))))
          ≤ S.snorm (∑ b ∈ s, S.mono b (f b * C (e' i))) := hact (σ k) (hσ k) n hT s _ hf' hd
        _ = ‖e' i‖ * S.snorm x := by
          rw [hmono_e]; exact AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_C_mul S _
            (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.hasRep_of_mem S hx)
        _ ≤ (∑ i, ‖e' i‖) * S.snorm x := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun i => ‖e' i‖) (fun i _ => norm_nonneg _)
              (Finset.mem_univ i)) hx0

theorem stepFin_of2 (S : W4Base p Cp G)
    (Hemb : ∀ F0 F : Subfield Cp, IsClosed (F0 : Set Cp) → S.C ≤ F0 → (∀ j, S.ta j ∈ F0) →
      IsClosed (F : Set Cp) → S.F' ≤ F → F0 ≤ F → isFinitelySpannedOver F0 F → hasTraceDualEmbeddings F0 F)
    (Hact : ∀ F0 F : Subfield Cp, IsClosed (F0 : Set Cp) → S.C ≤ F0 → (∀ j, S.ta j ∈ F0) →
      IsClosed (F : Set Cp) → S.F' ≤ F → F0 ≤ F → embeddingActsOnSpectralNorm S F0 F) :
    componentBoundFiniteExtension S :=
  stepFin_of S fun F0 F h1 h2 h3 h4 h5 h6 h7 =>
    spectralCoordBound_of S F0 F (Hemb F0 F h1 h2 h3 h4 h5 h6 h7) (Hact F0 F h1 h2 h3 h4 h5 h6)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
