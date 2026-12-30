import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.DistanceToSpan.MaxNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.PartialSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerSpectralNormMultiplicative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection

namespace AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem mono_zero_C_mem_level (n : ℕ) (c : Cp) : S.mono 0 (MvPowerSeries.C c) ∈ S.A n ⊤ :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.mono_mem_A_of_mem_lat_of_mem_OP (zero_mem _) (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.C_mem_restricted_top S c)

theorem anorm_C_smul {q : ℕ} (c : Cp) (u : Fin q → S.Ainf) :
    vectorSpectralNorm S (S.mono 0 (MvPowerSeries.C c) • u) = ‖c‖ * vectorSpectralNorm S u := by
  unfold vectorSpectralNorm
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  exact AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_mono_C_mul S c (u i)

theorem anorm_neg {q : ℕ} (u : Fin q → S.Ainf) : vectorSpectralNorm S (-u) = vectorSpectralNorm S u := by
  unfold vectorSpectralNorm
  congr 1
  funext i
  simp only [Pi.neg_apply]
  exact AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_neg S (u i)

theorem anorm_sub {n q : ℕ} {u v : Fin q → S.Ainf} (hu : ∀ i, u i ∈ S.A n ⊤)
    (hv : ∀ i, v i ∈ S.A n ⊤) :
    vectorSpectralNorm S (u - v) ≤ max (vectorSpectralNorm S u) (vectorSpectralNorm S v) := by
  rw [sub_eq_add_neg, ← anorm_neg S v]
  exact anorm_add S hu fun i => neg_mem (hv i)

theorem anorm_sum_le {n q : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin q → S.Ainf)
    (hf : ∀ j ∈ s, ∀ i, f j i ∈ S.A n ⊤) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j ∈ s, vectorSpectralNorm S (f j) ≤ B) : vectorSpectralNorm S (∑ j ∈ s, f j) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine anorm_le S _ hB fun i => ?_
    have h0 : S.snorm (0 : S.Ainf) ≤ 0 :=
      (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.tate_snorm_le_qnorm S 0).trans (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.qnorm_zero S).le
    exact (show S.snorm ((0 : Fin q → S.Ainf) i) ≤ 0 from h0).trans hB
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have hs : ∀ i, (∑ l ∈ s, f l) i ∈ S.A n ⊤ := fun i => by
      rw [Finset.sum_apply]
      exact Subring.sum_mem _ fun l hl => hf l (Finset.mem_insert_of_mem hl) i
    refine (anorm_add S (hf j (Finset.mem_insert_self _ _)) hs).trans (max_le ?_ ?_)
    · exact h j (Finset.mem_insert_self _ _)
    · exact ih (fun l hl => hf l (Finset.mem_insert_of_mem hl)) fun l hl =>
        h l (Finset.mem_insert_of_mem hl)

theorem anorm_smul_eq {n q : ℕ}
    (hmul : ∀ x ∈ S.A n ⊤, ∀ y ∈ S.A n ⊤, S.snorm (x * y) = S.snorm x * S.snorm y)
    {c : S.Ainf} (hc : c ∈ S.A n ⊤) {u : Fin q → S.Ainf} (hu : ∀ i, u i ∈ S.A n ⊤) :
    vectorSpectralNorm S (c • u) = S.snorm c * vectorSpectralNorm S u := by
  unfold vectorSpectralNorm
  rw [Real.mul_iSup_of_nonneg (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S c)]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  exact hmul c hc (u i) (hu i)

def memLevelSpan {q k : ℕ} (n : ℕ) (b : Fin k → Fin q → S.Ainf) (u : Fin q → S.Ainf) : Prop :=
  ∃ h : Fin k → S.Ainf, (∀ i, h i ∈ S.A n ⊤) ∧ u = ∑ i, h i • b i

theorem span_span_zero {q k n : ℕ} (b : Fin k → Fin q → S.Ainf) :
    memLevelSpan S n b 0 :=
  ⟨fun _ => 0, fun _ => zero_mem _, by simp⟩

theorem span_span_add {q k n : ℕ} {b : Fin k → Fin q → S.Ainf} {u v : Fin q → S.Ainf}
    (hu : memLevelSpan S n b u) (hv : memLevelSpan S n b v) :
    memLevelSpan S n b (u + v) := by
  obtain ⟨h, hh, rfl⟩ := hu
  obtain ⟨h', hh', rfl⟩ := hv
  exact ⟨fun i => h i + h' i, fun i => add_mem (hh i) (hh' i), by
    simp only [add_smul, Finset.sum_add_distrib]⟩

theorem span_span_smul {q k n : ℕ} {b : Fin k → Fin q → S.Ainf} {u : Fin q → S.Ainf}
    {f : S.Ainf} (hf : f ∈ S.A n ⊤) (hu : memLevelSpan S n b u) :
    memLevelSpan S n b (f • u) := by
  obtain ⟨h, hh, rfl⟩ := hu
  exact ⟨fun i => f * h i, fun i => mul_mem hf (hh i), by
    simp only [Finset.smul_sum, smul_smul]⟩

theorem span_span_neg {q k n : ℕ} {b : Fin k → Fin q → S.Ainf} {u : Fin q → S.Ainf}
    (hu : memLevelSpan S n b u) : memLevelSpan S n b (-u) := by
  obtain ⟨h, hh, rfl⟩ := hu
  exact ⟨fun i => -h i, fun i => neg_mem (hh i), by
    simp only [neg_smul, Finset.sum_neg_distrib]⟩

theorem span_span_sub {q k n : ℕ} {b : Fin k → Fin q → S.Ainf} {u v : Fin q → S.Ainf}
    (hu : memLevelSpan S n b u) (hv : memLevelSpan S n b v) :
    memLevelSpan S n b (u - v) := by
  rw [sub_eq_add_neg]; exact span_span_add S hu (span_span_neg S hv)

theorem span_span_sum {q k n : ℕ} {b : Fin k → Fin q → S.Ainf} {ι : Type*} (s : Finset ι)
    (f : ι → Fin q → S.Ainf) (hf : ∀ j ∈ s, memLevelSpan S n b (f j)) :
    memLevelSpan S n b (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact span_span_zero S b
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact span_span_add S (hf j (Finset.mem_insert_self _ _))
      (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))

theorem span_span_mem {q k n : ℕ} (b : Fin k → Fin q → S.Ainf) (j : Fin k) :
    memLevelSpan S n b (b j) :=
  ⟨fun i => if i = j then 1 else 0, fun i => by
    show (if i = j then (1 : S.Ainf) else 0) ∈ S.A n ⊤
    split_ifs
    · exact one_mem _
    · exact zero_mem _, by
    simp [ite_smul, Finset.sum_ite_eq']⟩

theorem snorm_prod {n : ℕ} (L : LeafData S)
    (hmul : ∀ x ∈ S.A n ⊤, ∀ y ∈ S.A n ⊤, S.snorm (x * y) = S.snorm x * S.snorm y)
    {ι : Type*} (s : Finset ι) (e : ι → S.Ainf) (he : ∀ i ∈ s, e i ∈ S.A n ⊤) :
    (∏ i ∈ s, e i) ∈ S.A n ⊤ ∧ S.snorm (∏ i ∈ s, e i) = ∏ i ∈ s, S.snorm (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_mem, AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_one S L]
  | insert j s hj ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => he i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hj' := he j (Finset.mem_insert_self _ _)
    exact ⟨mul_mem hj' h1, by rw [hmul _ hj' _ h1, h2]⟩

end

end AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance
