import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostOrthogonalFamily.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.DistanceToSpan.AdjoinedVector
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.DistanceToSpan.Distance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.PartialSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostOrthogonalFamily.BorderedMinors

namespace AbsoluteGrothendieck.UniformSenBounds.Core.OrthogonalizationAuxiliary

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries Classical

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem mul_ne_zero_of_mem_level (hW : W4Norm S) (n : ℕ) (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    {x y : S.Ainf} (hx : x ∈ S.A n ⊤) (hy : y ∈ S.A n ⊤) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    x * y ≠ 0 := by
  have hK := (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S) hW ⊤ isClosed_univ le_top n hT
  intro h
  have h1 : S.snorm x * S.snorm y = 0 := by
    rw [← hK.1 _ hx _ hy, h, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_zero S]
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact hx0 (hK.2.2 _ hx h2)
  · exact hy0 (hK.2.2 _ hy h2)

theorem proj_comb {n q k : ℕ} (P : (Fin q → S.Ainf) →+ (Fin q → S.Ainf))
    (W : Set (Fin q → S.Ainf)) (b : Fin k → Fin q → S.Ainf) (cls : Fin k → Cp) (x : Cp)
    (hsm : ∀ f ∈ S.A n ⊤, ∀ u ∈ W, P (f • u) = f • P u) (hbW : ∀ j, b j ∈ W)
    (hcl : ∀ j, (cls j = x → P (b j) = b j) ∧ (cls j ≠ x → P (b j) = 0))
    (g : Fin k → S.Ainf) (hg : ∀ j, g j ∈ S.A n ⊤) :
    P (∑ j, g j • b j) = ∑ j, (if cls j = x then g j else 0) • b j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsm _ (hg j) _ (hbW j)]
  by_cases h : cls j = x
  · rw [if_pos h, (hcl j).1 h]
  · rw [if_neg h, (hcl j).2 h, smul_zero, zero_smul]

theorem naA_span {L : LeafData S} (Y : leafFunctionData S L) {n q k : ℕ}
    (W : Set (Fin q → S.Ainf)) (naA : (Fin q → S.Ainf) →+ (Fin q → S.Ainf))
    (b : Fin k → Fin q → S.Ainf) (E : S.Ainf) (hE : E ∈ S.A n ⊤) (hbW : ∀ j, b j ∈ W)
    (hLeib : ∀ f ∈ S.A n ⊤, ∀ u ∈ W, naA (f • u) = Y.dA n f • u + f • naA u)
    (hEb : ∀ j, AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.memLevelSpan S n b (E • naA (b j)))
    (h : Fin k → S.Ainf) (hh : ∀ j, h j ∈ S.A n ⊤) :
    AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.memLevelSpan S n b (E • naA (∑ j, h j • b j)) := by
  rw [map_sum, Finset.smul_sum]
  refine AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_sum S _ _ fun j _ => ?_
  rw [hLeib _ (hh j) _ (hbW j), smul_add, smul_smul, smul_comm E (h j)]
  exact AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_add S
    (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_smul S
      (Subring.mul_mem _ hE (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.dA_mem_A (Y := Y) n n (hh j)))
      (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_mem S b j))
    (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_smul S (hh j) (hEb j))

theorem orthStep_minor (hW : W4Norm S) (n : ℕ) (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    {q k : ℕ} (b : Fin k → Fin q → S.Ainf) (v : Fin q → S.Ainf) (R : Fin (k + 1) → Fin q)
    (d : S.Ainf) (hd : d ∈ S.A n ⊤) (hd0 : d ≠ 0) (g : Fin k → S.Ainf)
    (hb : ∀ j a, b j a ∈ S.A n ⊤) (hv : ∀ a, v a ∈ S.A n ⊤)
    (hR : (Matrix.of fun (a c : Fin (k + 1)) =>
          (Fin.snoc (α := fun _ => Fin q → S.Ainf) b v c) (R a)).det ≠ 0) :
    (Matrix.of fun (a c : Fin (k + 1)) =>
          (Fin.snoc (α := fun _ => Fin q → S.Ainf) b (d • v - ∑ j, g j • b j) c) (R a)).det ≠ 0 := by
  set A0 : Matrix (Fin (k + 1)) (Fin (k + 1)) S.Ainf := Matrix.of fun (a c : Fin (k + 1)) =>
    (Fin.snoc (α := fun _ => Fin q → S.Ainf) b v c) (R a) with hA0
  set co : Fin (k + 1) → S.Ainf := Fin.snoc (α := fun _ => S.Ainf) (fun j => - g j) d with hco
  have h1 := Matrix.det_updateCol_sum A0 (Fin.last k) co
  have hcol : (A0.updateCol (Fin.last k) fun r => ∑ i, co i • A0 r i) =
      Matrix.of fun (a c : Fin (k + 1)) =>
          (Fin.snoc (α := fun _ => Fin q → S.Ainf) b (d • v - ∑ j, g j • b j) c) (R a) := by
    ext r c
    refine Fin.lastCases ?_ (fun c' => ?_) c
    · rw [Matrix.updateCol_self, Fin.sum_univ_castSucc]
      simp only [hco, hA0, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, smul_eq_mul,
        Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, neg_mul, Finset.sum_neg_distrib]
      ring
    · rw [Matrix.updateCol_ne (Fin.castSucc_lt_last c').ne]
      simp only [hA0, Matrix.of_apply, Fin.snoc_castSucc]
  rw [hcol] at h1
  rw [h1]
  have hl : co (Fin.last k) = d := by simp only [hco, Fin.snoc_last]
  rw [hl, smul_eq_mul]
  have hMm : ∀ a c, A0 a c ∈ S.A n ⊤ := fun a c => by
    simp only [hA0, Matrix.of_apply]
    refine Fin.lastCases ?_ (fun c' => ?_) c
    · simp only [Fin.snoc_last]; exact hv _
    · simp only [Fin.snoc_castSucc]; exact hb _ _
  exact mul_ne_zero_of_mem_level S hW n hT hd (AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂.det_mem_level_of_entries_mem S n A0 hMm) hd0 hR

theorem sum_filter_lt_last_eq_sum_castSucc {M : Type*} [AddCommMonoid M] {k : ℕ} (f : Fin (k + 1) → M) :
    ∑ i ∈ Finset.univ.filter (fun i => i < Fin.last k), f i = ∑ i : Fin k, f (Fin.castSucc i) := by
  rw [Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.castSucc_lt_last]

theorem sum_filter_lt_castSucc_eq {M : Type*} [AddCommMonoid M] {k : ℕ} (f : Fin (k + 1) → M) (j : Fin k) :
    ∑ i ∈ Finset.univ.filter (fun i => i < Fin.castSucc j), f i =
      ∑ i ∈ Finset.univ.filter (fun i => i < j), f (Fin.castSucc i) := by
  have h : ¬ (Fin.last k < Fin.castSucc j) := not_lt.2 (Fin.castSucc_lt_last j).le
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [h, Fin.castSucc_lt_castSucc_iff]

theorem sum_smul_mem_of_family_mem {n q k : ℕ} (W : Set (Fin q → S.Ainf)) (v : Fin q → S.Ainf) (hv : v ∈ W)
    (hWadd : ∀ u ∈ W, ∀ u' ∈ W, u + u' ∈ W) (hWsm : ∀ f ∈ S.A n ⊤, ∀ u ∈ W, f • u ∈ W)
    (b : Fin k → Fin q → S.Ainf) (hbW : ∀ j, b j ∈ W) (g : Fin k → S.Ainf)
    (hg : ∀ j, g j ∈ S.A n ⊤) (s : Finset (Fin k)) : ∑ j ∈ s, g j • b j ∈ W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have h := hWsm 0 (zero_mem _) v hv
    rwa [zero_smul] at h
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact hWadd _ (hWsm _ (hg j) _ (hbW j)) _ ih

theorem almostOrthogonal_snoc {n q k : ℕ} (b : Fin k → Fin q → S.Ainf) (b' : Fin q → S.Ainf)
    (hbA : ∀ j a, b j a ∈ S.A n ⊤) (hb'A : ∀ a, b' a ∈ S.A n ⊤) (K C : ℝ) (hK1 : 1 ≤ K)
    (hao : ∀ h : Fin k → S.Ainf, (∀ j, h j ∈ S.A n ⊤) → ∀ j,
      S.snorm (h j) * vectorSpectralNorm S (b j) ≤ K * vectorSpectralNorm S (∑ i, h i • b i))
    (hB : ∀ e ∈ S.A n ⊤, ∀ h : Fin k → S.Ainf, (∀ j, h j ∈ S.A n ⊤) →
      S.snorm e * vectorSpectralNorm S b' ≤ C * vectorSpectralNorm S (∑ i, h i • b i + e • b')) :
    ∀ h : Fin (k + 1) → S.Ainf, (∀ j, h j ∈ S.A n ⊤) → ∀ j,
      S.snorm (h j) * vectorSpectralNorm S (Fin.snoc (α := fun _ => Fin q → S.Ainf) b b' j) ≤
        (K * max 1 C) * vectorSpectralNorm S (∑ i, h i • Fin.snoc (α := fun _ => Fin q → S.Ainf) b b' i) := by
  intro h hh j
  have hsum : ∑ i, h i • Fin.snoc (α := fun _ => Fin q → S.Ainf) b b' i =
      ∑ i : Fin k, h (Fin.castSucc i) • b i + h (Fin.last k) • b' := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hsum]
  have hB' := hB (h (Fin.last k)) (hh _) (fun i => h (Fin.castSucc i)) (fun i => hh _)
  have hu0 := AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.vectorSpectralNorm_nonneg₂ S
    (∑ i : Fin k, h (Fin.castSucc i) • b i + h (Fin.last k) • b')
  have hsA : ∀ a, (∑ i : Fin k, h (Fin.castSucc i) • b i) a ∈ S.A n ⊤ :=
    AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.sum_smul_apply_mem_level S Finset.univ _ b (fun i => hh _) hbA
  have heA : ∀ a, (h (Fin.last k) • b') a ∈ S.A n ⊤ := fun a => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact Subring.mul_mem _ (hh _) (hb'A a)
  have huA : ∀ a, (∑ i : Fin k, h (Fin.castSucc i) • b i + h (Fin.last k) • b') a ∈ S.A n ⊤ :=
    fun a => by rw [Pi.add_apply]; exact add_mem (hsA a) (heA a)
  have hm1 : (1 : ℝ) ≤ max 1 C := le_max_left _ _
  have hs : vectorSpectralNorm S (∑ i : Fin k, h (Fin.castSucc i) • b i) ≤
      max 1 C * vectorSpectralNorm S (∑ i : Fin k, h (Fin.castSucc i) • b i + h (Fin.last k) • b') := by
    have hsub := AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.anorm_sub S huA heA
    rw [add_sub_cancel_right] at hsub
    refine hsub.trans (max_le ?_ ?_)
    · exact le_mul_of_one_le_left hu0 hm1
    · exact (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.anorm_smul S (hh _) hb'A).trans
        (hB'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu0))
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [Fin.snoc_last]
    refine hB'.trans (mul_le_mul_of_nonneg_right ?_ hu0)
    exact (le_max_right 1 C).trans (le_mul_of_one_le_left (zero_le_one.trans hm1) hK1)
  · simp only [Fin.snoc_castSucc]
    refine (hao (fun i => h (Fin.castSucc i)) (fun i => hh _) j).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (zero_le_one.trans hK1)

end

end AbsoluteGrothendieck.UniformSenBounds.Core.OrthogonalizationAuxiliary
