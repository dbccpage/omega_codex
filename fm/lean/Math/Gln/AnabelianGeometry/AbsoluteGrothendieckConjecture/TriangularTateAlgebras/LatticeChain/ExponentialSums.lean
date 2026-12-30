import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.LatticeChain.PowerSeriesMap

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def boundedComponentSubgroup (L : AddSubgroup (padicRationalSpace p S.h)) (c : ℝ) :
    AddSubgroup (AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :=
  AddSubgroup.closure {y | ∃ a ∈ L, ∃ f ∈ S.PolydiscTateAlgebra ⊤, S.gauss f ≤ c ∧ y = AddMonoidAlgebra.single a f}

variable {S}

theorem single_mem_boundedExpSums {L : AddSubgroup (padicRationalSpace p S.h)} {c : ℝ} {a : padicRationalSpace p S.h} (ha : a ∈ L)
    {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) (hc : S.gauss f ≤ c) :
    AddMonoidAlgebra.single a f ∈ boundedComponentSubgroup S L c :=
  AddSubgroup.subset_closure ⟨a, ha, f, hf, hc, rfl⟩

theorem boundedExpSums_mono {L L' : AddSubgroup (padicRationalSpace p S.h)} {c c' : ℝ} (hL : L ≤ L') (hc : c ≤ c') :
    boundedComponentSubgroup S L c ≤ boundedComponentSubgroup S L' c' := by
  apply AddSubgroup.closure_mono
  rintro _ ⟨a, ha, f, hf, h, rfl⟩
  exact ⟨a, hL ha, f, hf, h.trans hc, rfl⟩

theorem hasTateComponents_and_repNorm_le_of_mem_boundedExpSums {L : AddSubgroup (padicRationalSpace p S.h)} {c : ℝ} (hc : 0 ≤ c)
    {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)} (hy : y ∈ boundedComponentSubgroup S L c) :
    hasTateComponents S y ∧ S.repNorm y ≤ c := by
  classical
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, -, f, hf, h, rfl⟩ := hy
    refine ⟨fun b => ?_, repNorm_le_of_forall_gauss_le S hc fun b => ?_⟩
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact hf
      · exact zero_mem _
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact h
      · rw [gauss_zero₂]; exact hc
  | zero =>
    refine ⟨fun b => ?_, repNorm_le_of_forall_gauss_le S hc fun b => ?_⟩
    · simp
    · simpa [gauss_zero₂] using hc
  | add x y _ _ hx hy =>
    exact ⟨hasTateComponents_add S hx.1 hy.1, (repNorm_add_le_max S hx.1 hy.1).trans (max_le hx.2 hy.2)⟩
  | neg x _ hx => exact ⟨hasTateComponents_neg S hx.1, by rw [repNorm_neg]; exact hx.2⟩

theorem pr_eq_groupRingToPowerSeries_of_mem_boundedExpSums {L : AddSubgroup (padicRationalSpace p S.h)} {c : ℝ}
    {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)} (hy : y ∈ boundedComponentSubgroup S L c) :
    subgroupPartToPowerSeries S L y = groupRingToPowerSeries S y := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, ha, f, -, -, rfl⟩ := hy
    rw [latticePartSeries_single, if_pos ha, groupRingToPowerSeries_single]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | neg x _ hx => rw [map_neg, map_neg, hx]

theorem mk_mem_A_of_mem_boundedExpSums {n : ℕ} {c : ℝ} {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)}
    (hy : y ∈ boundedComponentSubgroup S (S.lat n) c) : Ideal.Quotient.mk (Ideal.span S.rel) y ∈ S.A n ⊤ := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, ha, f, hf, -, rfl⟩ := hy
    exact Subring.subset_closure ⟨a, ha, f, hf, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

theorem mul_mem_boundedExpSums {L : AddSubgroup (padicRationalSpace p S.h)} {c c' : ℝ} (hc : 0 ≤ c)
    {y z : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)} (hy : y ∈ boundedComponentSubgroup S L c) (hz : z ∈ boundedComponentSubgroup S L c') :
    y * z ∈ boundedComponentSubgroup S L (c * c') := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, ha, f, hf, h, rfl⟩ := hy
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨b, hb, f', hf', h', rfl⟩ := hz
      rw [AddMonoidAlgebra.single_mul_single]
      exact single_mem_boundedExpSums (add_mem ha hb) (mul_mem hf hf')
        ((gauss_mul_le₂ S hf hf').trans (mul_le_mul h h' (gauss_nonneg₂ S _) hc))
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | neg x _ hx => rw [mul_neg]; exact neg_mem hx
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx

theorem exists_boundedExpSum_mk_eq_of_mem_A {n : ℕ} {x : S.Ainf} (hx : x ∈ S.A n ⊤) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ y ∈ boundedComponentSubgroup S (S.lat n) c, Ideal.Quotient.mk (Ideal.span S.rel) y = x := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, f, hf, rfl⟩ := hx
    exact ⟨_, gauss_nonneg₂ S f, _, single_mem_boundedExpSums ha hf le_rfl, rfl⟩
  | zero => exact ⟨0, le_rfl, 0, zero_mem _, map_zero _⟩
  | one =>
    exact ⟨1, zero_le_one, _, single_mem_boundedExpSums (zero_mem _) (one_mem _) (gauss_one_le S), rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, y1, h1, rfl⟩ := hx
    obtain ⟨c', -, y2, h2, rfl⟩ := hy
    exact ⟨max c c', le_max_of_le_left hc, y1 + y2, add_mem (boundedExpSums_mono le_rfl (le_max_left _ _) h1)
      (boundedExpSums_mono le_rfl (le_max_right _ _) h2), map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨c, hc, y1, h1, rfl⟩ := hx
    exact ⟨c, hc, -y1, neg_mem h1, map_neg _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, y1, h1, rfl⟩ := hx
    obtain ⟨c', hc', y2, h2, rfl⟩ := hy
    exact ⟨c * c', mul_nonneg hc hc', y1 * y2, mul_mem_boundedExpSums hc h1 h2, map_mul _ _ _⟩

variable (S) in
def isBoundedExpSum (L : AddSubgroup (padicRationalSpace p S.h)) (c : ℝ) (φ : S.PS) : Prop :=
  ∃ y ∈ boundedComponentSubgroup S L c, groupRingToPowerSeries S y = φ

theorem isBoundedExpSum_mono {L L' : AddSubgroup (padicRationalSpace p S.h)} {c c' : ℝ} (hL : L ≤ L') (hc : c ≤ c')
    {φ : S.PS} (h : isBoundedExpSum S L c φ) : isBoundedExpSum S L' c' φ := by
  obtain ⟨y, hy, e⟩ := h
  exact ⟨y, boundedExpSums_mono hL hc hy, e⟩

theorem isBoundedExpSum_expCharacter_mul {L : AddSubgroup (padicRationalSpace p S.h)} {c : ℝ} {a : padicRationalSpace p S.h} (ha : a ∈ L)
    {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) (hc : S.gauss f ≤ c) : isBoundedExpSum S L c (expCharacter S a * f) :=
  ⟨_, single_mem_boundedExpSums ha hf hc, groupRingToPowerSeries_single S a f⟩

theorem isBoundedExpSum_sub {L : AddSubgroup (padicRationalSpace p S.h)} {c : ℝ} {φ ψ : S.PS} (h : isBoundedExpSum S L c φ)
    (h' : isBoundedExpSum S L c ψ) : isBoundedExpSum S L c (φ - ψ) := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨z, hz, rfl⟩ := h'
  exact ⟨y - z, sub_mem hy hz, map_sub _ _ _⟩

theorem isBoundedExpSum_sum {L : AddSubgroup (padicRationalSpace p S.h)} {c : ℝ} {ι : Type} (s : Finset ι)
    {φ : ι → S.PS} (h : ∀ i ∈ s, isBoundedExpSum S L c (φ i)) : isBoundedExpSum S L c (∑ i ∈ s, φ i) := by
  choose! y hy e using h
  exact ⟨∑ i ∈ s, y i, sum_mem hy, by rw [map_sum]; exact Finset.sum_congr rfl e⟩

theorem isBoundedExpSum_mul {L : AddSubgroup (padicRationalSpace p S.h)} {c c' : ℝ} (hc : 0 ≤ c) {φ ψ : S.PS}
    (h : isBoundedExpSum S L c φ) (h' : isBoundedExpSum S L c' ψ) : isBoundedExpSum S L (c * c') (φ * ψ) := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨z, hz, rfl⟩ := h'
  exact ⟨y * z, mul_mem_boundedExpSums hc hy hz, map_mul _ _ _⟩

theorem isBoundedExpSum_pow {L : AddSubgroup (padicRationalSpace p S.h)} {c : ℝ} (hc : 0 ≤ c) {φ : S.PS}
    (h : isBoundedExpSum S L c φ) (m : ℕ) : isBoundedExpSum S L (c ^ m) (φ ^ m) := by
  induction m with
  | zero =>
    have := isBoundedExpSum_expCharacter_mul (S := S) (zero_mem L) (one_mem _) (gauss_one_le S)
    simpa [expCharacter_zero] using this
  | succ m ih => rw [pow_succ, pow_succ]; exact isBoundedExpSum_mul (pow_nonneg hc m) ih h

theorem not_rep (hW : W4Norm S) {n : ℕ} {L : AddSubgroup (padicRationalSpace p S.h)}
    (hT : S.T ⊆ (L : Set (padicRationalSpace p S.h))) (hL : L ≤ S.lat n) {a : padicRationalSpace p S.h} (han : a ∈ S.lat n)
    (ha : a ∉ L) {c : ℝ} : ¬ isBoundedExpSum S L c (expCharacter S a) := by
  rintro ⟨y, hy, e⟩
  have h1 : AddMonoidAlgebra.single a (1 : S.PS) ∈ boundedComponentSubgroup S (S.lat n) 1 :=
    single_mem_boundedExpSums han (one_mem _) (gauss_one_le S)
  have h2 := eq_of_latticeToPowerSeries_eq S hW (fun t ht => hL (hT ht)) (mk_mem_A_of_mem_boundedExpSums (boundedExpSums_mono hL le_rfl hy)) (mk_mem_A_of_mem_boundedExpSums h1)
    (by rw [toPowerSeries_mk_eq_groupRingToPowerSeries, toPowerSeries_mk_eq_groupRingToPowerSeries, e, groupRingToPowerSeries_single, mul_one])
  have h3 := latticePartSeries_congr_of_mk_eq S hT h2
  rw [pr_eq_groupRingToPowerSeries_of_mem_boundedExpSums hy, e, latticePartSeries_single, if_neg ha] at h3
  exact expCharacter_ne_zero S a h3

end

end AbsoluteGrothendieck.UltrametricPolydiscs
