import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem mono_mem_A (S : W4Base p Cp G) {n : ℕ} {F : Subfield Cp} {a : padicRationalSpace p S.h}
    {f : S.PS} (ha : a ∈ S.lat n) (hf : f ∈ S.PolydiscTateAlgebra F) : S.mono a f ∈ S.A n F :=
  Subring.subset_closure ⟨a, ha, f, hf, rfl⟩

theorem sum_mono_mem_A (S : W4Base p Cp G) {n : ℕ} {F : Subfield Cp}
    (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS)
    (h : ∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra F) : ∑ a ∈ s, S.mono a (f a) ∈ S.A n F :=
  Subring.sum_mem _ fun a ha => mono_mem_A S (h a ha).1 (h a ha).2

theorem OP_le_OP_of_le (S : W4Base p Cp G) {F F₂ : Subfield Cp} (h : F ≤ F₂) : S.PolydiscTateAlgebra F ≤ S.PolydiscTateAlgebra F₂ := by
  intro k hk
  rw [W4Base.PolydiscTateAlgebra, Subring.mem_inf] at hk ⊢
  exact ⟨hk.1, fun I => h (hk.2 I)⟩

theorem mono_zero_C_neg_one_mul (S : W4Base p Cp G) (z : S.Ainf) :
    S.mono 0 (C (-1 : Cp)) * z = -z := by
  have : S.mono 0 (C (-1 : Cp)) = -1 := by
    simp only [W4Base.mono, map_neg, map_one]
    have h1 : (AddMonoidAlgebra.single (0 : padicRationalSpace p S.h) (-1 : S.PS)) = -1 := by
      rw [AddMonoidAlgebra.one_def]; simp
    rw [h1, map_neg, map_one]
  rw [this, neg_one_mul]

variable {S : W4Base p Cp G} {D : LeafData S}

theorem supNormProperties_neg (hsn : supNormProperties D) (N : W4Norm S) {n : ℕ} (hn : D.n0 ≤ n)
    {z : S.Ainf} (hz : z ∈ S.A n ⊤) : S.snorm (-z) = S.snorm z := by
  rw [← mono_zero_C_neg_one_mul S z, (hsn N n hn).2.2.1 z hz (-1), norm_neg, norm_one, one_mul]

theorem supNormProperties_sub_le (hsn : supNormProperties D) (N : W4Norm S) {n : ℕ} (hn : D.n0 ≤ n)
    {z w : S.Ainf} (hz : z ∈ S.A n ⊤) (hw : w ∈ S.A n ⊤) :
    S.snorm (z - w) ≤ max (S.snorm z) (S.snorm w) := by
  rw [sub_eq_add_neg]
  have := (hsn N n hn).1 z hz (-w) (neg_mem hw)
  rwa [supNormProperties_neg hsn N hn hw] at this

def descentOfDensityAndAx : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (D : LeafData S),
    kummerExtensionStructure S → KummerSupNormMultiplicative S → supNormProperties D → fixedFieldFinite S → algebraicCoeffDensity S → AxLemmaFiniteGaloisStep D →
    almostInvariantDescent D

theorem descentOfDensityAndAx_thm : descentOfDensityAndAx := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S D hkum hkabs hsn hfix hdens hax N _ H hH n hn x hx hx1 δ hδ hinv η hη
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  set η1 : ℝ := min (η / (p : ℝ) ^ 2) 1 with hη1
  have hη1pos : 0 < η1 := lt_min (div_pos hη hp2) one_pos
  have hη1le : η1 ≤ 1 := min_le_right _ _
  have hη1η : (p : ℝ) ^ 2 * η1 ≤ η := by
    have := min_le_left (η / (p : ℝ) ^ 2) 1
    calc (p : ℝ) ^ 2 * η1 ≤ (p : ℝ) ^ 2 * (η / (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_left this hp2.le
      _ = η := by field_simp
  have hη1η' : η1 ≤ η := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ hp1.le
    nlinarith
  obtain ⟨L, hIsLocallyFiniteVector, hLgal, hFL, s, f, g, hfg, hxrep, -, hxy⟩ := hdens hfix H hH n x hx η1 hη1pos
  set y := ∑ a ∈ s, S.mono a (g a) with hydef
  have hyL : y ∈ S.A n L.toSubfield :=
    sum_mono_mem_A S s g fun a ha => ⟨(hfg a ha).1, (hfg a ha).2.2.1⟩
  have hy : y ∈ S.A n ⊤ := S.levelAlgebra_mono_subfield n le_top hyL
  have hxy' : x - y ∈ S.A n ⊤ := sub_mem hx hy
  have hy1 : S.snorm y ≤ 1 := by
    have : y = x - (x - y) := by ring
    rw [this]
    exact (supNormProperties_sub_le hsn N hn hx hxy').trans (max_le hx1 (hxy.trans hη1le))
  have hyinv : ∀ σ ∈ H ⊓ S.De, S.snorm (D.actA σ y - y) ≤ max δ η1 := by
    intro σ hσ
    have hσH : σ ∈ H := (Subgroup.mem_inf.mp hσ).1
    have e1 : D.actA σ y - y = (D.actA σ x - x) - (D.actA σ (x - y) - (x - y)) := by
      rw [map_sub]; ring
    have hA : S.snorm (D.actA σ (x - y)) = S.snorm (x - y) := (hsn N n hn).2.2.2.1 _ hxy' σ
    have hAx : D.actA σ x ∈ S.A n ⊤ := (hsn N n hn).2.2.2.2.2 x hx σ
    have hAxy : D.actA σ (x - y) ∈ S.A n ⊤ := (hsn N n hn).2.2.2.2.2 _ hxy' σ
    rw [e1]
    refine (supNormProperties_sub_le hsn N hn (sub_mem hAx hx) (sub_mem hAxy hxy')).trans (max_le ?_ ?_)
    · exact (hinv σ hσH).trans (le_max_left _ _)
    · refine (supNormProperties_sub_le hsn N hn hAxy hxy').trans (max_le ?_ ?_)
      · rw [hA]; exact hxy.trans (le_max_right _ _)
      · exact hxy.trans (le_max_right _ _)
  obtain ⟨k, hk, hk0, u, hu, hku⟩ := hax N hkum hkabs hsn hfix H hH L hIsLocallyFiniteVector hLgal hFL n hn s g
    (fun a ha => ⟨(hfg a ha).1, (hfg a ha).2.2.1, (hfg a ha).2.2.2.1⟩) y hydef hy1
    (max δ η1) (le_max_of_le_left hδ) hyinv η1 hη1pos
  refine ⟨k, hk, hk0, u, hu, ?_⟩
  have hk' : k ∈ S.PolydiscTateAlgebra ⊤ := OP_le_OP_of_le S le_top hk
  have hmk : S.mono 0 k ∈ S.A n ⊤ := mono_mem_A S (zero_mem _) hk'
  have hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) := fun a ha => S.lat_mono hn (D.n0_T ha)
  have hcl : IsClosed ((⊤ : Subfield Cp) : Set Cp) := by
    rw [Subfield.coe_top]; exact isClosed_univ
  have hK := hkabs N ⊤ hcl le_top n hT
  have hu' : u ∈ S.A n ⊤ := S.levelAlgebra_mono_subfield n le_top hu
  have hg0 : 0 ≤ S.gauss k := MvPowerSeries.gaussNorm_nonneg _ _ _ fun a => norm_nonneg a
  have e2 : S.mono 0 k * x - u = S.mono 0 k * (x - y) + (S.mono 0 k * y - u) := by ring
  rw [e2]
  refine ((hsn N n hn).1 _ (mul_mem hmk hxy') _ (sub_mem (mul_mem hmk hy) hu')).trans (max_le ?_ ?_)
  · rw [hK.1 _ (hmk) _ hxy', hK.2.1 k hk']
    refine mul_le_mul_of_nonneg_left ?_ hg0
    exact hxy.trans (hη1η'.trans (le_max_right _ _))
  · refine hku.trans (mul_le_mul_of_nonneg_left ?_ hg0)
    refine max_le ?_ (hη1η'.trans (le_max_right _ _))
    rw [mul_max_of_nonneg _ _ hp2.le]
    exact max_le (le_max_left _ _) (hη1η.trans (le_max_right _ _))

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
