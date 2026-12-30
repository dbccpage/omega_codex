import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.Limits

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel
  AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem gaussNorm_le_max_of_approx_component_bound (S : W4Base p Cp G) (n : ℕ) (s : Finset (padicRationalSpace p S.h))
    (f g : padicRationalSpace p S.h → S.PS) (hf : ∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra ⊤) (K : ℝ) (hK0 : 0 ≤ K)
    (η : ℝ) (hη : 0 ≤ η) (hg : ∀ a ∈ s, g a ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss (f a - g a) ≤ η)
    (hgK : ∀ a ∈ s, S.gauss (g a) ≤ K * S.snorm (∑ b ∈ s, S.mono b (g b))) :
    ∀ a ∈ s, S.gauss (f a) ≤ max η (K * max (S.snorm (∑ b ∈ s, S.mono b (f b))) η) := by
  intro a ha
  set X := ∑ b ∈ s, S.mono b (f b) with hXdef
  set Y := ∑ b ∈ s, S.mono b (g b) with hYdef
  have hX : X ∈ S.A n ⊤ := sum_mem_A S s f hf
  have hY : Y ∈ S.A n ⊤ := sum_mem_A S s g fun b hb => ⟨(hf b hb).1, (hg b hb).1⟩
  have hYX : S.snorm (Y - X) ≤ η := by
    rw [hYdef, hXdef, sum_mono_sub_sum_mono]
    refine snorm_sum_mono_le S s _ (fun b hb => sub_mem (hg b hb).1 (hf b hb).2) hη
      fun b hb => ?_
    rw [← neg_sub, gauss_neg]
    exact (hg b hb).2
  have hYle : S.snorm Y ≤ max (S.snorm X) η := by
    have h := snorm_add S hX (sub_mem hY hX)
    rw [add_sub_cancel] at h
    exact h.trans (max_le_max le_rfl hYX)
  have hfa : S.gauss (f a) ≤ max (S.gauss (f a - g a)) (S.gauss (g a)) := by
    have h := gauss_add_le_max S (sub_mem (hf a ha).2 (hg a ha).1) (hg a ha).1
    rwa [sub_add_cancel] at h
  exact hfa.trans (max_le_max (hg a ha).2 ((hgK a ha).trans (mul_le_mul_of_nonneg_left hYle hK0)))

theorem max_mul_max_le_mul_add (K X δ ε : ℝ) (hK0 : 0 ≤ K) (hX : 0 ≤ X) (hε : 0 < ε)
    (hδ : δ = ε / (1 + K)) : max δ (K * max X δ) ≤ K * X + ε := by
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos hε (by linarith)
  have hsum : δ + K * δ = ε := by rw [hδ]; field_simp
  refine max_le ?_ ?_
  · nlinarith [mul_nonneg hK0 hX, mul_nonneg hK0 hδ0.le]
  · rcases le_total X δ with h | h
    · rw [max_eq_right h]; nlinarith [mul_le_mul_of_nonneg_left h hK0]
    · rw [max_eq_left h]; nlinarith [mul_nonneg hK0 hδ0.le]

theorem gauss_le_mul_snorm_of_approx_mul (S : W4Base p Cp G) (hW : W4Norm S) (apply_eq_root_pow_mul : KummerSupNormMultiplicative S)
    (F : Subfield Cp) (hFc : IsClosed (F : Set Cp)) (hF'F : S.F' ≤ F) (n : ℕ)
    (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) (s : Finset (padicRationalSpace p S.h))
    (f : padicRationalSpace p S.h → S.PS) (hf : ∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra F) (K : ℝ) (hK0 : 0 ≤ K)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ q ∈ S.PolydiscTateAlgebra F, 0 < S.gauss q ∧ ∃ g : padicRationalSpace p S.h → S.PS,
      (∀ a ∈ s, g a ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss (q * f a - g a) ≤ ε * S.gauss q) ∧
      ∀ a ∈ s, S.gauss (g a) ≤ K * S.snorm (∑ b ∈ s, S.mono b (g b))) :
    ∀ a ∈ s, S.gauss (f a) ≤ K * S.snorm (∑ b ∈ s, S.mono b (f b)) := by
  intro a ha
  obtain ⟨hmul, hgauss, -⟩ := apply_eq_root_pow_mul hW F hFc hF'F n hT
  set X := ∑ b ∈ s, S.mono b (f b) with hXdef
  have hX : X ∈ S.A n F := sum_mem_A S s f hf
  have hsX := snorm_nonneg₂ S X
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (1 + K) with hδdef
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨q, hq, hq0, g, hg, hgK⟩ := happrox δ hδ
  have hqf : ∀ b ∈ s, b ∈ S.lat n ∧ q * f b ∈ S.PolydiscTateAlgebra ⊤ := fun b hb =>
    ⟨(hf b hb).1, OP_le_top S F (mul_mem hq (hf b hb).2)⟩
  have h1 := gaussNorm_le_max_of_approx_component_bound S n s (fun b => q * f b) g hqf K hK0 (δ * S.gauss q)
    (mul_nonneg hδ.le hq0.le) hg hgK a ha
  have hq' : S.mono 0 q ∈ S.A n F := mono_mem_levelAlgebra S (zero_mem _) hq
  rw [← mono_zero_mul_sum, hmul _ hq' _ hX, hgauss q hq,
    w_gauss_mul_eq S (OP_le_top S F hq) (OP_le_top S F (hf a ha).2)] at h1
  have hm1 : max (S.gauss q * S.snorm X) (δ * S.gauss q) ≤ S.gauss q * max (S.snorm X) δ := by
    refine max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) hq0.le) ?_
    rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hq0.le
  have hm2 : max (δ * S.gauss q) (K * max (S.gauss q * S.snorm X) (δ * S.gauss q)) ≤
      S.gauss q * max δ (K * max (S.snorm X) δ) := by
    refine max_le ?_ ?_
    · rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hq0.le
    · calc K * max (S.gauss q * S.snorm X) (δ * S.gauss q)
          ≤ K * (S.gauss q * max (S.snorm X) δ) := mul_le_mul_of_nonneg_left hm1 hK0
        _ = S.gauss q * (K * max (S.snorm X) δ) := by ring
        _ ≤ S.gauss q * max δ (K * max (S.snorm X) δ) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hq0.le
  have h2 : S.gauss q * S.gauss (f a) ≤ S.gauss q * max δ (K * max (S.snorm X) δ) := h1.trans hm2
  exact (le_of_mul_le_mul_left h2 hq0).trans (max_mul_max_le_mul_add K _ δ ε hK0 hsX hε rfl)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
