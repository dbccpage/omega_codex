import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.GaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.QuotientNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA Finset

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def lieTranslationVector (S : W4Base p Cp G) (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp) :
    Fin (S.d + 1) ⊕ Fin S.e → Cp :=
  Sum.elim δ δ'

theorem lieCoordPairing_eq_sum (S : W4Base p Cp G) (t : padicRationalSpace p S.h) (δ : Fin (S.d + 1) → Cp)
    (δ' : Fin S.e → Cp) :
    lieCoordPairing S t δ δ' = ∑ x, linearFormLieCoords S t x * lieTranslationVector S δ δ' x := by
  rw [Fintype.sum_sum_type]
  rfl

theorem ultrametric_norm_sum_lt_of_forall_lt {α : Type} (u : Finset α) (x : α → Cp) {B : ℝ} (hB : 0 < B)
    (h : ∀ j ∈ u, ‖x j‖ < B) : ‖∑ j ∈ u, x j‖ < B := by
  induction u using Finset.induction_on with
  | empty => simpa using hB
  | insert j u hj ih =>
    rw [sum_insert hj]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h j (mem_insert_self j u)) (ih fun i hi => h i (mem_insert_of_mem hi)))

theorem normedFieldExpSeries_sum (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {α : Type} (u : Finset α) (x : α → Cp)
    (h : ∀ j ∈ u, ‖x j‖ < expConvergenceRadius p) :
    normedFieldExpSeries (∑ j ∈ u, x j) = ∏ j ∈ u, normedFieldExpSeries (x j) := by
  induction u using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty]; exact normedFieldExpSeries_zero
  | insert j u hj ih =>
    rw [sum_insert hj, prod_insert hj, normedFieldExpSeries_add hpC (h j (mem_insert_self j u))
      (ultrametric_norm_sum_lt_of_forall_lt u x (componentDecomposition_lemma1 (p := p)) fun i hi => h i (mem_insert_of_mem hi)),
      ih fun i hi => h i (mem_insert_of_mem hi)]

theorem lieTranslationVector_le (S : W4Base p Cp G) {δ : Fin (S.d + 1) → Cp} {δ' : Fin S.e → Cp}
    (hδ : ∀ j, ‖δ j‖ ≤ ‖S.vr‖ * ‖S.ta j‖) (hδ' : ∀ l, ‖δ' l‖ ≤ ‖S.vr' l‖)
    (x : Fin (S.d + 1) ⊕ Fin S.e) : ‖lieTranslationVector S δ δ' x‖ ≤ lieCoordRadii S x := by
  cases x with
  | inl j => exact hδ j
  | inr l => exact hδ' l

theorem linearFormLieCoords_mem (S : W4Base p Cp G) (t : padicRationalSpace p S.h) (x : Fin (S.d + 1) ⊕ Fin S.e) :
    linearFormLieCoords S t x ∈ S.C := by
  cases x with
  | inl j => exact S.c_mem j t
  | inr l => exact S.up_mem l t

theorem norm_lieCoord_mul_translation_lt_radius (S : W4Base p Cp G) {C1 : Subfield Cp} (hC1c : IsClosed (C1 : Set Cp)) (hC1 : S.C ≤ C1)
    (hmono : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.TaMonomialOverSubfield S C1) {δ : Fin (S.d + 1) → Cp}
    {δ' : Fin S.e → Cp} (hδ : ∀ j, ‖δ j‖ ≤ ‖S.vr‖ * ‖S.ta j‖) (hδ' : ∀ l, ‖δ' l‖ ≤ ‖S.vr' l‖)
    {t : padicRationalSpace p S.h} (ht : t ∈ aedeca_small S) (x : Fin (S.d + 1) ⊕ Fin S.e) :
    ‖linearFormLieCoords S t x * lieTranslationVector S δ δ' x‖ < expConvergenceRadius p := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (lieTranslationVector_le S hδ hδ' x) (norm_nonneg _))
    (linearFormLieCoords_small S hC1 hmono ht x)

theorem gaussNorm_C_mul_eq_norm_mul (S : W4Base p Cp G) (y : Cp) (F : S.PS) :
    S.gauss (MvPowerSeries.C y * F) = ‖y‖ * S.gauss F := by
  unfold W4Base.gauss MvPowerSeries.gaussNorm
  simp_rw [MvPowerSeries.coeff_C_mul, norm_mul, mul_assoc]
  rw [Real.mul_iSup_of_nonneg (norm_nonneg y)]

theorem linearForm_nsmul (S : W4Base p Cp G) (m : ℕ) (a : padicRationalSpace p S.h) :
    S.lin (m • a) = fun i => (m : Cp) * S.lin a i := by
  induction m with
  | zero => rw [zero_nsmul, aedeca_lin_zero]; funext i; simp
  | succ m ih =>
    rw [succ_nsmul, aedeca_lin_add, ih]
    funext i
    simp only [Pi.add_apply]
    push_cast
    ring

theorem norm_translationCharacter_eq_one (S : W4Base p Cp G) {C1 : Subfield Cp} (hC1c : IsClosed (C1 : Set Cp)) (hC1 : S.C ≤ C1)
    (hmono : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.TaMonomialOverSubfield S C1) {n : ℕ}
    (hTn : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {δ : Fin (S.d + 1) → Cp} {δ' : Fin S.e → Cp}
    (hδ : ∀ j, ‖δ j‖ ≤ ‖S.vr‖ * ‖S.ta j‖) (hδ' : ∀ l, ‖δ' l‖ ≤ ‖S.vr' l‖)
    {Y : padicRationalSpace p S.h → Cp} (hY : ∀ a ∈ S.lat n, ∀ b ∈ S.lat n, Y (a + b) = Y a * Y b)
    (hYT : ∀ t ∈ S.T, Y t = normedFieldExpSeries (lieCoordPairing S t δ δ')) {β : padicRationalSpace p S.h}
    (hβ : β ∈ S.lat n) : ‖Y β‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hom := componentDecomposition_lemma1 (p := p)
  have hpair : ∀ t ∈ aedeca_small S, ‖lieCoordPairing S t δ δ'‖ < expConvergenceRadius p := fun t ht => by
    rw [lieCoordPairing_eq_sum]
    exact ultrametric_norm_sum_lt_of_forall_lt _ _ hom fun x _ => norm_lieCoord_mul_translation_lt_radius S hC1c hC1 hmono hδ hδ' ht x
  have hY0 : Y 0 = 1 := by
    rw [hYT 0 ((mem_smallExponents_iff S).2 (zero_mem _))]
    have : lieCoordPairing S 0 δ δ' = 0 := by simp [lieCoordPairing]
    rw [this, normedFieldExpSeries_zero]
  have hpow : ∀ m : ℕ, Y (m • β) = Y β ^ m := by
    intro m
    induction m with
    | zero => rw [zero_nsmul, hY0, pow_zero]
    | succ m ih =>
      rw [succ_nsmul, hY _ (nsmul_mem hβ m) _ hβ, ih, pow_succ]
  set B := ∑ i, S.rad i * ‖S.lin β i‖ with hBdef
  have hB0 : 0 ≤ B := sum_nonneg fun i _ => mul_nonneg (aedeca_rad_pos S i).le (norm_nonneg _)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hom (by linarith : (0 : ℝ) < B + 1))
    (inv_lt_one_of_one_lt₀ hp1)
  have hsmall : (p ^ N) • β ∈ aedeca_small S := by
    rw [aedeca_mem_small]
    intro i
    rw [linearForm_nsmul]
    simp only
    rw [norm_mul, Nat.cast_pow, norm_pow, S.norm_p]
    have hi : S.rad i * ‖S.lin β i‖ ≤ B := single_le_sum
      (f := fun i => S.rad i * ‖S.lin β i‖)
      (fun i _ => mul_nonneg (aedeca_rad_pos S i).le (norm_nonneg _)) (mem_univ i)
    have hq0 : 0 ≤ ((p : ℝ)⁻¹) ^ N := pow_nonneg (inv_nonneg.2 (by linarith)) _
    calc S.rad i * (((p : ℝ)⁻¹) ^ N * ‖S.lin β i‖) = ((p : ℝ)⁻¹) ^ N * (S.rad i * ‖S.lin β i‖) := by
          ring
      _ ≤ ((p : ℝ)⁻¹) ^ N * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hq0
      _ < expConvergenceRadius p / (B + 1) * (B + 1) := mul_lt_mul_of_pos_right hN (by linarith)
      _ = expConvergenceRadius p := div_mul_cancel₀ _ (by linarith)
  have h1 := hpow (p ^ N)
  rw [hYT _ ((mem_smallExponents_iff S).2 hsmall)] at h1
  have h2 := norm_normedFieldExpSeries S.norm_p (hpair _ hsmall)
  rw [h1, norm_pow] at h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.ne_zero)).1 h2

theorem expSumClassComponent_twist (S : W4Base p Cp G) {C1 : Subfield Cp} (hC1c : IsClosed (C1 : Set Cp)) (hC1 : S.C ≤ C1)
    (hmono : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.TaMonomialOverSubfield S C1) {n : ℕ}
    (hTn : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {δ : Fin (S.d + 1) → Cp} {δ' : Fin S.e → Cp}
    (hδC : ∀ j, δ j ∈ C1) (hδ'C : ∀ l, δ' l ∈ C1)
    (hδ : ∀ j, ‖δ j‖ ≤ ‖S.vr‖ * ‖S.ta j‖) (hδ' : ∀ l, ‖δ' l‖ ≤ ‖S.vr' l‖)
    {Y : padicRationalSpace p S.h → Cp} (hY : ∀ a ∈ S.lat n, ∀ b ∈ S.lat n, Y (a + b) = Y a * Y b)
    (hYT : ∀ t ∈ S.T, Y t = normedFieldExpSeries (lieCoordPairing S t δ δ')) {s : Finset (padicRationalSpace p S.h)}
    (hs : ∀ b ∈ s, b ∈ S.lat n) {a : padicRationalSpace p S.h → Cp} (ha : ∀ b ∈ s, a b ∈ C1)
    {β : padicRationalSpace p S.h} (hβ : β ∈ s.image (classRepresentative S s)) :
    S.gauss (expSumClassComponent S s (fun b => Y b * a b) β) = S.gauss (expSumClassComponent S s a β) := by
  have hom := componentDecomposition_lemma1 (p := p)
  obtain ⟨b0, hb0, hb0β⟩ := mem_image.1 hβ
  have hβs : β ∈ s := hb0β ▸ (classRepresentative_spec S hb0).1
  have hF : ∀ b ∈ s.filter (fun b => classRepresentative S s b = β), b ∈ s ∧ b - β ∈ aedeca_small S := by
    intro b hb
    rw [mem_filter] at hb
    have := (classRepresentative_spec S hb.1).2
    rw [hb.2] at this
    exact ⟨hb.1, this⟩
  set F := s.filter (fun b => classRepresentative S s b = β) with hFdef
  set E : padicRationalSpace p S.h → Cp := fun b => normedFieldExpSeries (lieCoordPairing S (b - β) δ δ') with hEdef
  have hstep : expSumClassComponent S s (fun b => Y b * a b) β = MvPowerSeries.C (Y β) *
      ∑ b ∈ F, MvPowerSeries.C (a b * E b) * S.expLin (S.lin (b - β)) := by
    unfold expSumClassComponent
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨hbs, hbsm⟩ := hF b hb
    have hT := (mem_smallExponents_iff S).2 hbsm
    have hYb : Y b = Y β * E b := by
      have := hY β (hs β hβs) (b - β) (hTn hT)
      rw [add_sub_cancel] at this
      rw [this, hYT _ hT]
    dsimp only
    rw [hYb, map_mul, map_mul, map_mul]
    ring
  have hsm : ∀ b ∈ F, b - β ∈ aedeca_small S := fun b hb => (hF b hb).2
  have hEC : ∀ b ∈ F, a b * E b ∈ C1 := by
    intro b hb
    refine mul_mem (ha b (hF b hb).1) ?_
    refine normedFieldExpSeries_mem_closed_subfield S.norm_p C1 hC1c ?_ ?_
    · rw [lieCoordPairing_eq_sum]
      exact ultrametric_norm_sum_lt_of_forall_lt _ _ hom fun x _ => norm_lieCoord_mul_translation_lt_radius S hC1c hC1 hmono hδ hδ' (hsm b hb) x
    · rw [lieCoordPairing_eq_sum]
      refine sum_mem fun x _ => mul_mem (hC1 (linearFormLieCoords_mem S _ x)) ?_
      cases x with
      | inl j => exact hδC j
      | inr l => exact hδ'C l
  have hEprod : ∀ b ∈ F, a b * E b = a b * ∏ x, normedFieldExpSeries (linearFormLieCoords S (b - β) x *
      lieTranslationVector S δ δ' x) := by
    intro b hb
    rw [hEdef]
    dsimp only
    rw [lieCoordPairing_eq_sum, normedFieldExpSeries_sum S.norm_p _ _ fun x _ =>
      norm_lieCoord_mul_translation_lt_radius S hC1c hC1 hmono hδ hδ' (hsm b hb) x]
  rw [hstep, gaussNorm_C_mul_eq_norm_mul, norm_translationCharacter_eq_one S hC1c hC1 hmono hTn hδ hδ' hY hYT (hs β hβs), one_mul,
    gauss_expSum_eq_expSumGaussNorm S hC1 hmono hEC hsm]
  unfold expSumClassComponent
  rw [← hFdef, gauss_expSum_eq_expSumGaussNorm S hC1 hmono (fun b hb => ha b (hF b hb).1) hsm,
    expSumGaussNorm_congr _ _ hEprod]
  exact expSumGaussNorm_translate_eq S.norm_p (lieCoordRadii_pos S)
    (fun b hb x => linearFormLieCoords_small S hC1 hmono (hsm b hb) x) (lieTranslationVector_le S hδ hδ')

theorem expSum_qnorm_nonneg (S : W4Base p Cp G) (x : S.Ainf) : 0 ≤ S.qnorm x :=
  Real.iInf_nonneg fun _ => Real.iSup_nonneg fun _ =>
    MvPowerSeries.gaussNorm_nonneg _ _ _ (fun a => norm_nonneg a)

theorem quotientNorm_twist_translationCharacter (S : W4Base p Cp G) (hW : W4Norm S) {C1 : Subfield Cp} (hC1c : IsClosed (C1 : Set Cp)) (hC1 : S.C ≤ C1)
    (hmono : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.TaMonomialOverSubfield S C1) {n : ℕ}
    (hTn : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {δ : Fin (S.d + 1) → Cp} {δ' : Fin S.e → Cp}
    (hδC : ∀ j, δ j ∈ C1) (hδ'C : ∀ l, δ' l ∈ C1)
    (hδ : ∀ j, ‖δ j‖ ≤ ‖S.vr‖ * ‖S.ta j‖) (hδ' : ∀ l, ‖δ' l‖ ≤ ‖S.vr' l‖)
    {Y : padicRationalSpace p S.h → Cp} (hY : ∀ a ∈ S.lat n, ∀ b ∈ S.lat n, Y (a + b) = Y a * Y b)
    (hYT : ∀ t ∈ S.T, Y t = normedFieldExpSeries (lieCoordPairing S t δ δ')) (s : Finset (padicRationalSpace p S.h))
    (hs : ∀ b ∈ s, b ∈ S.lat n) (a : padicRationalSpace p S.h → Cp) (ha : ∀ b ∈ s, a b ∈ C1) :
    S.qnorm (∑ b ∈ s, S.mono b (MvPowerSeries.C (Y b * a b))) =
      S.qnorm (∑ b ∈ s, S.mono b (MvPowerSeries.C (a b))) := by
  apply le_antisymm
  · refine quotientNorm_le_of_components_le S s (fun b => Y b * a b) (expSum_qnorm_nonneg S _) fun β hβ => ?_
    rw [expSumClassComponent_twist S hC1c hC1 hmono hTn hδC hδ'C hδ hδ' hY hYT hs ha hβ]
    exact expSumClassComponent_le S hW s a hβ
  · refine quotientNorm_le_of_components_le S s a (expSum_qnorm_nonneg S _) fun β hβ => ?_
    rw [← expSumClassComponent_twist S hC1c hC1 hmono hTn hδC hδ'C hδ hδ' hY hYT hs ha hβ]
    exact expSumClassComponent_le S hW s (fun b => Y b * a b) hβ

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation
