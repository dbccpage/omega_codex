import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslationPolynomialStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.Main

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.F2Asm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation Finset

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def isNormPreservingTranslation (S : W4Base p Cp G) (C1 : Subfield Cp) (δ : Fin (S.d + 1) → Cp)
    (δ' : Fin S.e → Cp) : Prop :=
  (∀ t ∈ aedeca_small S, ‖lieCoordPairing S t δ δ'‖ < expConvergenceRadius p) ∧
  ∀ (F : Finset (padicRationalSpace p S.h)) (t : padicRationalSpace p S.h → padicRationalSpace p S.h) (a : padicRationalSpace p S.h → Cp),
    (∀ b ∈ F, t b ∈ aedeca_small S) → (∀ b ∈ F, a b ∈ C1) →
    S.gauss (∑ b ∈ F, MvPowerSeries.C (a b * normedFieldExpSeries (lieCoordPairing S (t b) δ δ')) *
        S.expLin (S.lin (t b))) =
      S.gauss (∑ b ∈ F, MvPowerSeries.C (a b) * S.expLin (S.lin (t b)))

theorem norm_character_eq_one_of_mem_lat (S : W4Base p Cp G) {n : ℕ} {δ : Fin (S.d + 1) → Cp} {δ' : Fin S.e → Cp}
    (hpair : ∀ t ∈ aedeca_small S, ‖lieCoordPairing S t δ δ'‖ < expConvergenceRadius p)
    {Y : padicRationalSpace p S.h → Cp} (hY : ∀ a ∈ S.lat n, ∀ b ∈ S.lat n, Y (a + b) = Y a * Y b)
    (hYT : ∀ t ∈ S.T, Y t = normedFieldExpSeries (lieCoordPairing S t δ δ')) {β : padicRationalSpace p S.h}
    (hβ : β ∈ S.lat n) : ‖Y β‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hom := componentDecomposition_lemma1 (p := p)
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

theorem comp_twist (S : W4Base p Cp G) {C1 : Subfield Cp} (hC1c : IsClosed (C1 : Set Cp)) (hC1 : S.C ≤ C1)
    {n : ℕ}
    (hTn : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {δ : Fin (S.d + 1) → Cp} {δ' : Fin S.e → Cp}
    (hδC : ∀ j, δ j ∈ C1) (hδ'C : ∀ l, δ' l ∈ C1) (hG : isNormPreservingTranslation S C1 δ δ')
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
    refine normedFieldExpSeries_mem_closed_subfield S.norm_p C1 hC1c (hG.1 _ (hsm b hb)) ?_
    rw [lieCoordPairing_eq_sum]
    refine sum_mem fun x _ => mul_mem (hC1 (linearFormLieCoords_mem S _ x)) ?_
    cases x with
    | inl j => exact hδC j
    | inr l => exact hδ'C l
  rw [hstep, gaussNorm_C_mul_eq_norm_mul, norm_character_eq_one_of_mem_lat S hG.1 hY hYT (hs β hβs), one_mul]
  unfold expSumClassComponent
  rw [← hFdef]
  exact hG.2 F (fun b => b - β) a hsm fun b hb => ha b (hF b hb).1

theorem qnorm_twist (S : W4Base p Cp G) (hW : W4Norm S) {C1 : Subfield Cp} (hC1c : IsClosed (C1 : Set Cp)) (hC1 : S.C ≤ C1)
    {n : ℕ}
    (hTn : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {δ : Fin (S.d + 1) → Cp} {δ' : Fin S.e → Cp}
    (hδC : ∀ j, δ j ∈ C1) (hδ'C : ∀ l, δ' l ∈ C1) (hG : isNormPreservingTranslation S C1 δ δ')
    {Y : padicRationalSpace p S.h → Cp} (hY : ∀ a ∈ S.lat n, ∀ b ∈ S.lat n, Y (a + b) = Y a * Y b)
    (hYT : ∀ t ∈ S.T, Y t = normedFieldExpSeries (lieCoordPairing S t δ δ')) (s : Finset (padicRationalSpace p S.h))
    (hs : ∀ b ∈ s, b ∈ S.lat n) (a : padicRationalSpace p S.h → Cp) (ha : ∀ b ∈ s, a b ∈ C1) :
    S.qnorm (∑ b ∈ s, S.mono b (MvPowerSeries.C (Y b * a b))) =
      S.qnorm (∑ b ∈ s, S.mono b (MvPowerSeries.C (a b))) := by
  apply le_antisymm
  · refine quotientNorm_le_of_components_le S s (fun b => Y b * a b) (expSum_qnorm_nonneg S _) fun β hβ => ?_
    rw [comp_twist S hC1c hC1 hTn hδC hδ'C hG hY hYT hs ha hβ]
    exact expSumClassComponent_le S hW s a hβ
  · refine quotientNorm_le_of_components_le S s a (expSum_qnorm_nonneg S _) fun β hβ => ?_
    rw [← comp_twist S hC1c hC1 hTn hδC hδ'C hG hY hYT hs ha hβ]
    exact expSumClassComponent_le S hW s (fun b => Y b * a b) hβ

theorem qnorm_groupRingToAinf_groupRingTwistHom (S : W4Base p Cp G) (hW : W4Norm S) {C1 : Subfield Cp}
    (hC1c : IsClosed (C1 : Set Cp)) (hC1 : S.C ≤ C1)
    {n : ℕ} (hTn : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {δ : Fin (S.d + 1) → Cp}
    {δ' : Fin S.e → Cp} (hδC : ∀ j, δ j ∈ C1) (hδ'C : ∀ l, δ' l ∈ C1) (hG : isNormPreservingTranslation S C1 δ δ')
    {Y : padicRationalSpace p S.h → Cp} (hY : ∀ a ∈ S.lat n, ∀ b ∈ S.lat n, Y (a + b) = Y a * Y b)
    (hYT : ∀ t ∈ S.T, Y t = normedFieldExpSeries (lieCoordPairing S t δ δ')) (hY0 : Y 0 = 1)
    (d : AddMonoidAlgebra Cp (S.lat n)) (hd : ∀ b, d.coeff b ∈ C1) :
    S.qnorm (groupRingToAinf S n (groupRingTwistHom S n Y hY hY0 d)) = S.qnorm (groupRingToAinf S n d) := by
  set u := d.coeff.support with hu
  set A : padicRationalSpace p S.h → Cp := fun v => if h : v ∈ S.lat n then d.coeff ⟨v, h⟩ else 0 with hA
  have hAb : ∀ b : S.lat n, A b = d.coeff b := fun b => by
    rw [hA]; dsimp only; rw [dif_pos b.2]
  have e1 : groupRingToAinf S n d =
      ∑ v ∈ u.map (Function.Embedding.subtype _), S.mono v (MvPowerSeries.C (A v)) := by
    conv_lhs => rw [addMonoidAlgebra_eq_sum_single_coeff d]
    rw [map_sum, sum_map]
    refine sum_congr rfl fun b _ => ?_
    rw [groupRingToAinf_single, Function.Embedding.subtype_apply, hAb]
  have e2 : groupRingToAinf S n (groupRingTwistHom S n Y hY hY0 d) =
      ∑ v ∈ u.map (Function.Embedding.subtype _), S.mono v (MvPowerSeries.C (Y v * A v)) := by
    conv_lhs => rw [addMonoidAlgebra_eq_sum_single_coeff d]
    rw [map_sum, map_sum, sum_map]
    refine sum_congr rfl fun b _ => ?_
    rw [groupRingTwistHom_single, groupRingToAinf_single, Function.Embedding.subtype_apply, hAb, mul_comm]
  rw [e1, e2]
  refine qnorm_twist S hW hC1c hC1 hTn hδC hδ'C hG hY hYT _ ?_ A ?_
  · intro v hv
    obtain ⟨b, _, rfl⟩ := mem_map.1 hv
    exact b.2
  · intro v _
    rw [hA]
    dsimp only
    split_ifs
    · exact hd _
    · exact zero_mem _

theorem F2_good (S : W4Base p Cp G) (hW : W4Norm S) {C1 : Subfield Cp}
    (hC1c : IsClosed (C1 : Set Cp)) (hC1 : S.C ≤ C1) {n : ℕ}
    (hTn : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {δ : Fin (S.d + 1) → Cp} {δ' : Fin S.e → Cp}
    (hδC : ∀ j, δ j ∈ C1) (hδ'C : ∀ l, δ' l ∈ C1) (hG : isNormPreservingTranslation S C1 δ δ')
    {Y : padicRationalSpace p S.h → Cp} (hY : ∀ a ∈ S.lat n, ∀ b ∈ S.lat n, Y (a + b) = Y a * Y b)
    (hYT : ∀ t ∈ S.T, Y t = normedFieldExpSeries (lieCoordPairing S t δ δ')) (s : Finset (padicRationalSpace p S.h))
    (cf : padicRationalSpace p S.h → Cp) (hs : ∀ b ∈ s, b ∈ S.lat n) (hcf : ∀ b ∈ s, cf b ∈ C1) :
    S.snorm (∑ b ∈ s, S.mono b (MvPowerSeries.C (Y b * cf b))) =
      S.snorm (∑ b ∈ s, S.mono b (MvPowerSeries.C (cf b))) := by
  have hY0 : Y 0 = 1 := translationCharacter_zero_eq_one S hYT
  obtain ⟨c, hc⟩ : ∃ c : AddMonoidAlgebra Cp (S.lat n),
      c = ∑ b ∈ s.subtype (· ∈ S.lat n), AddMonoidAlgebra.single b (cf b) := ⟨_, rfl⟩
  have hsub : ∀ f : padicRationalSpace p S.h → S.Ainf,
      ∑ b ∈ s.subtype (· ∈ S.lat n), f b = ∑ b ∈ s, f b := by
    intro f
    rw [sum_subtype_eq_sum_filter, filter_true_of_mem hs]
  have hx : ∑ b ∈ s, S.mono b (MvPowerSeries.C (cf b)) = groupRingToAinf S n c := by
    rw [hc, map_sum]
    simp_rw [groupRingToAinf_single]
    exact (hsub fun b => S.mono b (MvPowerSeries.C (cf b))).symm
  have hx' : ∑ b ∈ s, S.mono b (MvPowerSeries.C (Y b * cf b)) =
      groupRingToAinf S n (groupRingTwistHom S n Y hY hY0 c) := by
    rw [hc, map_sum, map_sum]
    simp_rw [groupRingTwistHom_single, groupRingToAinf_single, mul_comm (cf _)]
    exact (hsub fun b => S.mono b (MvPowerSeries.C (Y b * cf b))).symm
  have hcr : c ∈ (AddMonoidAlgebra.mapRingHom (S.lat n) C1.subtype).range := by
    rw [hc]
    refine sum_mem fun b hb => ⟨AddMonoidAlgebra.single b ⟨cf b, hcf b (mem_subtype.1 hb)⟩, ?_⟩
    simp
  have hcoef : ∀ d ∈ (AddMonoidAlgebra.mapRingHom (S.lat n) C1.subtype).range, ∀ b,
      d.coeff b ∈ C1 := by
    rintro d ⟨d0, rfl⟩ b
    rw [AddMonoidAlgebra.coeff_mapRingHom]
    exact (d0.coeff b).2
  unfold W4Base.snorm
  rw [hx, hx']
  refine iInf_congr fun k => ?_
  rw [← map_pow, ← map_pow, ← map_pow,
    qnorm_groupRingToAinf_groupRingTwistHom S hW hC1c hC1 hTn hδC hδ'C hG hY hYT hY0 _ (hcoef _ (pow_mem hcr _))]

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.F2Asm
