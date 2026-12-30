import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePointWeights.WeightsAtEmbeddings

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Classical Pointwise NumberField
open NumberField DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over Cosets stepWeights IsCMSubfield UnrIn SplitIn sqrtF I1 I2 I3 I4 I5 I6 I7 I8)
open ArtinGaloisProofs.InducedHodgeTateWeightStep ArtinGaloisProofs.InducedRepresentationBreaks
noncomputable section
namespace ArtinGaloisProofs.VertexLabelsAndWeights

section main
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  {d6 : I6 d5} {d7 : I7 d6} {s : Fin p → AbsGaloisRat}

theorem dist_at (cos : Cosets d7.kk d7.frakKCompositumM s) {u : Ideal Zb}
    (hrel : LieOverSamePlace d2.k u d3.v0 ∨ LieOverSamePlace d2.k u d3.v1) {τ : Qb →+* Ql p} (hτ : Ind τ u) :
    (Finset.univ.val.map fun a => wt d7 s (τ.comp (s a : Qb →+* Qb))) = stepWeights d3.b d4.κ := by
  have hpr := inducedPrime_eq hτ
  simp only [wt_comp cos τ]
  have inj := label_vertex_injective cos τ
  rcases hrel with h0 | h1
  · have hK : (prI τ).under (𝓞 d2.k) = d3.v0.under (𝓞 d2.k) := by rw [hpr]; exact h0
    simp only [Phi, if_pos hK]
    by_cases hb : br d7 ((prI τ).under (𝓞 d7.kk)) τ
    · simp only [if_pos hb]
      exact (map_perm inj (fun b => gA d3.b b * d4.κ)).trans (map_mul_eq_stepWeights d3.hb _ (weight_injective₂ _) (neg_le_gA_and_gA_le d3.hb))
    · simp only [if_neg hb]
      exact (map_perm inj (fun b => reflectedWeightShifted d3.b b * d4.κ)).trans
        (map_mul_eq_stepWeights d3.hb _ (reflectedWeightShifted_injective d3.hb) (reflectedWeightShifted_bounds d3.hb))
  · have hK : (prI τ).under (𝓞 d2.k) = d3.v1.under (𝓞 d2.k) := by rw [hpr]; exact h1
    have hK0 : ¬ (prI τ).under (𝓞 d2.k) = d3.v0.under (𝓞 d2.k) := fun e => d3.ne (e.symm.trans hK)
    simp only [Phi, if_neg hK0, if_pos hK]
    by_cases hb : br d7 ((prI τ).under (𝓞 d7.kk)) τ
    · simp only [if_pos hb]
      exact (map_perm inj (fun b => gA d3.b b * d4.κ)).trans (map_mul_eq_stepWeights d3.hb _ (weight_injective₂ _) (neg_le_gA_and_gA_le d3.hb))
    · simp only [if_neg hb]
      exact (map_perm inj (fun b => reflectedWeight d3.b b * d4.κ)).trans
        (map_mul_eq_stepWeights d3.hb _ (reflectedWeight_injective _) (reflectedWeight_bounds d3.hb))

theorem small_at (cos : Cosets d7.kk d7.frakKCompositumM s) {u : Ideal Zb} (hu : Over p u) (h0 : LieOverSamePlace d2.k u d3.v0) :
    ∃ Pv : Ideal Zb, Over p Pv ∧ LieOverSamePlace d7.kk Pv u ∧
      ∀ σ : Qb →+* Ql p, ∀ P, Ind σ P → LieOverSamePlace d7.frakKCompositumM P Pv → wt d7 s σ = -(d3.b * d4.κ : ℤ) := by
  obtain ⟨τ0, hτ0⟩ := (PadicHodge.trans p).ex u hu.1 hu.2
  have hpr := inducedPrime_eq hτ0
  have hβ := base_spec d7 τ0
  set U := (prI τ0).under (𝓞 d7.kk) with hU
  set β := base d7 U with hβd
  let a0 : Fin p := ⟨0, (Fact.out : p.Prime).pos⟩
  have eβ : (prI (β.comp (s a0 : Qb →+* Qb))).under (𝓞 d7.kk) = U := by
    rw [inducedPrime_comp, show ((s a0)⁻¹ • prI β).under (𝓞 d7.kk) = (prI β).under (𝓞 d7.kk) from
      same_smul (inv_mem (cos.1 a0)) _, hβ]
  refine ⟨prI (β.comp (s a0 : Qb →+* Qb)), over_inducedPrime _, ?_, fun σ P hP hs => ?_⟩
  · show (prI (β.comp (s a0 : Qb →+* Qb))).under (𝓞 d7.kk) = u.under (𝓞 d7.kk)
    rw [eβ, hU, hpr]
  · have e1 := inducedPrime_eq hP
    have hv : vx d7 σ = vx d7 (β.comp (s a0 : Qb →+* Qb)) := by unfold vx; rw [e1]; exact hs
    have hUσ : (prI σ).under (𝓞 d7.kk) = U :=
      (samePl_mono (P := prI σ) (P' := prI (β.comp (s a0 : Qb →+* Qb))) (kk_le_kM_subfield d7) hv).trans eβ
    have hKσ : (prI σ).under (𝓞 d2.k) = d3.v0.under (𝓞 d2.k) := by
      have a1 : (prI σ).under (𝓞 d2.k) = (prI τ0).under (𝓞 d2.k) :=
        samePl_mono (P := prI σ) (P' := prI τ0) (baseField_le_extensionField d7) (hUσ.trans hU)
      rw [a1, hpr]; exact h0
    have hl : lab d7 s (vx d7 σ) U = a0 := label_eq_of_vertex_eq cos hv
    unfold wt; rw [hUσ, hKσ, Phi, if_pos rfl, hl]
    split_ifs <;> simp [gA, reflectedWeightShifted, a0]

theorem large_at (cos : Cosets d7.kk d7.frakKCompositumM s) (two : ∀ u : Ideal Zb, Over p u → ∃ m ∈ DecompositionGroupAt u, m ∉ Gal d7.kk)
    {u : Ideal Zb} (hu : Over p u) (hrel : LieOverSamePlace d2.k u d3.v0 ∨ LieOverSamePlace d2.k u d3.v1) (I : Finset (Fin p))
    (h1 : LieOverSamePlace d2.k u d3.v0 → 1 < I.card) (h0 : 0 < I.card) (hlt : I.card < p) :
    ∃ τ : Qb →+* Ql p, Ind τ u ∧ ∃ a ∈ I, ∃ a' ∉ I,
      wt d7 s (τ.comp (s a' : Qb →+* Qb)) < wt d7 s (τ.comp (s a : Qb →+* Qb)) := by
  haveI := finiteDimensional_extensionField d7
  obtain ⟨τ0, hτ0⟩ := (PadicHodge.trans p).ex u hu.1 hu.2
  have hpr0 := inducedPrime_eq hτ0
  have hβ := base_spec d7 τ0
  haveI := (over_inducedPrime (base d7 ((prI τ0).under (𝓞 d7.kk)))).1.isPrime
  haveI := (over_inducedPrime τ0).1.isPrime
  obtain ⟨h, hh, e⟩ := trans_F d7.kk _ _ hβ
  set U := (prI τ0).under (𝓞 d7.kk) with hU
  set β := base d7 U with hβd
  set τ1 := β.comp ((h⁻¹ : AbsGaloisRat) : Qb →+* Qb) with hτ1d
  have hτ1 : Ind τ1 u := by
    have := ind_comp' (inducedPrime_spec β) h⁻¹
    rwa [inv_inv, ← e, hpr0] at this
  obtain ⟨m, hm, hmk⟩ := two u hu
  set τ2 := τ1.comp (m : Qb →+* Qb) with hτ2d
  have hτ2 : Ind τ2 u := by
    have := ind_comp' hτ1 m
    have hm' : m • u = u := hm
    rwa [inv_smul_eq_iff.2 hm'.symm] at this
  have p1 := inducedPrime_eq hτ1
  have p2 := inducedPrime_eq hτ2
  have U1 : (prI τ1).under (𝓞 d7.kk) = U := by rw [p1, hU, hpr0]
  have U2 : (prI τ2).under (𝓞 d7.kk) = U := by rw [p2, hU, hpr0]
  have K1 : (prI τ1).under (𝓞 d2.k) = u.under (𝓞 d2.k) := by rw [p1]
  have K2 : (prI τ2).under (𝓞 d2.k) = u.under (𝓞 d2.k) := by rw [p2]
  have b1 : br d7 U τ1 := fun y => by
    show β (h⁻¹ (y : Qb)) = β y
    rw [gal_iff.1 (inv_mem hh) _ y.2]
  have b2 : ¬ br d7 U τ2 := fun H => hmk (gal_iff.2 fun x hx => τ1.injective (by
    have := H ⟨x, hx⟩
    rw [← b1 ⟨x, hx⟩] at this
    exact this))
  have hv : ∀ a, vx d7 (τ2.comp (s a : Qb →+* Qb)) = vx d7 (τ1.comp (s a : Qb →+* Qb)) := fun a => by
    unfold vx; rw [inducedPrime_comp τ2 (s a), inducedPrime_comp τ1 (s a), p1, p2]
  have W1 : ∀ a, wt d7 s (τ1.comp (s a : Qb →+* Qb)) =
      Phi d7 s (vx d7 (τ1.comp (s a : Qb →+* Qb))) U (u.under (𝓞 d2.k)) True := fun a => by
    rw [wt_comp cos τ1 a, U1, K1, eq_true b1]
  have W2 : ∀ a, wt d7 s (τ2.comp (s a : Qb →+* Qb)) =
      Phi d7 s (vx d7 (τ1.comp (s a : Qb →+* Qb))) U (u.under (𝓞 d2.k)) False := fun a => by
    rw [wt_comp cos τ2 a, U2, K2, eq_false b2, hv a]
  set π : Fin p → Fin p := fun a => lab d7 s (vx d7 (τ1.comp (s a : Qb →+* Qb))) U with hπ
  have inj : Function.Injective π := by
    have := label_vertex_injective cos τ1
    rwa [U1] at this
  have κp : (0 : ℤ) < d4.κ := by exact_mod_cast d4.pos
  obtain ⟨a', ha'⟩ : ∃ a', a' ∉ I := by
    by_contra H
    push Not at H
    have : I = Finset.univ := Finset.eq_univ_of_forall H
    rw [this, Finset.card_univ, Fintype.card_fin] at hlt
    exact lt_irrefl _ hlt
  rcases hrel with hv0 | hv1
  · have hK : u.under (𝓞 d2.k) = d3.v0.under (𝓞 d2.k) := hv0
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (h1 hv0)
    obtain ⟨a, ha, hπa⟩ : ∃ a ∈ I, (π a).val ≠ 0 := by
      by_cases hx0 : (π x).val = 0
      · exact ⟨y, hy, fun hy0 => hxy (inj (Fin.ext (hx0.trans hy0.symm)))⟩
      · exact ⟨x, hx, hx0⟩
    have hne : (π a').val ≠ (π a).val := fun e => ha' ((inj (Fin.ext e)) ▸ ha)
    rcases lt_or_gt_of_ne hne with hl | hg
    · refine ⟨τ1, hτ1, a, ha, a', ha', ?_⟩
      rw [W1, W1]
      simp only [Phi, if_pos hK, if_true]
      show gA d3.b (π a') * d4.κ < gA d3.b (π a) * d4.κ
      have : ((π a').val : ℤ) < (π a).val := by exact_mod_cast hl
      unfold gA
      exact mul_lt_mul_of_pos_right (by linarith) κp
    · refine ⟨τ2, hτ2, a, ha, a', ha', ?_⟩
      rw [W2, W2]
      simp only [Phi, if_pos hK, if_false]
      show reflectedWeightShifted d3.b (π a') * d4.κ < reflectedWeightShifted d3.b (π a) * d4.κ
      have : ((π a).val : ℤ) < (π a').val := by exact_mod_cast hg
      unfold reflectedWeightShifted
      rw [if_neg (by omega : (π a').val ≠ 0), if_neg hπa]
      exact mul_lt_mul_of_pos_right (by linarith) κp
  · have hK1 : u.under (𝓞 d2.k) = d3.v1.under (𝓞 d2.k) := hv1
    have hK0 : ¬ u.under (𝓞 d2.k) = d3.v0.under (𝓞 d2.k) := fun e => d3.ne (e.symm.trans hK1)
    obtain ⟨a, ha⟩ := Finset.card_pos.1 h0
    have hne : (π a').val ≠ (π a).val := fun e => ha' ((inj (Fin.ext e)) ▸ ha)
    rcases lt_or_gt_of_ne hne with hl | hg
    · refine ⟨τ1, hτ1, a, ha, a', ha', ?_⟩
      rw [W1, W1]
      simp only [Phi, if_neg hK0, if_pos hK1, if_true]
      show gA d3.b (π a') * d4.κ < gA d3.b (π a) * d4.κ
      have : ((π a').val : ℤ) < (π a).val := by exact_mod_cast hl
      unfold gA
      exact mul_lt_mul_of_pos_right (by linarith) κp
    · refine ⟨τ2, hτ2, a, ha, a', ha', ?_⟩
      rw [W2, W2]
      simp only [Phi, if_neg hK0, if_pos hK1, if_false]
      show reflectedWeight d3.b (π a') * d4.κ < reflectedWeight d3.b (π a) * d4.κ
      have : ((π a).val : ℤ) < (π a').val := by exact_mod_cast hg
      unfold reflectedWeight
      exact mul_lt_mul_of_pos_right (by linarith) κp

end main

theorem of_split (hCM : CompositumIsCMField) (hU : UnrAll) (hC : CosAll) (hT : TwoAll) : ArtinGalois.BNodes13.SpreadWeightsExist := by
  unfold ArtinGalois.BNodes13.SpreadWeightsExist
  intro hB p hp d1 d2 d3 d4 d5 d6 d7
  obtain ⟨s, cos⟩ := hC p d1 d2 d3 d4 d5 d6 d7
  have hE : ∃ a : ℚ, a < 0 ∧ d2.E = sqrtF a ∧ ¬ ∃ b : ℚ, b ^ 2 = a :=
    ⟨-(d2.q1 : ℚ), by linarith [prime_pos d2.prime.1], rfl,
      fun ⟨b, hb⟩ => by nlinarith [sq_nonneg b, prime_pos d2.prime.1]⟩
  have hsp : SplitIn d2.E p := fun P hP hpP g hg σ x hx =>
    d3.split P hP hpP g hg σ x ((le_sup_left : d2.E ≤ d2.E ⊔ sqrtF (-(d2.q2 : ℚ))) hx)
  have hEk : d2.E ≤ d2.k := le_sup_left.trans le_sup_left
  have hEkM : d2.E ≤ d7.frakKCompositumM := hEk.trans ((baseField_le_extensionField d7).trans (kk_le_kM_subfield d7))
  have hψ := hB p d2.E d3.j d3.ge7 hE hsp d7.frakKCompositumM hEkM (finiteDimensional_compositum d7) (hCM p d1 d2 d3 d4 d5 d6 d7)
    (hU p d1 d2 d3 d4 d5 d6 d7) (wt d7 s) (fun σ σ' h => wt_congr d7 s h)
  have sm := small_at (d4 := d4) cos d7.hfv.1 d7.hfv.2
  exact ⟨{ w := wt d7 s
           weightEqOfRestrictEq := fun σ σ' h => wt_congr d7 s h
           s := s
           cos := cos
           dist := fun u hu hrel τ hτ => dist_at cos hrel hτ
           small := fun u hu h0 => small_at cos hu h0
           large := fun u hu hrel I h1 h0 hlt =>
             large_at cos (hT p d1 d2 d3 d4 d5 d6 d7) hu hrel I h1 h0 hlt
           Pv := sm.choose
           hPv := sm.choose_spec
           ψ := hψ.choose
           hψ := hψ.choose_spec }⟩

end ArtinGaloisProofs.VertexLabelsAndWeights
