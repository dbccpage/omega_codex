import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.CellBoundOnGroups.IntermediateStatements

namespace AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem locallyConstant_finset_sum_apply {X : Type} [TopologicalSpace X] (s : Finset ℕ)
    (G : ℕ → LocallyConstant X ℂ_[p]) (x : X) : (∑ t ∈ s, G t) x = ∑ t ∈ s, G t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LocallyConstant.add_apply, ih]

section Chart
variable {F : Type} [Group F] [TopologicalSpace F] {Q : Dist p F} {V : Subgroup F} {h : ℕ}
  {π : F → Lat p (Fin h)} {μ : Dist p (Lat p (Fin h))}

def chartLevelSubgroup (hc : IsAbelianisationChart p Q V h π μ) (k : ℕ) : Subgroup F where
  carrier := NN p k V
  one_mem' := (hc.2.2.2.2.1 k 1).2 ⟨V.one_mem, fun i => by
    rw [abelianisationChart_one p hc]; simp⟩
  mul_mem' := fun ha hb => abelianisationChart_mul_mem_NN p Q V h π μ hc ha hb
  inv_mem' := by
    intro a ha
    obtain ⟨haV, ha2⟩ := (hc.2.2.2.2.1 k a).1 ha
    refine (hc.2.2.2.2.1 k a⁻¹).2 ⟨V.inv_mem haV, fun i => ?_⟩
    rw [abelianisationChart_inv p hc haV, Pi.neg_apply, norm_neg]
    exact ha2 i

theorem mem_chartLevelSubgroup_iff (hc : IsAbelianisationChart p Q V h π μ) (k : ℕ) (x : F) :
    x ∈ chartLevelSubgroup p hc k ↔ x ∈ NN p k V := Iff.rfl

theorem exists_indicator_coset_NN (hc : IsAbelianisationChart p Q V h π μ) {d : F} (hd : d ∈ V) (k : ℕ) :
    ∃ g1 : LocallyConstant F ℂ_[p], IsInd p g1 {y | d⁻¹ * y ∈ NN p k V} := by
  classical
  let g : LocallyConstant (Lat p (Fin h)) ℂ_[p] :=
    LocallyConstant.charFn ℂ_[p] (cell_clopen p k (π d))
  have hg : IsInd p g (cell p k (π d)) := fun x =>
    ⟨fun hx => (LocallyConstant.charFn_eq_one ℂ_[p] x _).2 hx,
      fun hx => (LocallyConstant.charFn_eq_zero ℂ_[p] x _).2 hx⟩
  obtain ⟨g1, hg1, -⟩ := abelianisationChart_cell_mass_eq_index_mul p Q V h π μ hc hd k g hg
  exact ⟨g1, hg1⟩

theorem isOpen_chartLevelSubgroup (hc : IsAbelianisationChart p Q V h π μ) (k : ℕ) :
    IsOpen ((chartLevelSubgroup p hc k : Subgroup F) : Set F) := by
  obtain ⟨g1, hg1⟩ := exists_indicator_coset_NN p hc V.one_mem k
  have e : ((chartLevelSubgroup p hc k : Subgroup F) : Set F) = {x | g1 x = 1} := by
    ext x
    simp only [SetLike.mem_coe, mem_chartLevelSubgroup_iff, Set.mem_ofPred_eq]
    constructor
    · intro hx
      exact (hg1 x).1 (by simpa using hx)
    · intro hx
      by_contra hn
      have := (hg1 x).2 (by simpa using hn)
      rw [hx] at this
      exact one_ne_zero this
  rw [e]
  exact g1.isLocallyConstant.isOpen_fiber 1

theorem mem_normalizer_chartLevelSubgroup (hc : IsAbelianisationChart p Q V h π μ) (k : ℕ) {w : F} (hw : w ∈ V) :
    w ∈ Subgroup.normalizer ((chartLevelSubgroup p hc k : Subgroup F) : Set F) := by
  rw [Subgroup.mem_set_normalizer_iff]
  intro n
  simp only [SetLike.mem_coe, mem_chartLevelSubgroup_iff, hc.2.2.2.2.1]
  have key : ∀ n ∈ V, π (w * n * w⁻¹) = π n := by
    intro n hn
    rw [hc.1 _ (V.mul_mem hw hn) _ (V.inv_mem hw), hc.1 _ hw _ hn, abelianisationChart_inv p hc hw]
    abel
  constructor
  · rintro ⟨hn, h2⟩
    exact ⟨V.mul_mem (V.mul_mem hw hn) (V.inv_mem hw), fun i => by rw [key n hn]; exact h2 i⟩
  · rintro ⟨hn, h2⟩
    have hnV : n ∈ V := by
      have := V.mul_mem (V.mul_mem (V.inv_mem hw) hn) hw
      simpa [mul_assoc] using this
    exact ⟨hnV, fun i => by rw [← key n hnV]; exact h2 i⟩

theorem pow_inv_mul_mem_NN_iff (hc : IsAbelianisationChart p Q V h π μ) {w : F} (hw : w ∈ V) (k b : ℕ) (x : F) :
    (w ^ b)⁻¹ * x ∈ NN p k V ↔ x ∈ V ∧ ∀ i, ‖π x i - (b : ℤ_[p]) * π w i‖ ≤ InvPrimePow₂ p k := by
  rw [abelianisationChart_inv_mul_mem_NN_iff p Q V h π μ hc (V.pow_mem hw b) k x, abelianisationChart_pow p hc hw b]
  simp [cell, InvPrimePow₂]

end Chart

theorem one_add_sq_mul_coprime (t : ℕ) : (1 + p ^ 2 * t).Coprime p := by
  have e : 1 + p ^ 2 * t = 1 + p * (p * t) := by ring
  rw [e]
  exact (Nat.coprime_add_mul_left_left 1 p (p * t)).2 (Nat.coprime_one_left p)

theorem one_add_sq_mul_mem_U2 (t : ℕ) : (((1 + p ^ 2 * t : ℕ) : ℕ) : ℤ_[p]) ∈ U2 p := by
  rw [U2_iff]
  push_cast
  rw [add_sub_cancel_left, norm_mul, norm_prime_pow_eq_invPrimePow]
  exact mul_le_of_le_one_right (Pn_pos₂ p 2).le (PadicInt.norm_le_one _)

theorem eq_of_norm_sub_one_add_sq_mul_le {k t t' : ℕ} (hk : 2 ≤ k) (ht : t < p ^ (k - 2)) (ht' : t' < p ^ (k - 2))
    (a c : ℤ_[p]) (hc : ‖c‖ = 1) (h1 : ‖a - ((1 + p ^ 2 * t : ℕ) : ℤ_[p]) * c‖ ≤ InvPrimePow₂ p k)
    (h2 : ‖a - ((1 + p ^ 2 * t' : ℕ) : ℤ_[p]) * c‖ ≤ InvPrimePow₂ p k) : t = t' := by
  have e : ((1 + p ^ 2 * t : ℕ) : ℤ_[p]) * c - ((1 + p ^ 2 * t' : ℕ) : ℤ_[p]) * c =
      (a - ((1 + p ^ 2 * t' : ℕ) : ℤ_[p]) * c) - (a - ((1 + p ^ 2 * t : ℕ) : ℤ_[p]) * c) := by
    ring
  have h3 : ‖((1 + p ^ 2 * t : ℕ) : ℤ_[p]) * c - ((1 + p ^ 2 * t' : ℕ) : ℤ_[p]) * c‖ ≤ InvPrimePow₂ p k := by
    rw [e, sub_eq_add_neg]
    refine (PadicInt.nonarchimedean _ _).trans (max_le h2 ?_)
    rw [norm_neg]; exact h1
  have e2 : ((1 + p ^ 2 * t : ℕ) : ℤ_[p]) * c - ((1 + p ^ 2 * t' : ℕ) : ℤ_[p]) * c =
      (p : ℤ_[p]) ^ 2 * (((t : ℤ) - t' : ℤ) : ℤ_[p]) * c := by
    push_cast; ring
  rw [e2, norm_mul, norm_mul, hc, mul_one, norm_prime_pow_eq_invPrimePow] at h3
  have hk2 : InvPrimePow₂ p k = InvPrimePow₂ p 2 * InvPrimePow₂ p (k - 2) := by
    rw [← Pn_add]; congr 1; omega
  rw [hk2] at h3
  have h4 : ‖(((t : ℤ) - t' : ℤ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-((k - 2 : ℕ) : ℤ)) :=
    le_of_mul_le_mul_left h3 (Pn_pos₂ p 2)
  have hd := PadicInt.norm_int_le_pow_iff_dvd.1 h4
  have hz : (t : ℤ) - t' = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hd
    have a1 : ((t : ℕ) : ℤ) < ((p ^ (k - 2) : ℕ) : ℤ) := by exact_mod_cast ht
    have a2 : ((t' : ℕ) : ℤ) < ((p ^ (k - 2) : ℕ) : ℤ) := by exact_mod_cast ht'
    push_cast at a1 a2
    rw [abs_lt]; constructor <;> linarith
  omega

theorem exists_lt_norm_sub_one_add_sq_mul_le {k : ℕ} (hk : 2 ≤ k) {β : ℤ_[p]} (hβ : β ∈ U2 p) :
    ∃ t < p ^ (k - 2), ‖β - ((1 + p ^ 2 * t : ℕ) : ℤ_[p])‖ ≤ InvPrimePow₂ p k := by
  have h1 : β - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ 2} :=
    ((β - 1).norm_le_pow_iff_mem_span_pow 2).1 ((U2_iff p β).1 hβ)
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 h1
  refine ⟨PadicInt.appr s (k - 2), PadicInt.appr_lt s (k - 2), ?_⟩
  have e : β - ((1 + p ^ 2 * PadicInt.appr s (k - 2) : ℕ) : ℤ_[p]) =
      (p : ℤ_[p]) ^ 2 * (s - (PadicInt.appr s (k - 2) : ℤ_[p])) := by
    push_cast
    have : β = 1 + s * (p : ℤ_[p]) ^ 2 := by rw [hs]; ring
    rw [this]; ring
  rw [e, norm_mul, norm_prime_pow_eq_invPrimePow]
  have hk2 : InvPrimePow₂ p k = InvPrimePow₂ p 2 * InvPrimePow₂ p (k - 2) := by
    rw [← Pn_add]; congr 1; omega
  rw [hk2]
  exact mul_le_mul_of_nonneg_left (norm_sub_appr_le_invPrimePow p s (k - 2)) (Pn_pos₂ p 2).le

theorem SumP_thm : cosetUnionMassFormula p := by
  intro F _ _ _ _ Q V h π μ hPow _ hc k w hk hw hprim fU g hfU hg
  classical
  obtain ⟨i0, hi0⟩ := hprim
  have hNo := isOpen_chartLevelSubgroup p hc k
  have hwN := mem_normalizer_chartLevelSubgroup p hc k hw
  choose G hG using fun t : ℕ => exists_indicator_coset_NN p hc (V.pow_mem hw (1 + p ^ 2 * t)) k
  have hQ : ∀ t, Q (G t) = Q g := fun t =>
    hPow (chartLevelSubgroup p hc k) hNo w hwN (1 + p ^ 2 * t) (one_add_sq_mul_coprime p t) g (G t) hg (hG t)
  have hwb : ∀ i, ‖π w i‖ ≤ 1 := fun i => PadicInt.norm_le_one _
  have hsum : fU = ∑ t ∈ Finset.range (p ^ (k - 2)), G t := by
    ext x
    rw [locallyConstant_finset_sum_apply]
    by_cases hx : x ∈ {x | x ∈ V ∧ ∃ β ∈ U2 p, ∀ i, ‖π x i - β * π w i‖ ≤ InvPrimePow₂ p k}
    · rw [(hfU x).1 hx]
      obtain ⟨hxV, β, hβ, hβx⟩ := hx
      obtain ⟨t0, ht0, ht0β⟩ := exists_lt_norm_sub_one_add_sq_mul_le p hk hβ
      have hin : ∀ i, ‖π x i - ((1 + p ^ 2 * t0 : ℕ) : ℤ_[p]) * π w i‖ ≤ InvPrimePow₂ p k := by
        intro i
        have e : π x i - ((1 + p ^ 2 * t0 : ℕ) : ℤ_[p]) * π w i =
            (π x i - β * π w i) + (β - ((1 + p ^ 2 * t0 : ℕ) : ℤ_[p])) * π w i := by ring
        rw [e]
        refine (PadicInt.nonarchimedean _ _).trans (max_le (hβx i) ?_)
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hwb i)).trans ht0β
      rw [Finset.sum_eq_single t0]
      · exact ((hG t0 x).1 ((pow_inv_mul_mem_NN_iff p hc hw k _ x).2 ⟨hxV, hin⟩)).symm
      · intro t ht htne
        apply (hG t x).2
        intro hxt
        obtain ⟨-, hxt2⟩ := (pow_inv_mul_mem_NN_iff p hc hw k _ x).1 hxt
        exact htne (eq_of_norm_sub_one_add_sq_mul_le p hk (Finset.mem_range.1 ht) ht0 _ _ hi0 (hxt2 i0) (hin i0))
      · intro h0; exact absurd (Finset.mem_range.2 ht0) h0
    · rw [(hfU x).2 hx]
      symm
      apply Finset.sum_eq_zero
      intro t _
      apply (hG t x).2
      intro hxt
      obtain ⟨hxV, hxt2⟩ := (pow_inv_mul_mem_NN_iff p hc hw k _ x).1 hxt
      exact hx ⟨hxV, _, one_add_sq_mul_mem_U2 p t, hxt2⟩
  rw [hsum, map_sum, Finset.sum_congr rfl (fun t _ => hQ t), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

end
end AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
