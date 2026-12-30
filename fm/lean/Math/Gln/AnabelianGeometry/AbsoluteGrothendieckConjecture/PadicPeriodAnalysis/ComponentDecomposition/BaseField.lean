import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormalFormUniqueness

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem C_isAlgClosed : IsAlgClosed S.C :=
  IsAlgClosed.of_exists_root _ fun P _ hirr => S.C_algClosed P (Irreducible.natDegree_pos hirr)

@[reducible] def baseFieldNontriviallyNormed : NontriviallyNormedField S.C :=
  { (inferInstance : NormedField S.C) with
    non_trivial := by
      obtain ⟨π, hπ, h0, h1, _⟩ := S.K'_discrete
      refine ⟨⟨π⁻¹, S.C.inv_mem (S.K'_le_C hπ)⟩, ?_⟩
      show 1 < ‖π⁻¹‖
      rw [norm_inv]
      exact one_lt_inv₀ h0 |>.mpr h1 }

theorem norm_one_sub_root (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {η : Cp} {N : ℕ} (hN : ¬ p ∣ N) (hN0 : 0 < N)
    (hη : η ^ N = 1) (hη1 : η ≠ 1) : ‖1 - η‖ = 1 := by
  have hp : (p : ℕ).Prime := Fact.out
  have hnη : ‖η‖ = 1 := by
    have : ‖η‖ ^ N = 1 := by rw [← norm_pow, hη, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN0.ne').mp this
  have hle : ‖1 - η‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max 1 (-η)).trans ?_
    simp [hnη]
  have hsum : ∑ j ∈ Finset.range N, η ^ j = 0 := by
    rw [geom_sum_eq hη1, hη, sub_self, zero_div]
  have hN' : (N : Cp) = ∑ j ∈ Finset.range N, (1 - η ^ j) := by
    rw [Finset.sum_sub_distrib, hsum, sub_zero]; simp
  have hterm : ∀ j, ‖1 - η ^ j‖ ≤ ‖1 - η‖ := by
    intro j
    have : 1 - η ^ j = (1 - η) * ∑ i ∈ Finset.range j, η ^ i := by
      rw [mul_comm, ← neg_sub η 1, mul_neg, geom_sum_mul, neg_sub]
    rw [this, norm_mul]
    have hs : ‖∑ i ∈ Finset.range j, η ^ i‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
        rw [norm_pow, hnη, one_pow]
    calc ‖1 - η‖ * ‖∑ i ∈ Finset.range j, η ^ i‖ ≤ ‖1 - η‖ * 1 :=
          mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ = ‖1 - η‖ := mul_one _
  have hNorm : ‖(N : Cp)‖ = 1 := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_norm_coprime hpC hN
  have : ‖(N : Cp)‖ ≤ ‖1 - η‖ := by
    rw [hN']
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun j _ => hterm j
  linarith

theorem norm_sub_rootsOfUnity_eq_one_of_not_dvd (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {N : ℕ} (hN : ¬ p ∣ N) (hN0 : 0 < N)
    {ζ ζ' : Cp} (hζ : ζ ^ N = 1) (hζ' : ζ' ^ N = 1) (hne : ζ ≠ ζ') : ‖ζ - ζ'‖ = 1 := by
  have hn' : ‖ζ'‖ = 1 := by
    have : ‖ζ'‖ ^ N = 1 := by rw [← norm_pow, hζ', norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN0.ne').mp this
  have hζ'0 : ζ' ≠ 0 := by intro h; rw [h, norm_zero] at hn'; exact zero_ne_one hn'
  set η := ζ * ζ'⁻¹ with hη
  have hηN : η ^ N = 1 := by rw [hη, mul_pow, inv_pow, hζ, hζ', inv_one, mul_one]
  have hη1 : η ≠ 1 := by
    intro h; apply hne
    have := congrArg (· * ζ') h
    simpa [hη, hζ'0] using this
  have h := norm_one_sub_root hpC hN hN0 hηN hη1
  have : ζ - ζ' = -(ζ' * (1 - η)) := by
    rw [hη]; field_simp; ring
  rw [this, norm_neg, norm_mul, hn', h, one_mul]

theorem exists_mem_baseField_residue_avoiding_finset : ∀ T : Finset Cp, ∃ x ∈ S.C, ‖x‖ ≤ 1 ∧ ∀ s ∈ T, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖ := by
  classical
  intro T
  have := C_isAlgClosed S
  have hp : p.Prime := Fact.out
  set N : ℕ := p * T.card + 1 with hNdef
  have hN0 : 0 < N := Nat.succ_pos _
  have hN : ¬ p ∣ N := by
    intro h
    have h2 : p ∣ p * T.card := dvd_mul_right p _
    have := (Nat.dvd_add_right h2).mp h
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  set P : (S.C)[X] := X ^ N - Polynomial.C 1 with hP
  have hNC : ((N : ℕ) : S.C) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  have hsep : P.Separable := separable_X_pow_sub_C (1 : S.C) hNC one_ne_zero
  have hdeg : P.natDegree = N := natDegree_X_pow_sub_C
  set R := P.roots.toFinset with hR
  have hcard : R.card = N := by
    rw [hR, Multiset.toFinset_card_of_nodup (nodup_roots hsep), ← hdeg]
    exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  have hroot : ∀ ζ ∈ R, ((ζ : Cp)) ^ N = 1 := by
    intro ζ hζ
    rw [hR, Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero hN0 1)] at hζ
    have h := hζ.eq_zero
    simp only [eval_sub, eval_pow, eval_X, eval_C] at h
    have : ζ ^ N = 1 := sub_eq_zero.mp h
    exact_mod_cast congrArg (fun z : S.C => (z : Cp)) this
  set B := T.biUnion fun s => R.filter fun ζ : S.C => ‖s‖ ≤ 1 ∧ ‖(ζ : Cp) - s‖ < 1 with hB
  have hBcard : B.card ≤ T.card := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ s ∈ T, (R.filter fun ζ : S.C => ‖s‖ ≤ 1 ∧ ‖(ζ : Cp) - s‖ < 1).card ≤ ∑ _s ∈ T, 1 := by
          refine Finset.sum_le_sum fun s _ => Finset.card_le_one.mpr ?_
          intro ζ hζ ζ' hζ'
          rw [Finset.mem_filter] at hζ hζ'
          by_contra hne
          have hd := norm_sub_rootsOfUnity_eq_one_of_not_dvd S.norm_p hN hN0 (hroot ζ hζ.1) (hroot ζ' hζ'.1)
            (fun h => hne (Subtype.ext h))
          have h1 : ‖(ζ : Cp) - ζ'‖ < 1 := by
            have : (ζ : Cp) - ζ' = ((ζ : Cp) - s) + (s - ζ') := by ring
            rw [this]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hζ.2.2 ?_)
            rw [← norm_neg, neg_sub]; exact hζ'.2.2
          linarith
      _ = T.card := by simp
  have hTN : T.card < N := by
    rw [hNdef]; have := hp.one_lt; nlinarith
  have hlt : B.card < R.card := by rw [hcard]; omega
  obtain ⟨ζ, hζR, hζB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨ζ, ζ.2, ?_, ?_⟩
  · have h := hroot ζ hζR
    have : ‖(ζ : Cp)‖ ^ N = 1 := by rw [← norm_pow, h, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hN0.ne').mp this).le
  · intro s hs hs1
    by_contra hlt'
    push Not at hlt'
    apply hζB
    rw [hB, Finset.mem_biUnion]
    exact ⟨s, hs, Finset.mem_filter.mpr ⟨hζR, hs1, hlt'⟩⟩

theorem exists_residue_avoiding_finset_of_le (C1 : Subfield Cp) (hC1 : S.C ≤ C1) :
    ∀ T : Finset C1, ∃ x : C1, ‖x‖ ≤ 1 ∧ ∀ s ∈ T, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖ := by
  classical
  intro T
  obtain ⟨x, hx, hx1, hxs⟩ := exists_mem_baseField_residue_avoiding_finset S (T.image (fun s : C1 => (s : Cp)))
  refine ⟨⟨x, hC1 hx⟩, hx1, fun s hs hs1 => ?_⟩
  exact hxs (s : Cp) (Finset.mem_image_of_mem _ hs) hs1

theorem baseField_exists_residue_avoiding_finset : ∀ T : Finset S.C, ∃ x : S.C, ‖x‖ ≤ 1 ∧ ∀ s ∈ T, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖ :=
  exists_residue_avoiding_finset_of_le S S.C le_rfl

@[reducible] def subfieldNontriviallyNormed (C1 : Subfield Cp) (hC1 : S.C ≤ C1) : NontriviallyNormedField C1 :=
  { (inferInstance : NormedField C1) with
    non_trivial := by
      obtain ⟨π, hπ, h0, h1, _⟩ := S.K'_discrete
      refine ⟨⟨π⁻¹, C1.inv_mem (hC1 (S.K'_le_C hπ))⟩, ?_⟩
      show 1 < ‖π⁻¹‖
      rw [norm_inv]
      exact one_lt_inv₀ h0 |>.mpr h1 }

theorem C_root (k : ℕ) : ∃ c : S.C, c ≠ 0 ∧ ‖c‖ ^ (p ^ k) = (p : ℝ)⁻¹ := by
  have := C_isAlgClosed S
  have hp : p.Prime := Fact.out
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℕ) : S.C) hpk
  refine ⟨c, ?_, ?_⟩
  · intro h; rw [h, zero_pow hpk.ne'] at hc
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hc.symm
  · have : ‖c ^ (p ^ k)‖ = ‖((p : ℕ) : S.C)‖ := by rw [hc]
    rw [norm_pow] at this
    rw [this]
    exact S.norm_p

theorem eq_rpow_neg_div_of_pow_eq_inv {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hxk : x ^ (p ^ k) = (p : ℝ)⁻¹) :
    x = (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ k) := by
  have hp : p.Prime := Fact.out
  have hpk : (p ^ k : ℕ) ≠ 0 := (pow_pos hp.pos k).ne'
  have h1 : x = (x ^ (p ^ k)) ^ (((p ^ k : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx hpk).symm
  rw [h1, hxk, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  congr 1
  push_cast
  ring

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
