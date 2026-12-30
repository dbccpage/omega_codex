import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.PolynomialLength
open MvPolynomial NumberField Filter
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

lemma low_mono_of_le {V : Type} {s s' : ℕ} {P : MvPolynomial V ℤ} (h : Low s P) (hs : s ≤ s') : Low s' P :=
  ⟨h.1.trans hs, fun μ => (h.2 μ).trans (by exact_mod_cast Nat.pow_le_pow_right two_pos hs)⟩

lemma mvPolynomialLength_X_sub_C_le {V : Type} (v : V) (c : ℤ) : mvPolynomialLength (X v - C c : MvPolynomial V ℤ) ≤ 1 + c.natAbs := by
  rw [sub_eq_add_neg, ← C_neg]
  refine (mvPolynomialLength_add_le _ _).trans (Nat.add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · show mvPolynomialLength (monomial (Finsupp.single v 1) (1 : ℤ)) = 1
    rw [mvPolynomialLength_monomial]
    rfl
  · rw [C_apply, mvPolynomialLength_monomial, Int.natAbs_neg]

lemma aeval_option_eq_eval2_optionEquivLeft {V A : Type} [CommRing A] (t : A) (x : V → A) (Q : MvPolynomial (Option V) ℤ) :
    aeval (fun o : Option V => o.elim t x) Q = (optionEquivLeft ℤ V Q).eval₂ (aeval x).toRingHom t := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    show aeval _ (C a) = aeval x (C a)
    rw [aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

def splittingWeight (a b m : ℕ) : ℤ := ((a.choose b * b.choose m : ℕ) : ℤ) * (-1) ^ (b - m)

def splittingPolynomial {V : Type} (v₀ : V) (j s : ℕ) (p : Polynomial (MvPolynomial V ℤ)) (m : ℕ) : MvPolynomial V ℤ :=
  ∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range j, C (splittingWeight a b m) * X v₀ ^ (a - m) * p.coeff a

lemma lussp_key {A : Type} [CommRing A] (𝔪 : Ideal A) (t y : A) (h : y - t ∈ 𝔪) (a j : ℕ) :
    t ^ a - ∑ m ∈ Finset.range j, ∑ b ∈ Finset.range j, (splittingWeight a b m : A) * t ^ m * y ^ (a - m) ∈ 𝔪 ^ j := by
  have hu : t - y ∈ 𝔪 := by rw [← neg_sub]; exact 𝔪.neg_mem h
  have h1 : t ^ a = ∑ b ∈ Finset.range (a + 1 + j), (t - y) ^ b * y ^ (a - b) * (a.choose b : A) := by
    have ht : t = (t - y) + y := by ring
    conv_lhs => rw [ht, add_pow]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun b hb hb' => ?_
    simp only [Finset.mem_range] at hb hb'
    simp [Nat.choose_eq_zero_of_lt (by omega : a < b)]
  have h2 : ∑ b ∈ Finset.range (a + 1 + j), (t - y) ^ b * y ^ (a - b) * (a.choose b : A) -
      ∑ b ∈ Finset.range j, (t - y) ^ b * y ^ (a - b) * (a.choose b : A) ∈ 𝔪 ^ j := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : j ≤ a + 1 + j), add_sub_cancel_left]
    refine Ideal.sum_mem _ fun b hb => ?_
    have hb' : j ≤ b := (Finset.mem_Ico.1 hb).1
    have hp : (t - y) ^ b = (t - y) ^ j * (t - y) ^ (b - j) := by rw [← pow_add]; congr 1; omega
    rw [hp]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu j)))
  have h3 : ∑ b ∈ Finset.range j, (t - y) ^ b * y ^ (a - b) * (a.choose b : A) =
      ∑ m ∈ Finset.range j, ∑ b ∈ Finset.range j, (splittingWeight a b m : A) * t ^ m * y ^ (a - m) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb : b < j := Finset.mem_range.1 hb
    have hub : (t - y) ^ b = ∑ m ∈ Finset.range j, t ^ m * (-y) ^ (b - m) * (b.choose m : A) := by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun m hm hm' => ?_
      simp only [Finset.mem_range] at hm hm'
      simp [Nat.choose_eq_zero_of_lt (by omega : b < m)]
    rw [hub, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold splittingWeight
    by_cases hmb : m ≤ b
    · by_cases hba : b ≤ a
      · have hy : y ^ (a - m) = y ^ (b - m) * y ^ (a - b) := by rw [← pow_add]; congr 1; omega
        rw [hy, neg_pow]
        push_cast
        ring
      · simp [Nat.choose_eq_zero_of_lt (by omega : a < b)]
    · simp [Nat.choose_eq_zero_of_lt (by omega : b < m)]
  rw [← h3, h1]
  exact h2

theorem truncatedSeriesSplitting_holds : S.TruncatedSeriesSplitting := by
  intro j V v₀
  classical
  refine ⟨2 * j + 3, fun s F hF => ?_⟩
  let e : Unit ⊕ V → Option V := Sum.elim (fun _ => none) some
  have heinj : Function.Injective e := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd h (by simp [e])
    · exact absurd h (by simp [e])
    · simpa [e] using h
  set p := optionEquivLeft ℤ V (rename e F) with hp
  have hco : ∀ a d, (p.coeff a).coeff d = (rename e F).coeff (d.optionElim a) := fun a d => by
    rw [hp, optionEquivLeft_coeff_coeff]
  have hcF : ∀ μ, |(rename e F).coeff μ| ≤ 2 ^ s := by
    intro μ
    by_cases h : ∃ u : Unit ⊕ V →₀ ℕ, Finsupp.mapDomain e u = μ
    · obtain ⟨u, rfl⟩ := h
      rw [coeff_rename_mapDomain e heinj]
      exact hF.2 u
    · push_neg at h
      rw [coeff_rename_eq_zero e F μ fun u hu => absurd hu (h u)]
      simp
  have hdF : ∀ μ ∈ (rename e F).support, (μ.sum fun _ e => e) ≤ s := fun μ hμ =>
    (le_totalDegree hμ).trans ((totalDegree_rename_le e F).trans hF.1)
  have hsum : ∀ (a : ℕ) (d : V →₀ ℕ), ((d.optionElim a).sum fun _ e => e) = a + d.sum fun _ e => e := by
    intro a d
    rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.optionElim_apply_none,
      Finsupp.some_optionElim]
  have hq : ∀ a d, d ∈ (p.coeff a).support → a + (d.sum fun _ e => e) ≤ s := by
    intro a d hd
    rw [← hsum]
    apply hdF
    rw [mem_support_iff, ← hco]
    exact mem_support_iff.1 hd
  have hqc : ∀ a d, |(p.coeff a).coeff d| ≤ 2 ^ s := fun a d => by rw [hco]; exact hcF _
  have hqdeg : ∀ a, p.coeff a ≠ 0 → a ≤ s ∧ (p.coeff a).totalDegree ≤ s - a := by
    intro a ha
    obtain ⟨d, hd⟩ := ne_zero_iff.1 ha
    refine ⟨by have := hq a d (mem_support_iff.2 hd); omega, Finset.sup_le fun d' hd' => ?_⟩
    have := hq a d' hd'
    omega
  have hnat : p.natDegree < s + 1 := by
    rw [Nat.lt_succ_iff, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro a ha
    by_contra h
    have := (hqdeg a h).1
    omega
  have hK : ∀ a b m, a ≤ s → b < j → |splittingWeight a b m| ≤ 2 ^ s * 2 ^ j := by
    intro a b m ha hb
    unfold splittingWeight
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, Nat.abs_cast]
    have h1 : a.choose b * b.choose m ≤ 2 ^ s * 2 ^ j :=
      Nat.mul_le_mul ((Nat.choose_le_two_pow a b).trans (Nat.pow_le_pow_right two_pos ha))
        ((Nat.choose_le_two_pow b m).trans (Nat.pow_le_pow_right two_pos hb.le))
    exact_mod_cast h1
  have hT : ∀ m a b μ, a ∈ Finset.range (s + 1) → b ∈ Finset.range j →
      |(C (splittingWeight a b m) * X v₀ ^ (a - m) * p.coeff a).coeff μ| ≤ 2 ^ s * 2 ^ j * 2 ^ s := by
    intro m a b μ ha hb
    rw [C_mul_X_pow_eq_monomial, coeff_monomial_mul']
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul (hK a b m (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) (Finset.mem_range.1 hb))
        (hqc a _) (abs_nonneg _) (by positivity)
    · simp only [abs_zero]
      positivity
  have hN : (s + 1) * (j * (2 ^ s * 2 ^ j * 2 ^ s)) ≤ 2 ^ ((2 * j + 3) * (s + 1)) := by
    have h1 : s + 1 ≤ 2 ^ s := nat_lt_two_pow_self₃ s
    have h2 : j ≤ 2 ^ j := (nat_lt_two_pow_self₃ j).le
    calc (s + 1) * (j * (2 ^ s * 2 ^ j * 2 ^ s)) ≤ 2 ^ s * (2 ^ j * (2 ^ s * 2 ^ j * 2 ^ s)) := by gcongr
      _ = 2 ^ (3 * s + 2 * j) := by ring
      _ ≤ 2 ^ ((2 * j + 3) * (s + 1)) := Nat.pow_le_pow_right two_pos (by nlinarith)
  refine ⟨fun m => splittingPolynomial v₀ j s p m, fun m => ⟨?_, fun μ => ?_⟩, ?_⟩
  · refine totalDegree_finsetSum_le fun a _ => totalDegree_finsetSum_le fun b _ => ?_
    by_cases ha : p.coeff a = 0
    · rw [ha, mul_zero, totalDegree_zero]
      exact Nat.zero_le _
    obtain ⟨h1, h2⟩ := hqdeg a ha
    have h3 : s ≤ (2 * j + 3) * (s + 1) := (Nat.le_succ s).trans (Nat.le_mul_of_pos_left _ (by omega))
    refine (totalDegree_mul _ _).trans ?_
    have h4 := totalDegree_mul (C (splittingWeight a b m) : MvPolynomial V ℤ) (X v₀ ^ (a - m))
    rw [totalDegree_C, totalDegree_X_pow] at h4
    omega
  · show |(splittingPolynomial v₀ j s p m).coeff μ| ≤ 2 ^ ((2 * j + 3) * (s + 1))
    have hb : ∀ a ∈ Finset.range (s + 1), |(∑ b ∈ Finset.range j, C (splittingWeight a b m) * X v₀ ^ (a - m) * p.coeff a).coeff μ|
        ≤ ∑ b ∈ Finset.range j, ((2 : ℤ) ^ s * 2 ^ j * 2 ^ s) := fun a ha => by
      rw [coeff_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => hT m a b μ ha hb)
    have hfin : ∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range j, ((2 : ℤ) ^ s * 2 ^ j * 2 ^ s)
        ≤ 2 ^ ((2 * j + 3) * (s + 1)) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact_mod_cast hN
    unfold splittingPolynomial
    rw [coeff_sum]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb)).trans hfin
  · intro A _ 𝔪 t x hx
    have hev : aeval (Sum.elim (fun _ => t) x) F = ∑ a ∈ Finset.range (s + 1), aeval x (p.coeff a) * t ^ a := by
      have h0 : aeval (Sum.elim (fun _ => t) x) F = aeval (fun o : Option V => o.elim t x) (rename e F) := by
        have hf : ((fun o : Option V => o.elim t x) ∘ e) = Sum.elim (fun _ => t) x := by
          funext z
          rcases z with _ | z <;> rfl
        rw [aeval_rename, hf]
      rw [h0, aeval_option_eq_eval2_optionEquivLeft, ← hp, Polynomial.eval₂_eq_sum_range' _ hnat]
      rfl
    have hS : ∀ m : ℕ, aeval x (splittingPolynomial v₀ j s p m) = ∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range j,
        (splittingWeight a b m : A) * x v₀ ^ (a - m) * aeval x (p.coeff a) := by
      intro m
      simp [splittingPolynomial, map_sum, map_mul, map_pow, aeval_X, aeval_C]
    have hfin := Fin.sum_univ_eq_sum_range (fun m => t ^ m * aeval x (splittingPolynomial v₀ j s p m)) j
    rw [hfin, hev]
    simp only [hS]
    have heq : (∑ a ∈ Finset.range (s + 1), aeval x (p.coeff a) * t ^ a) - ∑ m ∈ Finset.range j, t ^ m *
        ∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range j, (splittingWeight a b m : A) * x v₀ ^ (a - m) * aeval x (p.coeff a) =
        ∑ a ∈ Finset.range (s + 1), aeval x (p.coeff a) * (t ^ a - ∑ m ∈ Finset.range j, ∑ b ∈ Finset.range j,
          (splittingWeight a b m : A) * t ^ m * x v₀ ^ (a - m)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => by ring
    rw [heq]
    exact Ideal.sum_mem _ fun a _ => Ideal.mul_mem_left _ _ (lussp_key 𝔪 t (x v₀) hx a j)

theorem lowProperty_holds : S.TruncationLowPolynomialProperty := by
  intro V V' J _ _ _
  let Q : MvPolynomial (Option (J × Bool)) ℤ := X none - ∑ i : J, X (some (i, true)) * X (some (i, false))
  obtain ⟨C₀, hC₀⟩ := (MumfordTateTateForms.LU.lowProperty_holds V (Option (J × Bool))).1 Q
  refine ⟨Fintype.card V + 2 + C₀, fun s => ⟨fun t ι c F hF hc => ?_, fun F G H hF hGH => ?_⟩⟩
  · have hx : ∀ v, mvPolynomialLength (X (ι v) - C (c v) : MvPolynomial V' ℤ) ≤ 2 ^ (t + 1) := by
      intro v
      have h1 : ((c v).natAbs : ℤ) ≤ 2 ^ t := by rw [Int.natCast_natAbs]; exact hc v
      have h2 : (c v).natAbs ≤ 2 ^ t := by exact_mod_cast h1
      have h3 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      refine (mvPolynomialLength_X_sub_C_le _ _).trans ?_
      rw [pow_succ]
      omega
    have hd : ∀ v, (X (ι v) - C (c v) : MvPolynomial V' ℤ).totalDegree ≤ 1 := fun v =>
      (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le
    have h := length_aeval_le_and_totalDegree_aeval_le (fun v => (X (ι v) - C (c v) : MvPolynomial V' ℤ)) F (2 ^ (t + 1)) 1 s
      Nat.one_le_two_pow hx hd hF.1
    refine low_of_totalDegree_le_of_length_le _ _ (h.2.trans ?_) (h.1.trans ?_)
    · calc 1 * s ≤ s + 1 := by omega
        _ ≤ (Fintype.card V + 2 + C₀) * (s + 1) := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ (Fintype.card V + 2 + C₀) * (s + 1) * (t + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    · have e1 : s * (Fintype.card V + 1) ≤ (Fintype.card V + 1) * (s + 1) * (t + 1) := by
        calc s * (Fintype.card V + 1) ≤ (s + 1) * (Fintype.card V + 1) := Nat.mul_le_mul_right _ (Nat.le_succ s)
          _ ≤ (s + 1) * (Fintype.card V + 1) * (t + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
          _ = _ := by ring
      have e2 : (t + 1) * s ≤ (s + 1) * (t + 1) := by
        rw [mul_comm]
        exact Nat.mul_le_mul_right _ (Nat.le_succ s)
      calc mvPolynomialLength F * (2 ^ (t + 1)) ^ s ≤ 2 ^ (s * (Fintype.card V + 1)) * 2 ^ ((t + 1) * s) := by
            rw [← pow_mul]
            exact Nat.mul_le_mul (mvPolynomialLength_le_two_pow_of_low s F hF) le_rfl
        _ = 2 ^ (s * (Fintype.card V + 1) + (t + 1) * s) := (pow_add _ _ _).symm
        _ ≤ 2 ^ ((Fintype.card V + 2 + C₀) * (s + 1) * (t + 1)) := by
            refine Nat.pow_le_pow_right two_pos ?_
            calc s * (Fintype.card V + 1) + (t + 1) * s
                ≤ (Fintype.card V + 1) * (s + 1) * (t + 1) + (s + 1) * (t + 1) + C₀ * ((s + 1) * (t + 1)) :=
                  (Nat.add_le_add e1 e2).trans (Nat.le_add_right _ _)
              _ = (Fintype.card V + 2 + C₀) * (s + 1) * (t + 1) := by ring
  · have hx : ∀ o, Low (s + 1) ((fun o : Option (J × Bool) => o.elim F fun q => cond q.2 (G q.1) (H q.1)) o) := by
      rintro (_ | ⟨i, _ | _⟩)
      · exact low_mono_of_le hF (Nat.le_succ s)
      · exact low_mono_of_le (hGH i).2 (Nat.le_succ s)
      · exact low_mono_of_le (hGH i).1 (Nat.le_succ s)
    have h := hC₀ (s + 1) _ (Nat.succ_pos s) hx
    have heq : aeval (fun o : Option (J × Bool) => o.elim F fun q => cond q.2 (G q.1) (H q.1)) Q =
        F - ∑ i, G i * H i := by
      simp [Q, map_sub, map_sum, map_mul, aeval_X]
    rw [heq] at h
    exact low_mono_of_le h (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

theorem algebraicProperty_holds : S.AlgStmt := by
  intro E _ _ L t g htr ht hg htt
  classical
  have hti : ∀ c : MvPolynomial Unit ℤ, aeval (fun _ => t) c = 0 → c = 0 := by
    have h1 : AlgebraicIndependent ℚ (fun _ : Unit => t) := algebraicIndependent_unique_type_iff.2 htt
    have h2 : AlgebraicIndependent ℤ (fun _ : Unit => t) :=
      h1.restrictScalars (RingHom.injective_int (algebraMap ℤ ℚ))
    exact algebraicIndependent_iff.1 h2
  have hdep : ∃ Q : MvPolynomial (Option Unit) ℤ, Q ≠ 0 ∧ aeval (fun o : Option Unit => o.elim g fun _ => t) Q = 0 := by
    by_contra hno
    push_neg at hno
    let f : Option Unit → L := fun o => o.elim ⟨g, hg⟩ fun _ => ⟨t, ht⟩
    have hZ : AlgebraicIndependent ℤ f := by
      rw [algebraicIndependent_iff]
      intro Q hQ
      by_contra hne
      apply hno Q hne
      have h0 : aeval (fun o : Option Unit => o.elim g fun _ => t) Q = algebraMap L E (aeval f Q) := by
        have hf : (algebraMap L E ∘ f) = fun o : Option Unit => o.elim g fun _ => t := by
          funext o
          cases o <;> rfl
        rw [← MvPolynomial.aeval_algebraMap_apply, hf]
      rw [h0, hQ, map_zero]
    haveI : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic (R := ℤ) (S := ℚ) (M := nonZeroDivisors ℤ)
    have hQ' : AlgebraicIndependent ℚ f := hZ.extendScalars ℚ
    have hc := hQ'.cardinalMk_le_trdeg
    rw [htr, Cardinal.mk_fintype] at hc
    simp at hc
  obtain ⟨Q, hQ0, hQ⟩ := hdep
  have hex : ∃ n, ∃ P : Polynomial (MvPolynomial Unit ℤ), P ≠ 0 ∧
      P.eval₂ (aeval fun _ => t).toRingHom g = 0 ∧ P.natDegree = n :=
    ⟨_, optionEquivLeft ℤ Unit Q,
      fun h => hQ0 ((optionEquivLeft ℤ Unit).injective (h.trans (map_zero _).symm)),
      by rw [← aeval_option_eq_eval2_optionEquivLeft]; exact hQ, rfl⟩
  obtain ⟨P, hP0, hPg, hPn⟩ := Nat.find_spec hex
  refine ⟨P, hPg, fun hD => ?_⟩
  have hn : P.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at hPg
    apply hP0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hti _ hPg, Polynomial.C_0]
  have hD0 : Polynomial.derivative P ≠ 0 := fun h => hn (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
  have hlt := Polynomial.natDegree_derivative_lt hn
  exact Nat.find_min hex (hPn ▸ hlt) ⟨Polynomial.derivative P, hD0, hD, rfl⟩

end MumfordTateTateForms.LU.S
