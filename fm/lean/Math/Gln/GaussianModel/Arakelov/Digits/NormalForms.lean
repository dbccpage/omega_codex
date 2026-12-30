import Gln.GaussianModel.Arakelov.Digits.Basic

noncomputable section
namespace Arakelov.Digit
open Finset MvPolynomial Filter
variable {K σ : Type} [Field K] [Fintype σ] (o : (σ →₀ ℕ) →+ ℕ) (J : Ideal (MvPolynomial σ K))

def Starts (m : σ →₀ ℕ) (f : MvPolynomial σ K) : Prop := m ∈ f.support ∧ ∀ p ∈ f.support, o m ≤ o p ∧ (o p = o m → weight p ≤ weight m)

def standard : Set (σ →₀ ℕ) := {m | ∀ f ∈ J, ∀ p ≤ m, ¬ Starts o p f}

variable {o J} in
theorem high_of_mem {t : ℕ} {f} (h : f ∈ J) (std : f ∈ restrictSupport K (standard o J ∪ {m | t ≤ o m})) : f ∈ restrictSupport K {m | t ≤ o m} := fun p z => by
  obtain ⟨m, mem, low⟩ := exists_min_image f.support (fun m => toLex (o m, OrderDual.toDual (weight m))) ⟨p, z⟩
  have : Starts o m f := ⟨mem, fun p z => (Prod.Lex.toLex_le_toLex'.1 (low p z)).imp_right fun h e => h e.symm⟩
  exact le_trans ((std mem).resolve_left fun s => s f h m le_rfl this) (this.2 p z).1

theorem exists_normal : ∃ N : ℕ → Module.End K (MvPolynomial σ K), (∀ t f, f - N t f ∈ J ∧ N t f ∈ restrictSupport K (standard o J ∪ {m | t ≤ o m})) ∧
    ∀ {I : Type} {u t : I → ℕ} {f}, Short u t → Digits u f → Digits u fun i => N (t i) (f i) := by
  classical
  obtain ⟨s, low⟩ := exists_finite_below fun p : {p : J × _ // Starts o p.2 p.1.1} => p.1.2
  obtain ⟨n, pos, tail⟩ := ((eventually_ne_atTop 0).and (s.eventually_all.2 fun g _ => eventually_weight (s := {p ∈ g.1.1.1.support.erase g.1.2 | o p = o g.1.2})
    (fun p m => (mem_erase.1 (mem_filter.1 m).1).imp_right fun h => (g.2.2 p h).2 (mem_filter.1 m).2) fun _ => 2)).exists
  obtain ⟨M, one, big⟩ := ((eventually_gt_atTop 0).and (s.eventually_all.2 fun g _ =>
    eventually_gt_atTop (∑ p ∈ g.1.1.1.support.erase g.1.2 with ¬ o p = o g.1.2, 2 * weight p ^ n))).exists
  let S : Set (MvPolynomial σ K) := .range X ∪ ⋃ g ∈ s, (fun p => C (-g.1.1.1.coeff p / g.1.1.1.coeff g.1.2)) '' g.1.1.1.support
  let ρ (t) (m : σ →₀ ℕ) := weight m ^ n * M ^ (t - o m)
  have key (t m) : ∃ r, HasGeneratedWeightLeCost S r (ρ t m) ∧ monomial m 1 - r ∈ J ∧ r ∈ restrictSupport K (standard o J ∪ {m | t ≤ o m}) := by
    induction e : ρ t m using Nat.strong_induction_on generalizing m with | _ N ih
    subst e
    by_cases std : m ∈ standard o J ∪ {m | t ≤ o m}
    · exact ⟨_, (HasGeneratedWeightLeCost.monomial (fun s => .inl ⟨s, rfl⟩) m).le ((le_weight m).trans ((Nat.le_self_pow pos _).trans (Nat.le_mul_of_pos_right _ (by positivity)))),
        by simp, (monomial_mem_restrictSupport _).2 (.inl std)⟩
    obtain ⟨⟨f, hf, q, l, start⟩, lt⟩ : (∃ f ∈ J, ∃ p ≤ m, Starts o p f) ∧ o m < t := by simpa [standard] using std
    obtain ⟨g, hg, l'⟩ := low ⟨(⟨f, hf⟩, q), start⟩
    obtain ⟨a, rfl : m = a + g.1.2⟩ := le_iff_exists_add'.1 (l'.trans l)
    have total : ∑ p ∈ g.1.1.1.support.erase g.1.2, 2 * ρ t (a + p) < ρ t (a + g.1.2) := by
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt lt
      rw [← sum_filter_add_sum_filter_not _ (o · = o g.1.2)]
      refine (add_le_add (sum_le_sum (g := fun p => weight a ^ n * M ^ e * (M * (2 * weight p ^ n))) fun p z => ?_)
        (sum_le_sum (g := fun p => weight a ^ n * M ^ e * (2 * weight p ^ n)) fun p z => ?_)).trans_lt ?_
      · simp only [ρ, weight_add, map_add, (mem_filter.1 z).2, add_assoc _ e, Nat.add_sub_cancel_left]; ring_nf; rfl
      · have := (g.2.2 p (mem_of_mem_erase (mem_filter.1 z).1)).1
        have := (mem_filter.1 z).2
        exact .trans (b := 2 * (weight (a + p) ^ n * M ^ e)) (by simp only [ρ, map_add]; gcongr; omega) (by rw [weight_add]; ring_nf; rfl)
      simp only [← mul_sum _ _ (weight a ^ n * M ^ e), ← mul_sum _ _ M, ← mul_add]
      refine (Nat.mul_lt_mul_of_pos_left (m := M * weight g.1.2 ^ n) (by nlinarith [tail g hg, big g hg]) (by have := weight_pos a; positivity)).trans_eq ?_
      simp only [ρ, weight_add, add_assoc _ e, Nat.add_sub_cancel_left]; ring
    choose! r cost mem std using fun p z => ih _ (((Nat.le_mul_of_pos_left _ two_pos).trans (single_le_sum (f := fun p => 2 * ρ t (a + p)) (a := p) (by simp) z)).trans_lt total) _ rfl
    refine ⟨∑ p ∈ g.1.1.1.support.erase g.1.2, C (-g.1.1.1.coeff p / g.1.1.1.coeff g.1.2) * r p,
      (HasGeneratedWeightLeCost.sum fun p z => (HasGeneratedWeightLeCost.mem (.inr (Set.mem_biUnion hg (Set.mem_image_of_mem _ (mem_of_mem_erase z))))).mul (cost p z)).le total.le, ?_,
      sum_mem fun p z => C_mul' (R := K) ▸ Submodule.smul_mem _ _ (std p z)⟩
    have e : monomial a (g.1.1.1.coeff g.1.2)⁻¹ * g.1.1.1 = monomial (a + g.1.2) 1 -
        ∑ p ∈ g.1.1.1.support.erase g.1.2, C (-g.1.1.1.coeff p / g.1.1.1.coeff g.1.2) * monomial (a + p) 1 := by
      refine (congrArg _ (g.1.1.1.as_sum.trans (add_sum_erase _ _ g.2.1).symm)).trans ?_
      simp only [mul_add, mul_sum, monomial_mul_monomial, C_mul_monomial, inv_mul_cancel₀ (mem_support_iff.1 g.2.1)]
      simp [div_eq_inv_mul]
    convert add_mem (J.mul_mem_left (monomial a (g.1.1.1.coeff g.1.2)⁻¹) g.1.1.2)
      (sum_mem fun p z => J.mul_mem_left (C (-g.1.1.1.coeff p / g.1.1.1.coeff g.1.2)) (mem p z)) using 1
    simp only [e, mul_sub, sum_sub_distrib]; ring
  choose r cost mem std using key
  let N (t) := (basisMonomials σ K).constr K (r t)
  have term (t m c) : N t (monomial m c) = c • r t m := by
    rw [← (basisMonomials σ K).constr_basis K (r t) m, ← map_smul]; simp [N, smul_monomial]
  refine ⟨N, fun t f => ?_, fun {I u t f} l h => h.monomials (fun i => (N (t i)).toAddMonoidHom) fun e m c a b => ?_⟩
  · induction f using MvPolynomial.induction_on' with
    | monomial m c => exact term .. ▸ ⟨by simpa [smul_sub, smul_monomial] using J.smul_of_tower_mem c (mem t m), Submodule.smul_mem _ _ (std ..)⟩
    | add _ _ p q => rw [map_add, add_sub_add_comm]; exact ⟨add_mem p.1 q.1, add_mem p.2 q.2⟩
  exact (b.smul (.cost_digits_of_hasFewDigits ((Set.finite_range _).union (s.finite_toSet.biUnion fun _ _ => Set.toFinite _))
    (((((a.mul _).pow 2).mono fun _ => weight_le _).pow n).mul (((l.comp e).mono fun _ => Nat.sub_le ..).pow M)) fun j => cost (t (e j)) (m j))).congr fun _ => (term ..).symm

end Arakelov.Digit
