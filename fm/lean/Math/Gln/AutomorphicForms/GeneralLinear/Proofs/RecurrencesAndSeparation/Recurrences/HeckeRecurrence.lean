import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Recurrences.MinimalRecurrence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.HeckeRecurrence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.Proofs₂.MinimalRecurrence

variable {n : ℕ}
def ind (I : Finset (Fin n)) : Fin n → ℤ := fun a => if a ∈ I then 1 else 0
noncomputable def AA (s : (Fin n → ℤ) → ℂ) (z0 : Fin n) (j q : ℕ) : ℂ :=
  ∑ I ∈ (Finset.powersetCard q Finset.univ).filter (fun I => z0 ∉ I), s (e1 n (j : ℤ) + ind I)

theorem e1_anti (j : ℕ) : Antitone (e1 n (j : ℤ)) := fun a b hab => by
  unfold e1
  by_cases hb : b.val = 0
  · have : a.val = 0 := by have := Fin.le_def.1 hab; omega
    simp [hb, this]
  · simp only [hb, if_false]
    split_ifs
    · exact Int.natCast_nonneg j
    · exact le_refl _

theorem A_big (s : (Fin n → ℤ) → ℂ) (z0 : Fin n) (j : ℕ) {q : ℕ} (hq : n ≤ q) : AA s z0 j q = 0 := by
  refine Finset.sum_eq_zero fun I hI => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hI
  have c := (Finset.mem_powersetCard.1 h1).2
  have : I.card ≤ (Finset.univ.erase z0).card :=
    Finset.card_le_card fun a ha => Finset.mem_erase.2 ⟨fun e => h2 (e ▸ ha), Finset.mem_univ a⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  have := z0.pos
  omega

theorem A_zero {b : Multiset ℂ} {s : (Fin n → ℤ) → ℂ} (P : Pieri b s) (z0 : Fin n) (h0 : z0.val = 0) {q : ℕ} (hq : 1 ≤ q) : AA s z0 0 q = 0 := by
  refine Finset.sum_eq_zero fun I hI => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hI
  have c := (Finset.mem_powersetCard.1 h1).2
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < I.card)
  refine P.zero _ fun anti => ?_
  have := anti (Fin.le_def.2 (by omega) : z0 ≤ a)
  simp [e1, ind, ha, h2] at this

theorem split (s : (Fin n → ℤ) → ℂ) (z0 : Fin n) (h0 : z0.val = 0) (j q : ℕ) :
    ∑ I ∈ Finset.powersetCard (q + 1) Finset.univ, s (e1 n (j : ℤ) + ind I) = AA s z0 j (q + 1) + AA s z0 (j + 1) q := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun I => z0 ∉ I)]
  congr 1
  refine Finset.sum_bij' (fun I _ => I.erase z0) (fun I _ => insert z0 I) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hI
    have hm : z0 ∈ I := not_not.1 h2
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩, Finset.notMem_erase _ _⟩
    rw [Finset.card_erase_of_mem hm, (Finset.mem_powersetCard.1 h1).2]; rfl
  · intro I hI
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hI
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩, not_not.2 (Finset.mem_insert_self _ _)⟩
    rw [Finset.card_insert_of_notMem h2, (Finset.mem_powersetCard.1 h1).2]
  · intro I hI
    exact Finset.insert_erase (not_not.1 (Finset.mem_filter.1 hI).2)
  · intro I hI
    exact Finset.erase_insert (Finset.mem_filter.1 hI).2
  · intro I hI
    have hm : z0 ∈ I := not_not.1 (Finset.mem_filter.1 hI).2
    congr 1
    funext a
    by_cases ha : a = z0
    · subst ha
      simp [e1, ind, h0, hm]
    · have : a.val ≠ 0 := fun e => ha (Fin.ext (by omega))
      simp [e1, ind, this, ha]

theorem esymm_cons (z : ℂ) (b : Multiset ℂ) (q : ℕ) : (z ::ₘ b).esymm (q + 1) = b.esymm (q + 1) + z * b.esymm q := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Function.comp_def, Multiset.sum_map_mul_left]

theorem esymm_big (b : Multiset ℂ) {q : ℕ} (h : b.card < q) : b.esymm q = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty q h]

theorem polynomialShift_zero (a : ℕ → ℂ) (j : ℕ) : auxiliaryTransform 0 a j = 0 := by simp [auxiliaryTransform]
theorem shf_finset_sum {ι : Type} (t : Finset ι) (P : ι → ℂ[X]) (a : ℕ → ℂ) (j : ℕ) : auxiliaryTransform (∑ i ∈ t, P i) a j = ∑ i ∈ t, auxiliaryTransform (P i) a j := by
  induction t using Finset.induction_on with
  | empty => simp [polynomialShift_zero]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, shf_add_polynomial, ih]
theorem shf_mul_C_eq_mul (P : ℂ[X]) (c : ℂ) (a : ℕ → ℂ) (j : ℕ) : auxiliaryTransform (P * Polynomial.C c) a j = c * auxiliaryTransform P a j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, shf_add_polynomial, shf_add_polynomial, hp, hq]; ring
  | monomial m d => rw [Polynomial.monomial_mul_C, shf_monomial, shf_monomial]; ring

theorem main : RecurrencesAndSeparation.St_hrec := by
  intro n b s P s0 z hz
  have hn : 0 < n := by rw [← P.card]; exact Multiset.card_pos_iff_exists_mem.2 ⟨z, hz⟩
  let z0 : Fin n := ⟨0, hn⟩
  have h0 : z0.val = 0 := rfl
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℂ, h = fun i : ℕ => s (e1 n (i : ℤ)) := ⟨_, rfl⟩
  have hA0 : ∀ j, h j = AA s z0 j 0 := fun j => by
    rw [hh]
    simp [AA, Finset.powersetCard_zero, Finset.filter_singleton]
    congr 1
    funext a
    simp [ind]
  have PI : ∀ j q, b.esymm (q + 1) * h j = AA s z0 j (q + 1) + AA s z0 (j + 1) q := fun j q => by
    by_cases hq : q + 1 ≤ n
    · rw [← split s z0 h0, hh]
      exact (P.rule _ (e1_anti j) (q + 1) hq).symm
    · rw [esymm_big b (by rw [P.card]; omega), A_big s z0 j (by omega), A_big s z0 (j + 1) (by omega)]; simp
  have T0 : ∀ m, ∑ q ∈ Finset.range (m + 1 + 1), (-1) ^ q * b.esymm q * h (m + 1 - q) = 0 := fun m => by
    rw [Finset.sum_range_succ']
    have : ∀ q ∈ Finset.range (m + 1), (-1 : ℂ) ^ (q + 1) * b.esymm (q + 1) * h (m + 1 - (q + 1)) =
        (-1) ^ (q + 1) * AA s z0 (m + 1 - (q + 1)) (q + 1) - (-1) ^ q * AA s z0 (m + 1 - q) q := fun q hq => by
      have hq' := Finset.mem_range.1 hq
      rw [mul_assoc, PI, (by omega : m + 1 - (q + 1) + 1 = m + 1 - q)]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun q => (-1 : ℂ) ^ q * AA s z0 (m + 1 - q) q)]
    simp only [Nat.sub_self, A_zero P z0 h0 (by omega : 1 ≤ m + 1), hA0]
    simp [Multiset.esymm]
  obtain ⟨b', hb'⟩ : ∃ b', b = z ::ₘ b' := ⟨b.erase z, (Multiset.cons_erase hz).symm⟩
  have cb' : b'.card + 1 = n := by rw [← P.card, hb', Multiset.card_cons]
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℂ, u = fun m => ∑ q ∈ Finset.range (m + 1), (-1) ^ q * b'.esymm q * h (m - q) := ⟨_, rfl⟩
  have u0 : u 0 = 1 := by rw [hu, hh]; simp [Multiset.esymm]; convert s0; funext a; simp [e1]
  have us : ∀ m, u (m + 1) = z * u m := fun m => by
    have t := T0 m
    rw [Finset.sum_range_succ'] at t
    rw [hu]
    simp only
    rw [Finset.sum_range_succ', Finset.mul_sum]
    have e : ∀ q ∈ Finset.range (m + 1), (-1 : ℂ) ^ (q + 1) * b.esymm (q + 1) * h (m + 1 - (q + 1)) =
        (-1) ^ (q + 1) * b'.esymm (q + 1) * h (m + 1 - (q + 1)) - z * ((-1) ^ q * b'.esymm q * h (m - q)) := fun q _ => by
      rw [hb', esymm_cons, Nat.add_sub_add_right]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib] at t
    have e0 : b.esymm 0 = b'.esymm 0 := by simp [Multiset.esymm]
    rw [e0] at t
    linear_combination t
  have up : ∀ m, u m = z ^ m := fun m => by
    induction m with
    | zero => simpa using u0
    | succ m ih => rw [us, ih, pow_succ]; ring
  have z1 : z ≠ 0 := fun e => P.ne (Multiset.prod_eq_zero (e ▸ hz))
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ[X], Q = ∑ q ∈ Finset.range n, monomial (n - 1 - q) ((-1) ^ q * b'.esymm q) := ⟨_, rfl⟩
  have sQ : ∀ j, auxiliaryTransform Q h j = z ^ (j + (n - 1)) := fun j => by
    rw [← up, hu, hQ, shf_finset_sum]
    simp only [shf_monomial]
    have st : ∑ q ∈ Finset.range n, (-1 : ℂ) ^ q * b'.esymm q * h (j + (n - 1) - q) = ∑ q ∈ Finset.range (j + (n - 1) + 1), (-1 : ℂ) ^ q * b'.esymm q * h (j + (n - 1) - q) :=
      Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun q _ hq => by
        rw [esymm_big b' (by have := Finset.mem_range.not.1 hq; omega)]; simp
    rw [← st]
    refine Finset.sum_congr rfl fun q hq => ?_
    have := Finset.mem_range.1 hq
    rw [(by omega : j + (n - 1 - q) = j + (n - 1) - q)]
  rw [← hh]
  refine ⟨Q, fun j => ?_, by rw [sQ]; exact pow_ne_zero _ z1⟩
  have : Q * (X - Polynomial.C z) = Q * X ^ 1 + Q * Polynomial.C (-z) := by rw [Polynomial.C_neg]; ring
  rw [this, shf_add_polynomial, shf_mul_X_pow_eq_shf_add, shf_mul_C_eq_mul, sQ, sQ]; ring

end GeneralLinearForms.Proofs₂.HeckeRecurrence
