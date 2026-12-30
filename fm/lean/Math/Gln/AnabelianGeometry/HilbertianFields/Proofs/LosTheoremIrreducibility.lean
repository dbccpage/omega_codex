import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs.LosTheorem₂
open Polynomial Filter

variable {I K F : Type} [Field K] [Field F]

theorem eventually_degree_eq_degree_ultrapower (U : Ultrafilter I) (π : (I → K) →+* F) (hπ : ∀ x, π x = 0 ↔ ∀ᶠ i in U, x i = 0)
    (q : (I → K)[X]) :
    ∀ᶠ i in U, (q.map (Pi.evalRingHom (fun _ => K) i)).degree = (q.map π).degree := by
  have h1 : ∀ n ∈ q.support, ∀ᶠ i in U, (q.coeff n i = 0 ↔ π (q.coeff n) = 0) := by
    intro n _
    by_cases h : π (q.coeff n) = 0
    · exact ((hπ _).1 h).mono fun i hi => iff_of_true hi h
    · have h2 : ∀ᶠ i in U, ¬ q.coeff n i = 0 :=
        Ultrafilter.eventually_not.2 fun h3 => h ((hπ _).2 h3)
      exact h2.mono fun i hi => iff_of_false hi h
  have h2 : ∀ᶠ i in U, ∀ n ∈ q.support, (q.coeff n i = 0 ↔ π (q.coeff n) = 0) :=
    (Finset.eventually_all q.support).2 h1
  refine h2.mono fun i hi => ?_
  have h3 : (q.map (Pi.evalRingHom (fun _ => K) i)).support = (q.map π).support := by
    ext n
    rw [mem_support_iff, mem_support_iff, coeff_map, coeff_map]
    by_cases hn : n ∈ q.support
    · exact not_congr (hi n hn)
    · have h4 : q.coeff n = 0 := by
        by_contra h5
        exact hn (mem_support_iff.2 h5)
      rw [h4, map_zero, map_zero]
      exact iff_of_false (fun h => h rfl) (fun h => h rfl)
  unfold Polynomial.degree
  rw [h3]

theorem exists_pi_polynomial_of_natDegree_le (N : ℕ) (a : I → K[X]) (ha : ∀ i, (a i).natDegree ≤ N) :
    ∃ A : (I → K)[X], ∀ i, A.map (Pi.evalRingHom (fun _ => K) i) = a i := by
  refine ⟨∑ n ∈ Finset.range (N + 1), monomial n (fun i => (a i).coeff n), fun i => ?_⟩
  rw [Polynomial.map_sum]
  conv_rhs => rw [(a i).as_sum_range' (N + 1) (Nat.lt_succ_of_le (ha i))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.map_monomial]
  rfl

theorem irreducible_ultrapower_iff_eventually (U : Ultrafilter I) (π : (I → K) →+* F) (hπ : ∀ x, π x = 0 ↔ ∀ᶠ i in U, x i = 0)
    (hs : Function.Surjective π) (p : (I → K)[X]) :
    Irreducible (p.map π) ↔ ∀ᶠ i in U, Irreducible (p.map (Pi.evalRingHom (fun _ => K) i)) := by
  constructor
  · intro hp
    by_contra hn
    have h1 : ∀ᶠ i in U, ¬ Irreducible (p.map (Pi.evalRingHom (fun _ => K) i)) :=
      Ultrafilter.eventually_not.2 hn
    have h2 : ∀ i, ∃ a b : K[X], a.natDegree ≤ p.natDegree ∧ b.natDegree ≤ p.natDegree ∧
        (¬ Irreducible (p.map (Pi.evalRingHom (fun _ => K) i)) →
          (p.map (Pi.evalRingHom (fun _ => K) i)).degree = (p.map π).degree →
          p.map (Pi.evalRingHom (fun _ => K) i) = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b) := by
      intro i
      by_cases hi : ¬ Irreducible (p.map (Pi.evalRingHom (fun _ => K) i)) ∧
          (p.map (Pi.evalRingHom (fun _ => K) i)).degree = (p.map π).degree
      · obtain ⟨hi1, hi2⟩ := hi
        have hu : ¬ IsUnit (p.map (Pi.evalRingHom (fun _ => K) i)) := by
          intro hu
          apply hp.not_isUnit
          rw [isUnit_iff_degree_eq_zero] at hu ⊢
          rw [← hi2, hu]
        have h0 : p.map (Pi.evalRingHom (fun _ => K) i) ≠ 0 := by
          intro h0
          apply hp.ne_zero
          rw [← degree_eq_bot] at h0 ⊢
          rw [← hi2, h0]
        have hex : ∃ a b : K[X], p.map (Pi.evalRingHom (fun _ => K) i) = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
          by_contra hc
          apply hi1
          refine ⟨hu, fun a b hab => ?_⟩
          by_contra hd
          exact hc ⟨a, b, hab, fun h => hd (Or.inl h), fun h => hd (Or.inr h)⟩
        obtain ⟨a, b, hab, ha, hb⟩ := hex
        have hle : (p.map (Pi.evalRingHom (fun _ => K) i)).natDegree ≤ p.natDegree := natDegree_map_le
        refine ⟨a, b, le_trans (natDegree_le_of_dvd ⟨b, hab⟩ h0) hle,
          le_trans (natDegree_le_of_dvd ⟨a, hab.trans (mul_comm _ _)⟩ h0) hle, fun _ _ => ⟨hab, ha, hb⟩⟩
      · exact ⟨0, 0, by simp, by simp, fun h3 h4 => absurd ⟨h3, h4⟩ hi⟩
    choose a b ha hb hab using h2
    obtain ⟨A, hA⟩ := exists_pi_polynomial_of_natDegree_le _ a ha
    obtain ⟨B, hB⟩ := exists_pi_polynomial_of_natDegree_le _ b hb
    obtain ⟨i, h3, h4, h5, h6, h7⟩ := (h1.and ((eventually_degree_eq_degree_ultrapower U π hπ p).and ((eventually_degree_eq_degree_ultrapower U π hπ A).and
      ((eventually_degree_eq_degree_ultrapower U π hπ B).and (eventually_degree_eq_degree_ultrapower U π hπ (p - A * B)))))).exists
    obtain ⟨e1, e2, e3⟩ := hab i h3 h4
    rw [Polynomial.map_sub, Polynomial.map_mul, hA, hB, e1, sub_self, degree_zero] at h7
    have h8 := degree_eq_bot.1 h7.symm
    rw [Polynomial.map_sub, Polynomial.map_mul, sub_eq_zero] at h8
    rw [hA] at h5
    rw [hB] at h6
    rcases hp.isUnit_or_isUnit h8 with h | h
    · apply e2
      rw [isUnit_iff_degree_eq_zero] at h ⊢
      rw [h5, h]
    · apply e3
      rw [isUnit_iff_degree_eq_zero] at h ⊢
      rw [h6, h]
  · intro h1
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · obtain ⟨i, h2, h3⟩ := (h1.and (eventually_degree_eq_degree_ultrapower U π hπ p)).exists
      apply h2.not_isUnit
      rw [isUnit_iff_degree_eq_zero] at hu ⊢
      rw [h3, hu]
    · obtain ⟨A, rfl⟩ := Polynomial.map_surjective π hs a
      obtain ⟨B, rfl⟩ := Polynomial.map_surjective π hs b
      obtain ⟨i, h3, h5, h6, h7⟩ := (h1.and ((eventually_degree_eq_degree_ultrapower U π hπ A).and
        ((eventually_degree_eq_degree_ultrapower U π hπ B).and (eventually_degree_eq_degree_ultrapower U π hπ (p - A * B))))).exists
      have h9 : (p - A * B).map π = 0 := by
        rw [Polynomial.map_sub, Polynomial.map_mul, hab, sub_self]
      rw [h9, degree_zero] at h7
      have h8 := degree_eq_bot.1 h7
      rw [Polynomial.map_sub, Polynomial.map_mul, sub_eq_zero] at h8
      rcases h3.isUnit_or_isUnit h8 with h | h
      · left
        rw [isUnit_iff_degree_eq_zero] at h ⊢
        rw [← h5, h]
      · right
        rw [isUnit_iff_degree_eq_zero] at h ⊢
        rw [← h6, h]

end HilbertianFields.HilbertianProofs.LosTheorem₂

theorem HilbertianFields.HilbertianProofs.los_theorem_irreducibility : HilbertianFields.LosTheoremIrreducibility := by
  intro I K _ U p
  exact HilbertianFields.HilbertianProofs.LosTheorem₂.irreducible_ultrapower_iff_eventually (F := HilbertianFields.FieldUltrapower₂ U K) U (HilbertianFields.ultrapowerMk₂ U)
    (fun x => Ideal.Quotient.eq_zero_iff_mem) Ideal.Quotient.mk_surjective p
