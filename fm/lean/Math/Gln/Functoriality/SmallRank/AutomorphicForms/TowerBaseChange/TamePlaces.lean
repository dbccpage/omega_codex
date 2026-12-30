import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.AllPlaces
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.style.haveILetI false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem small_of_dvd {w : Pl k} {p M : ℕ} (hp : p.Prime) (le : p ≤ M) (d : p ∣ Ideal.absNorm w.asIdeal) : Small M w := by
  refine ⟨p, hp, le, ?_⟩
  haveI := w.isMaximal
  letI := Ideal.Quotient.field w.asIdeal
  haveI : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  letI := Fintype.ofFinite (𝓞 k ⧸ w.asIdeal)
  obtain ⟨n, a, b⟩ := FiniteField.card (𝓞 k ⧸ w.asIdeal) (ringChar (𝓞 k ⧸ w.asIdeal))
  rw [absNorm_eq_card, Nat.card_eq_fintype_card, b] at d
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, (Nat.prime_dvd_prime_iff_eq hp a).1 (hp.dvd_of_dvd_pow d)]
  exact ringChar.Nat.cast_ringChar
theorem exists_weakBaseChange_of_mem_isobaricSupport [IsCMField k] (I : In) (bt : BaseChangeAlongTowers) (hk : IsUnramifiedCMField k) {B} {h : k ≤ k'} (t : Tower B k k') {A : Isob k} {w} {a} :
    ∀ {A' : Isob k'}, Unit A → Unit A' → WBC h A A' → a ∈ isobaricSupport A' w →
      ∃ π ∈ A, ∃ P ≤ A', Unit P ∧ WBC h {π} P ∧ a ∈ isobaricSupport P w := by
  induction A using Multiset.induction_on with
  | empty =>
    intro A' _ _ e m
    have r := ((I.wops k k' h 0 0 A' A').2 e).2.1
    have : A' = 0 := by_contra fun n => (rank_pos n).ne' (r.trans (by simp [rank]))
    simp [this, isobaricSupport] at m
  | cons π A ih =>
    intro A' u u' e m
    have l1 : ({π} : Isob k) ≤ π ::ₘ A := by simp
    have l2 : A ≤ π ::ₘ A := Multiset.le_cons_self _ _
    obtain ⟨P, p1, p2⟩ := bt.1 k hk B k' h _ t (u.of_le l1)
    obtain ⟨D, d1, d2⟩ := bt.1 k hk B k' h _ t (u.of_le l2)
    obtain rfl := isWeakBaseChange_unique I u' (p1.add d1) e (((I.wops k k' h {π} A P D).2 p2).1 d2)
    rw [isobaric_support_add_eq, Multiset.mem_add] at m
    rcases m with m | m
    · exact ⟨π, by simp, P, Multiset.le_add_right _ _, p1, p2, m⟩
    · obtain ⟨ρ, a1, Q, a2, a3⟩ := ih (u.of_le l2) d1 d2 m
      exact ⟨ρ, Multiset.mem_cons_of_mem a1, Q, a2.trans (Multiset.le_add_left _ _), a3⟩
theorem hilbertNinetyTame_of_principalSeries (I : In) (bt : BaseChangeAlongTowers) (tm : Term) (hp : HilbertNinetyPrincipalSeries) : HilbertNinetyTame := fun k _ _ hk S A cS u sc H => by
  refine hp k hk S ∅ A cS u sc fun k₁ _ _ h A₁ R₁ S₁ X₁ t h₁ _ u₁ e sR d c fX gX => ?_
  obtain ⟨k', _, _, le, A', a1, a2, a3, a4, a5, a6, a7⟩ := tm k₁ h₁ R₁ S₁ X₁ A₁ u₁ (fun v m => (sR v m).1) d c fX gX (rank A)
  refine ⟨k', inferInstance, inferInstance, le, A', a1, a2, a3, a4, a5, a6, fun w m a ma => ?_⟩
  have t' : Tower ∅ k k' := (towerF _ k k₁ t).2.1 k' ((towerF _ k₁ k' a2).2.2.1 ∅ (Set.empty_subset _))
  have e' : WBC (h.trans le) A A' := ((I.wops k k₁ h A A A₁ A₁).2 e).2.2.2.2.2 k' le A' a6
  obtain ⟨qc, ns⟩ := a7 w m
  obtain ⟨π, mπ, P, lP, uP, eP, mP⟩ := exists_weakBaseChange_of_mem_isobaricSupport I bt hk t' u a5 e' ma
  have uπ : Unit {π} := unit_one.2 (u π mπ)
  have nS : und (h.trans le) w ∉ S := placeUnder_trans h le w ▸ (sR _ m).2.1
  rcases H _ nS π mπ with s | ⟨p1, p2, p3⟩
  · by_contra ne
    have c := mem_sup I mP
    have r : dm a ≤ π.rk := c.2.trans ((((I.wops k k' _ {π} {π} P P).2 eP).2.1).trans (rank_one π)).le
    have rA : π.rk ≤ rank A := Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ mπ)
    have := c.1.pos
    obtain ⟨η, c1, c2, -, c3⟩ := I.tame _ a c.1 (by omega) (qc _ this (r.trans rA) (Nat.coprime_of_dvd fun p hp x y =>
      s (small_placeBelow_of_small _ (small_of_dvd hp ((Nat.le_of_dvd this x).trans r) y))))
    rw [ns a ma η c1 c3, orderOf_one] at c2
    exact Nat.not_prime_one c2
  · exact (bt.2 k hk _ k' _ {π} P w t' uπ uP eP).2.2.2.2.2 _ ((support_singleton_eq_local_support π _).trans p2.supp)
      ((I.glob k _ π.f _ π.2).2.2.2.1.symm ▸ p1) p3 (ns.mono (isobaric_support_mono lP w)) a mP
end AutomorphicTensorProduct
