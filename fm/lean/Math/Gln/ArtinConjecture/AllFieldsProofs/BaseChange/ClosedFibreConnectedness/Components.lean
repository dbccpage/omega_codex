import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.HartshorneTwoEquationConnectedness
open IsLocalRing ArtinAllFields

def Meets {R : Type} [CommRing R] (a c : Ideal R) : Prop := ∃ Q : Ideal R, Q.IsPrime ∧ Q.height ≤ 3 ∧ a ≤ Q ∧ c ≤ Q

theorem Meets.symm {R : Type} [CommRing R] {a c : Ideal R} (h : Meets a c) : Meets c a :=
  h.imp fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h4, h3⟩

theorem meets_connected_of_two_le {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [IsCM R]
    (x : Fin 2 → R) (h : 2 ≤ (Ideal.span (Set.range x)).height) {a b : Ideal R}
    (ha : a ∈ (Ideal.span (Set.range x)).minimalPrimes) (hb : b ∈ (Ideal.span (Set.range x)).minimalPrimes) :
    Relation.ReflTransGen (fun u v => Meets u v ∧ v ∈ (Ideal.span (Set.range x)).minimalPrimes) a b := by
  classical
  set I0 := Ideal.span (Set.range x) with hI0
  by_contra hn
  have fin := Ideal.finite_minimalPrimes_of_isNoetherianRing R I0
  set S1 := fin.toFinset.filter (fun c => Relation.ReflTransGen (fun u v => Meets u v ∧ v ∈ I0.minimalPrimes) a c) with hS1
  set S2 := fin.toFinset.filter (fun c => ¬ Relation.ReflTransGen (fun u v => Meets u v ∧ v ∈ I0.minimalPrimes) a c) with hS2
  set I := S1.inf id with hI
  set J := S2.inf id with hJ
  have aS : a ∈ S1 := Finset.mem_filter.2 ⟨fin.mem_toFinset.2 ha, .refl⟩
  have bS : b ∈ S2 := Finset.mem_filter.2 ⟨fin.mem_toFinset.2 hb, hn⟩
  have IJ : I * J ≤ I0.radical := by
    rw [← Ideal.sInf_minimalPrimes]
    refine le_sInf fun c hc => ?_
    by_cases k : Relation.ReflTransGen (fun u v => Meets u v ∧ v ∈ I0.minimalPrimes) a c
    · exact Ideal.mul_le_left.trans (Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨fin.mem_toFinset.2 hc, k⟩))
    · exact Ideal.mul_le_right.trans (Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨fin.mem_toFinset.2 hc, k⟩))
  obtain ⟨n, hpow⟩ := Ideal.exists_pow_le_of_le_radical_of_fg IJ (IsNoetherian.noetherian (I * J))
  set q := Ideal.Quotient.mk I0 with hq
  set I' := (I ^ n).map q with hI'
  set J' := (J ^ n).map q with hJ'
  have prod : I' * J' = ⊥ := by
    rw [hI', hJ', ← Ideal.map_mul, ← mul_pow, Ideal.map_eq_bot_iff_le_ker, hq, Ideal.mk_ker]
    exact hpow
  have cm : IsCM (R ⧸ I0) := IsCM.quotient x (by simpa using h)
  have ht : 2 ≤ (I' ⊔ J').height := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun Q' hQ' => ?_
    have := hQ'.1.1
    have le := hQ'.1.2
    set Q := Q'.comap q with hQ
    have hIQ : I ^ n ≤ Q := Ideal.map_le_iff_le_comap.1 (le_sup_left.trans le)
    have hJQ : J ^ n ≤ Q := Ideal.map_le_iff_le_comap.1 (le_sup_right.trans le)
    have hI1 : I ≤ Q := Ideal.IsPrime.le_of_pow_le hIQ
    have hJ1 : J ≤ Q := Ideal.IsPrime.le_of_pow_le hJQ
    obtain ⟨c, hc, cQ⟩ := (Ideal.IsPrime.inf_le' (inferInstanceAs Q.IsPrime)).1 hI1
    obtain ⟨e, he, eQ⟩ := (Ideal.IsPrime.inf_le' (inferInstanceAs Q.IsPrime)).1 hJ1
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
    obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
    have h4 : ¬ Q.height ≤ 3 := fun k => he2 (hc2.tail ⟨⟨Q, inferInstance, k, cQ, eQ⟩, fin.mem_toFinset.1 he1⟩)
    have h0 : Set.range x ⊆ (Q : Set R) := by
      refine Set.Subset.trans Ideal.subset_span (b := (I0 : Set R)) ?_
      exact (fin.mem_toFinset.1 hc1).1.2.trans cQ
    have h5 := Ideal.height_le_height_add_encard_of_subset (Set.range x) h0
    have h6 : Q.map q = Q' := Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective Q'
    rw [← hI0, ← hq, h6] at h5
    have h7 : (Set.range x).encard ≤ 2 := by
      rw [← Set.image_univ]
      exact (Set.encard_image_le x Set.univ).trans (by simp)
    by_contra hlt
    refine h4 (h5.trans ?_)
    have : Q'.height ≤ 1 := by
      have := not_le.1 hlt
      rw [show (2 : ℕ∞) = 1 + 1 from rfl] at this
      exact Order.le_of_lt_add_one this
    calc Q'.height + (Set.range x).encard ≤ 1 + 2 := add_le_add this h7
      _ = 3 := rfl
  obtain ⟨l, hl, reg, hlen⟩ := IsCM.exists_regular (I' ⊔ J') (n := 2) (by exact_mod_cast ht)
  obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 hlen
  have hu : ∀ y, u * y = 0 → y = 0 := by
    intro y hy
    have := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).1 reg).1
    exact this (by simpa using hy)
  have huv : ∀ y z, v * y = u * z → ∃ t, y = u * t := by
    intro y z hy
    have h2 := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).1 reg).2
    have h3 := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).1 h2).1
    have : Submodule.Quotient.mk y = (0 : QuotSMulTop u (R ⧸ I0)) := by
      refine h3 ?_
      simp only [smul_zero]
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, hy]
      exact Submodule.smul_mem_pointwise_smul z u ⊤ trivial
    obtain ⟨t, -, ht⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 this)
    exact ⟨t, ht.symm⟩
  obtain ⟨i1, hi1, j1, hj1, eu⟩ := Submodule.mem_sup.1 (hl u (by simp))
  obtain ⟨i2, hi2, j2, hj2, ev⟩ := Submodule.mem_sup.1 (hl v (by simp))
  have z : ∀ i ∈ I', ∀ j ∈ J', i * j = 0 := fun i hi j hj => by
    simpa [prod] using Ideal.mul_mem_mul hi hj
  have hvu : v * i1 = u * i2 := by
    linear_combination z i1 hi1 j2 hj2 - z i2 hi2 j1 hj1 - i1 * ev + i2 * eu
  obtain ⟨t, et⟩ := huv i1 i2 hvu
  have : Nontrivial (R ⧸ I0) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top ha.1.1.ne_top ha.1.2)
  have : IsLocalRing (R ⧸ I0) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have bot : I' = ⊥ ∨ J' = ⊥ := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self t with ht | ht
    · right
      have hu' : u ∈ I' := by
        obtain ⟨t', rfl⟩ := ht
        have : u = i1 * (t'⁻¹ : (R ⧸ I0)ˣ).1 := by rw [et, mul_assoc, Units.mul_inv, mul_one]
        rw [this]; exact I'.mul_mem_right _ hi1
      exact (Submodule.eq_bot_iff _).2 fun j hj => hu j (z u hu' j hj)
    · left
      have hu' : u ∈ J' := by
        obtain ⟨t', ht'⟩ := ht
        have : u = j1 * (t'⁻¹ : (R ⧸ I0)ˣ).1 := by
          rw [show j1 = u * (1 - t) by linear_combination eu - et, ← ht', mul_assoc, Units.mul_inv, mul_one]
        rw [this]; exact J'.mul_mem_right _ hj1
      exact (Submodule.eq_bot_iff _).2 fun i hi => hu i (by rw [mul_comm]; exact z i hi u hu')
  rcases bot with k | k
  · rw [hI', Ideal.map_eq_bot_iff_le_ker, hq, Ideal.mk_ker] at k
    have := hb.1.1
    obtain ⟨c, hc, cb⟩ := (Ideal.IsPrime.inf_le' hb.1.1).1 (Ideal.IsPrime.le_of_pow_le (k.trans hb.1.2))
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
    have hc1 := fin.mem_toFinset.1 hc1
    exact hn ((hb.2 hc1.1 cb).antisymm cb ▸ hc2)
  · rw [hJ', Ideal.map_eq_bot_iff_le_ker, hq, Ideal.mk_ker] at k
    have := ha.1.1
    obtain ⟨c, hc, ca⟩ := (Ideal.IsPrime.inf_le' ha.1.1).1 (Ideal.IsPrime.le_of_pow_le (k.trans ha.1.2))
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
    have hc1 := fin.mem_toFinset.1 hc1
    exact hc2 ((ha.2 hc1.1 ca).antisymm ca ▸ .refl)

theorem meets_connected {R : Type} [CommRing R] [IsRegularLocalRing R]
    (x : Fin 2 → R) {a b : Ideal R}
    (ha : a ∈ (Ideal.span (Set.range x)).minimalPrimes) (hb : b ∈ (Ideal.span (Set.range x)).minimalPrimes) :
    Relation.ReflTransGen (fun u v => Meets u v ∧ v ∈ (Ideal.span (Set.range x)).minimalPrimes) a b := by
  have := RegularLocalRings.isDomain R
  have := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ (A := R)
  have := RegularLocalRings.ufd (A := R)
  set I0 := Ideal.span (Set.range x) with hI0
  by_cases h : 2 ≤ I0.height
  · exact meets_connected_of_two_le x h ha hb
  obtain ⟨G, hG, hG1⟩ : ∃ G ∈ I0.minimalPrimes, G.height ≤ 1 := by
    by_contra k
    push Not at k
    rw [Ideal.height_eq_inf_minimalPrimes] at h
    exact h (le_iInf₂ fun G hG => by
      have := Order.add_one_le_of_lt (k G hG)
      rwa [one_add_one_eq_two] at this)
  have := hG.1.1
  have hx : Set.range x ⊆ (G : Set R) := Ideal.subset_span.trans hG.1.2
  have key : ∀ c ∈ I0.minimalPrimes, Meets c G := by
    intro c hc
    have := hc.1.1
    have hc2 : c.height ≤ 2 := by
      have h1 := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes I0 c hc
      refine h1.trans ?_
      have h2 := (Cardinal.toENat.monotone' (Submodule.spanRank_span_le_card (Set.range x) (R := R)))
      exact h2.trans ((Cardinal.toENat.monotone' Cardinal.mk_range_le).trans (by simp))
    obtain ⟨π, hπ⟩ : ∃ π, G = Ideal.span {π} := by
      by_cases g0 : G = ⊥
      · exact ⟨0, by simp [g0]⟩
      obtain ⟨π, hπG, hπ⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot ‹G.IsPrime› g0
      refine ⟨π, Ideal.eq_span_singleton_of_height_eq_one (hG1.antisymm ?_) hπG hπ⟩
      exact Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 fun e => g0 (Ideal.height_eq_zero_iff_eq_bot.1 e))
    have ne : c ⊔ G ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      (sup_le (le_maximalIdeal hc.1.1.ne_top) (le_maximalIdeal hG.1.1.ne_top))
    obtain ⟨Q, hQ⟩ := Ideal.nonempty_minimalPrimes ne
    have := hQ.1.1
    have le := hQ.1.2
    refine ⟨Q, inferInstance, ?_, le_sup_left.trans le, le_sup_right.trans le⟩
    rw [hπ] at hQ
    rw [← IsCM.height_add_height (le_sup_left.trans le)]
    exact (add_le_add hc2 (Ideal.map_height_le_one_of_mem_minimalPrimes hQ)).trans le_rfl
  exact (Relation.ReflTransGen.single (b := G) ⟨key a ha, hG⟩).tail ⟨(key b hb).symm, hb⟩

end ArtinAllFieldsProofs.HartshorneTwoEquationConnectedness
