import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.TameInertia.ValuationDecompositionGroup

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
open AbsoluteGrothendieck.SecondMomentDistributions (IsHom)
variable {k : Type} [Field k] [CharZero k] {O : ValuationSubring (Kb k)}

def isWildInertiaElement₂ (O : ValuationSubring (Kb k)) (ρ : AbsGaloisGroup₂ k) : Prop :=
  ∀ a : Kb k, a ≠ 0 → O.valuation (ρ a - a) < O.valuation a

theorem isWildInertiaElement_pow {ρ : AbsGaloisGroup₂ k} (hd : ρ ∈ Dec O) (h : isWildInertiaElement₂ O ρ) (n : ℕ) : isWildInertiaElement₂ O (ρ ^ n) := by
  intro a ha
  induction n with
  | zero => simpa using (Valuation.pos_iff _).2 ha
  | succ n ih =>
    have e : (ρ ^ (n + 1)) a - a = (ρ ^ n) (ρ a - a) + ((ρ ^ n) a - a) := by
      rw [pow_succ, AlgEquiv.mul_apply, map_sub]
      ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ ih
    rw [valuation_apply_eq_of_mem_decomposition ((Dec O).pow_mem hd n)]
    exact h a ha

theorem apply_eq_self_of_isWildInertiaElement_pow {ρ : AbsGaloisGroup₂ k} (hd : ρ ∈ Dec O) (h : isWildInertiaElement₂ O ρ) {m : ℕ} (hm : O.valuation (m : Kb k) = 1)
    {a : Kb k} (ha : (ρ ^ m) a = a) : ρ a = a := by
  by_contra hn
  have hb : ρ a - a ≠ 0 := sub_ne_zero.2 hn
  refine sum_range_ne_zero_of_valuation_sub_lt hm hb (fun i => (ρ ^ i) (ρ a - a)) (fun i => isWildInertiaElement_pow hd h i _ hb) ?_
  have e : ∀ i : ℕ, (ρ ^ i) (ρ a - a) = (ρ ^ (i + 1)) a - (ρ ^ i) a := fun i => by
    rw [pow_succ, AlgEquiv.mul_apply, map_sub]
  simp only [e]
  rw [Finset.sum_range_sub (fun i => (ρ ^ i) a), ha]
  simp

variable {l : ℕ} [Fact l.Prime]

theorem padicChar_map_one {U : Subgroup (AbsGaloisGroup₂ k)} {c : AbsGaloisGroup₂ k → ℤ_[l]} (hc : IsHom l U c) : c 1 = 0 := by
  have := hc.2 1 U.one_mem 1 U.one_mem
  simpa using this

theorem padicChar_map_pow {U : Subgroup (AbsGaloisGroup₂ k)} {c : AbsGaloisGroup₂ k → ℤ_[l]} (hc : IsHom l U c) {τ : AbsGaloisGroup₂ k} (hτ : τ ∈ U) (n : ℕ) :
    c (τ ^ n) = n * c τ := by
  induction n with
  | zero => simpa using padicChar_map_one hc
  | succ n ih =>
    rw [pow_succ, hc.2 _ (U.pow_mem hτ n) _ hτ, ih]
    push_cast
    ring

theorem padicChar_eq_zero_of_isWildInertiaElement {q : ℕ} (hq : q.Prime) (hl : q ≠ l) (hO : (q : Kb k) ∈ O.nonunits) {c : AbsGaloisGroup₂ k → ℤ_[l]}
    (hc : IsHom l (Inr O) c) {ρ : AbsGaloisGroup₂ k} (hρ : ρ ∈ Inr O) (h : isWildInertiaElement₂ O ρ) : c ρ = 0 := by
  by_contra hn
  have hpos : 0 < ‖c ρ‖ := norm_pos_iff.2 hn
  have h1 := (hc.1 1 (Inr O).one_mem).eventually (Metric.ball_mem_nhds (c 1) hpos)
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨L, hL, hs⟩ := (krullTopology_mem_nhds_one_iff k (Kb k) _).1 h1
  obtain ⟨n, hn0, hf⟩ := exists_pow_fixes_of_finiteDimensional L ρ
  obtain ⟨j, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0.ne' q hq.ne_one
  have hv := cop_nat (O := O) ((Nat.Prime.coprime_iff_not_dvd hq).2 hm) hO
  have h2 : ρ ^ q ^ j ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro a ha
    refine apply_eq_self_of_isWildInertiaElement_pow ((Dec O).pow_mem hρ.1 _) (isWildInertiaElement_pow hρ.1 h _) hv ?_
    rw [← pow_mul]
    exact hf a ha
  have h3 : c (ρ ^ q ^ j) ∈ Metric.ball (c 1) ‖c ρ‖ := hs h2 ((Inr O).pow_mem hρ _)
  have h4 : ‖(q : ℤ_[l])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hq).2 hl.symm)
  rw [padicChar_map_one hc, padicChar_map_pow hc hρ, mem_ball_zero_iff, norm_mul, Nat.cast_pow, norm_pow, h4] at h3
  simp at h3

end AbsoluteGrothendieck.ThricePuncturedLine
