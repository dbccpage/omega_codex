import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusPlaces.FrobeniusIterates

noncomputable section

namespace PadicSections
namespace G
namespace DecompositionResidueMap

open HE FiniteConstantFieldAction FrobeniusIteration Polynomial

variable {K : Type} [Field K]

def rr (u : ValuationSubring (Cl K)) (z : Cl K) (hz : z ∈ u) : IsLocalRing.ResidueField u :=
  IsLocalRing.residue u ⟨z, hz⟩

theorem residue_eq_iff_valuation_sub_lt_one₂ (u : ValuationSubring (Cl K)) {z z' : Cl K} (hz : z ∈ u) (hz' : z' ∈ u) :
    rr u z hz = rr u z' hz' ↔ u.valuation (z - z') < 1 := by
  unfold rr
  show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ ↔ _
  rw [Ideal.Quotient.eq, ValuationSubring.valuation_lt_one_iff]
  rfl

theorem residueOfMem_pow (u : ValuationSubring (Cl K)) {z : Cl K} (hz : z ∈ u) (k : ℕ) :
    rr u (z ^ k) (u.pow_mem hz k) = rr u z hz ^ k := by
  unfold rr
  rw [← map_pow]
  rfl

def rmap (u : ValuationSubring (Cl K)) (d : GK K) (hd : ∀ a, d a ∈ u ↔ a ∈ u) :
    IsLocalRing.ResidueField u →+* IsLocalRing.ResidueField u :=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal u)
    ((IsLocalRing.residue u).comp ((d : Cl K →+* Cl K).restrict u u (fun x hx => (hd x).2 hx)))
    (fun x hx => by
      rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      rw [ValuationSubring.valuation_lt_one_iff] at hx
      exact small_map u d hd hx)

theorem residueMap_residueOfMem (u : ValuationSubring (Cl K)) (d : GK K) (hd : ∀ a, d a ∈ u ↔ a ∈ u) {z : Cl K}
    (hz : z ∈ u) : rmap u d hd (rr u z hz) = rr u (d z) ((hd z).2 hz) := rfl

def iota (u : ValuationSubring (Cl K)) :
    IsLocalRing.ResidueField (below u) →+* IsLocalRing.ResidueField u :=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal (below u))
    ((IsLocalRing.residue u).comp
      ((algebraMap K (Cl K)).restrict (below u) u (fun x hx => hx)))
    (fun x hx => by
      rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      rw [ValuationSubring.valuation_lt_one_iff] at hx
      exact (comap_valuation_lt_one_iff_map (algebraMap K (Cl K)) u x).1 hx)

theorem rmap_iota (u : ValuationSubring (Cl K)) (d : GK K) (hd : ∀ a, d a ∈ u ↔ a ∈ u)
    (z : IsLocalRing.ResidueField (below u)) : rmap u d hd (iota u z) = iota u z := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  show IsLocalRing.residue u _ = IsLocalRing.residue u _
  congr 1
  apply Subtype.ext
  show d (algebraMap K (Cl K) x) = algebraMap K (Cl K) x
  exact d.commutes x

theorem decomp_res (p : ℕ) (hp : p.Prime) [CharP (Cl K) p] (u : ValuationSubring (Cl K)) (n : ℕ)
    (hdeg : DegIs p u n) (ph : GK K) (hph : Fr p ph u n) (d : GK K) (hd : ∀ a, d a ∈ u ↔ a ∈ u)
    (m : ℕ) (hm : 1 ≤ m) (Y : Set (Cl K)) (hY : ∀ y ∈ Y, y ∈ u)
    (hYq : ∀ y ∈ Y, u.valuation (y ^ ((p ^ n) ^ m) - y) < 1) :
    ∃ a : ℕ, ∀ y ∈ Y, u.valuation (d y - (ph ^ a) y) < 1 := by
  classical
  obtain ⟨hn, hst, hfr⟩ := hph
  set q := p ^ n with hq
  set Q := q ^ m with hQ
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := Nat.one_lt_pow (by omega) hp1
  have hQ1 : 1 < Q := Nat.one_lt_pow (by omega) hq1
  set κ := IsLocalRing.ResidueField u
  have hpu : ((p : u) : Cl K) = 0 := by simp
  have hpκ : (p : κ) = 0 := by
    have : (p : u) = 0 := Subtype.ext (by simpa using hpu)
    rw [← map_natCast (IsLocalRing.residue u), this, map_zero]
  haveI : CharP κ p := (CharP.charP_iff_prime_eq_zero hp).2 hpκ
  haveI : Fact p.Prime := ⟨hp⟩
  let B : Subfield κ := (iterateFrobenius κ p (n * m)).eqLocusField (RingHom.id κ)
  have hmemB : ∀ ρ : κ, ρ ∈ B ↔ ρ ^ Q = ρ := by
    intro ρ
    show iterateFrobenius κ p (n * m) ρ = ρ ↔ _
    rw [iterateFrobenius_def, hQ, hq, ← pow_mul]
  have hfinB : (B : Set κ).Finite := by
    have hne : (X ^ Q - X : κ[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero κ hQ1
    refine ((X ^ Q - X : κ[X]).roots.toFinset.finite_toSet).subset ?_
    intro ρ hρ
    have h1 := (hmemB ρ).1 hρ
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_pow,
      eval_X, h1, sub_self]
  haveI : Finite B := hfinB.to_subtype
  have hfinv : Finite (IsLocalRing.ResidueField (below u)) :=
    Nat.finite_of_card_ne_zero (by rw [hdeg]; exact pow_ne_zero _ hp.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField (below u)) := Fintype.ofFinite _
  let A : Subfield κ := (iota u).fieldRange
  have hAB : A ≤ B := by
    rintro ρ ⟨z, rfl⟩
    rw [hmemB]
    have hz : z ^ q = z := by
      have := FiniteField.pow_card z
      rwa [Fintype.card_eq_nat_card, hdeg] at this
    rw [hQ, ← map_pow, pow_iter hz m]
  have hcardA : Nat.card A = q := by
    have h1 : Nat.card A = Nat.card (Set.range (iota u)) := rfl
    rw [h1, Nat.card_range_of_injective (iota u).injective, hdeg]
  let δ := rmap u d hd
  have hδB : ∀ ρ ∈ B, δ ρ ∈ B := by
    intro ρ hρ
    rw [hmemB] at hρ ⊢
    rw [← map_pow, hρ]
  have hδA : ∀ ρ ∈ A, δ ρ = ρ := by
    rintro ρ ⟨z, rfl⟩
    exact rmap_iota u d hd z
  obtain ⟨a, ha⟩ := finite_subfield_end_eq_pow_card A B hAB δ hδB hδA
  rw [hcardA] at ha
  refine ⟨a, fun y hy => ?_⟩
  have hyu := hY y hy
  have hyB : rr u y hyu ∈ B := by
    rw [hmemB, ← residueOfMem_pow u hyu]
    exact (residue_eq_iff_valuation_sub_lt_one₂ u _ hyu).2 (hYq y hy)
  have h1 : rr u (d y) ((hd y).2 hyu) = rr u y hyu ^ (q ^ a) := by
    rw [← residueMap_residueOfMem u d hd hyu]; exact ha _ hyB
  have hphu : ∀ k, ∀ b, (ph ^ k) b ∈ u ↔ b ∈ u := by
    intro k
    induction k with
    | zero => intro b; simp
    | succ k ih => intro b; rw [pow_succ', AlgEquiv.mul_apply, hst, ih]
  have h2 : rr u ((ph ^ a) y) ((hphu a y).2 hyu) = rr u y hyu ^ (q ^ a) := by
    rw [← residueOfMem_pow u hyu]
    exact (residue_eq_iff_valuation_sub_lt_one₂ u _ _).2 (fr_iter u ph q hst hfr a y hyu)
  have := (residue_eq_iff_valuation_sub_lt_one₂ u ((hd y).2 hyu) ((hphu a y).2 hyu)).1 (h1.trans h2.symm)
  exact this

end DecompositionResidueMap
end G
end PadicSections
