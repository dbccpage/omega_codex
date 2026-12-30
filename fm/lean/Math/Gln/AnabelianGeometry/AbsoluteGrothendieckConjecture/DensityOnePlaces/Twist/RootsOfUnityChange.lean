import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.GaloisActionOnGenerators

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.CanonicalGeneratorTwist
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.LocalLinesDensityOne (Geo Ine IsPlaceOverPoint ClosedCyclicSubgroup₂)
open AbsoluteGrothendieck.GenusZeroProLGluing
noncomputable section
variable (l : ℕ) [Fact l.Prime]

def lp (a : ℕ) : ℕ+ := ⟨l ^ a, pow_pos (Fact.out : l.Prime).pos a⟩
def Rel {Ω : Type} [Field Ω] (ζ ζ' : ℕ+ → Ω) (h : ℤ_[l]) : Prop :=
  ∀ (a : ℕ) (n : ℤ), ζ' (lp l a) = ζ (lp l a) ^ n → (l : ℤ_[l]) ^ a ∣ h - n

theorem tw_rel {Ω : Type} [Field Ω] {ζ ζ' : ℕ+ → Ω} (h1 : ∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ))
    (h2 : ∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) (h3 : ∀ M : ℕ+, IsPrimitiveRoot (ζ' M) (M : ℕ))
    (h4 : ∀ M N : ℕ+, ζ' (M * N) ^ (N : ℕ) = ζ' M) : ∃ h : ℤ_[l]ˣ, Rel l ζ ζ' h := by
  have hp : l.Prime := Fact.out
  choose n _ hn using fun a : ℕ => (h1 (lp l a)).eq_pow_of_pow_eq_one (h3 (lp l a)).pow_eq_one
  have dv : ∀ (a : ℕ) (i j : ℤ), ζ (lp l a) ^ i = ζ (lp l a) ^ j → (l : ℤ) ^ a ∣ i - j := fun a i j e => by
    have h0 := (h1 (lp l a)).ne_zero (lp l a).ne_zero
    have := ((h1 (lp l a)).zpow_eq_one_iff_dvd (i - j)).1 (by rw [zpow_sub₀ h0, e, div_self (zpow_ne_zero _ h0)])
    exact_mod_cast this
  have e : ∀ a : ℕ, lp l (a + 1) = lp l a * lp l 1 := fun a => Subtype.ext (pow_add l a 1)
  have hi : ∀ i : ℕ, (l : ℤ) ^ i ∣ (n (i + 1) : ℤ) - (n i : ℤ) := fun i => dv i _ _ (by
    rw [zpow_natCast, zpow_natCast, hn i, ← h4 (lp l i) (lp l 1), ← e, ← hn (i + 1), ← h2 (lp l i) (lp l 1), ← e,
      ← pow_mul, ← pow_mul, mul_comm])
  let h := PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun i => (n i : ℤ)) l hi)
  have hh : ∀ a : ℕ, (l : ℤ_[l]) ^ a ∣ h - (n a : ℤ) := fun a => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ hi, map_intCast, sub_self]
  have hr : Rel l ζ ζ' h := fun a m hm => by
    obtain ⟨t, ht⟩ := dv a (n a) m (by rw [zpow_natCast, hn, hm])
    have : ((n a : ℤ) : ℤ_[l]) - m = (l : ℤ_[l]) ^ a * t := by exact_mod_cast congrArg (Int.cast : ℤ → ℤ_[l]) ht
    obtain ⟨s, hs⟩ := hh a
    exact ⟨s + t, by linear_combination hs + this⟩
  have hu : IsUnit h := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h5 => ?_)
    have h6 : (l : ℤ_[l]) ∣ ((n 1 : ℤ) : ℤ_[l]) := by
      have := (dvd_sub_right ((PadicInt.norm_lt_one_iff_dvd _).1 h5)).1 (by simpa using hh 1)
      exact this
    have h7 : l ∣ n 1 := by
      exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd (n 1 : ℤ)).1 ((PadicInt.norm_lt_one_iff_dvd _).2 h6)
    obtain ⟨c, hc⟩ := h7
    have h8 := (h1 (lp l 1)).pow_eq_one
    have h9 : ((lp l 1 : ℕ+) : ℕ) = l := pow_one l
    refine (h3 (lp l 1)).ne_one (by rw [h9]; exact hp.one_lt) ?_
    rw [h9] at h8
    rw [← hn, hc, pow_mul, h8, one_pow]
  exact ⟨hu.unit, hr⟩

theorem tw_core {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] {ζ ζ' : ℕ+ → Ω} {h : ℤ_[l]} (hr : Rel l ζ ζ' h)
    (h1 : ∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {π : Geo K Ω →* F} (hP : ProP l F) (hc : Continuous π)
    {ν ν' : Geo K Ω} {u : Ω} (hu : u ≠ 0)
    (a1 : ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = u → (ν : Ω ≃ₐ[RatFunc K] Ω) r = ζ M * r)
    (a2 : ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = u → (ν' : Ω ≃ₐ[RatFunc K] Ω) r = ζ' M * r)
    (hcy : (ν' : Ω ≃ₐ[RatFunc K] Ω) ∈ ClosedCyclicSubgroup₂ (ν : Ω ≃ₐ[RatFunc K] Ω)) : IsPadicPower₂ l (π ν) h (π ν') := by
  have := IsAlgClosure.isAlgebraic (R := RatFunc K) (K := Ω)
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc K)
  obtain ⟨ex, he, he1⟩ := AbsoluteGrothendieck.PuncturedLineInertia.proPPadicPowers_holds₂ l F (π ν) hP
  refine ⟨ex, he, he1, mul_inv_eq_one.1 (by_contra fun hne => ?_)⟩
  obtain ⟨N, n1, n2, n3⟩ := exists_open_normal_subset (isOpen_compl_singleton (x := _)) (Set.mem_compl_singleton_iff.2 (Ne.symm hne))
  refine n3 (a := _) ?_ rfl
  obtain ⟨j, hj⟩ := hP N n2 n1
  obtain ⟨r, hrM⟩ := IsAlgClosed.exists_pow_nat_eq u (lp l j).pos
  have hr0 : r ≠ 0 := fun e => hu (by rw [← hrM, e, zero_pow (lp l j).ne_zero])
  have hopen : IsOpen {γ : Geo K Ω | π ν' * (π γ)⁻¹ ∈ N ∧
      (γ : Ω ≃ₐ[RatFunc K] Ω) r = (ν' : Ω ≃ₐ[RatFunc K] Ω) r} := (n2.preimage (continuous_const.mul hc.inv)).inter
    (((AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.ge_ev_lc r).isOpen_fiber _).preimage continuous_subtype_val)
  have hcl : ν' ∈ closure (Subgroup.zpowers ν : Set (Geo K Ω)) := by
    rw [closure_subtype]
    have e := congrArg (fun H : Subgroup (Ω ≃ₐ[RatFunc K] Ω) => (H : Set (Ω ≃ₐ[RatFunc K] Ω)))
      (MonoidHom.map_zpowers (Geo K Ω).subtype ν)
    simp only [Subgroup.coe_map, Subgroup.coe_subtype] at e
    rw [e, ← Subgroup.topologicalClosure_coe]; exact hcy
  obtain ⟨γ, ⟨h3, h4⟩, hγ⟩ := mem_closure_iff.1 hcl _ hopen ⟨by rw [mul_inv_cancel]; exact N.one_mem, rfl⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hγ
  have hz : IsAlgebraic K (ζ (lp l j)) :=
    IsAlgebraic.of_pow (lp l j).pos (by rw [(h1 _).pow_eq_one]; exact isAlgebraic_one)
  rw [Subgroup.coe_zpow, zpow_apply_eq_zpow_mul ((h1 _).ne_zero (lp l j).ne_zero) (ν.2 _ hz) (a1 _ r hrM), a2 _ r hrM] at h4
  obtain ⟨t, ht⟩ := hr j m (mul_right_cancel₀ hr0 h4).symm
  have h2 : ex (Multiplicative.ofAdd t) ^ l ^ j ∈ N := hj ▸ Subgroup.pow_index_mem _ _
  have h5 : ex (Multiplicative.ofAdd h) = ex (Multiplicative.ofAdd t) ^ l ^ j * π (ν ^ m) := by
    rw [map_zpow, ← he1, ← map_zpow ex, ← map_pow ex, ← map_mul ex, ← ofAdd_nsmul, ← ofAdd_zsmul, ← ofAdd_add]
    congr 2
    simp only [nsmul_eq_mul, zsmul_eq_mul, mul_one, Nat.cast_pow]
    linear_combination ht
  rw [SetLike.mem_coe, h5, mul_inv_rev, ← mul_assoc]
  exact N.mul_mem h3 (N.inv_mem h2)

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.CanonicalGeneratorTwist
