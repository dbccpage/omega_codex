import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.MaximalIdealPowers

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime] (d : ℕ)

abbrev truncatedSeriesRing (k : ℕ) : Type := padicIntMvPowerSeries p d ⧸ (padicSeriesMaximalIdeal p d ^ k)

variable {d}

theorem toZModPow_eq_iff_pow_dvd_sub₂ (n : ℕ) (x y : ℤ_[p]) :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ (p : ℤ_[p]) ^ n ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]

theorem finsupp_apply_le_degree (M : Fin d →₀ ℕ) (i : Fin d) : M i ≤ M.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (M j)) (Finset.mem_univ i)

theorem truncatedSeriesRing_finite (k : ℕ) : Finite (truncatedSeriesRing p d k) := by
  classical
  have : ∀ n : ℕ, NeZero (p ^ n) := fun n => ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : Finite {M : Fin d →₀ ℕ // M.degree < k} := by
    refine Finite.of_injective (fun M : {M : Fin d →₀ ℕ // M.degree < k} =>
      fun i => (⟨M.1 i, lt_of_le_of_lt (finsupp_apply_le_degree M.1 i) M.2⟩ : Fin k)) ?_
    intro M M' h
    apply Subtype.ext
    ext i
    have := congrArg Fin.val (congrFun h i)
    simpa using this
  let Φ : truncatedSeriesRing p d k → ∀ M : {M : Fin d →₀ ℕ // M.degree < k}, ZMod (p ^ (k - M.1.degree)) :=
    fun q M => PadicInt.toZModPow _ (coeff M.1 q.out)
  refine Finite.of_injective Φ fun q q' h => ?_
  rw [← Ideal.Quotient.mk_out q, ← Ideal.Quotient.mk_out q', Ideal.Quotient.eq, mem_maximalIdeal_pow_iff_dvd_coeff₂]
  intro M
  by_cases hM : M.degree < k
  · rw [map_sub]
    exact (toZModPow_eq_iff_pow_dvd_sub₂ p _ _ _).1 (congrFun h ⟨M, hM⟩)
  · rw [Nat.sub_eq_zero_of_le (not_lt.1 hM), pow_zero]
    exact one_dvd _

theorem truncatedSeriesRing_pow_smul (k : ℕ) (x : truncatedSeriesRing p d k) : (p ^ k : ℕ) • x = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.mul_mem_right _ _ ?_
  have hp : ((p : ℕ) : padicIntMvPowerSeries p d) ∈ padicSeriesMaximalIdeal p d := by
    have e : ((p : ℕ) : padicIntMvPowerSeries p d) = C (p : ℤ_[p]) := by simp
    rw [e]
    exact Ideal.subset_span (Set.mem_insert _ _)
  rw [Nat.cast_pow]
  exact Ideal.pow_mem_pow hp k

def compatibleFamiliesSubring : Subring (∀ k : ℕ, ZMod (p ^ k)) where
  carrier := {s | ∀ k k' (h : k ≤ k'), ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k)) (s k') = s k}
  mul_mem' := fun {a b} ha hb k k' h => by
    simp only [Pi.mul_apply, map_mul, ha k k' h, hb k k' h]
  one_mem' := fun k k' h => by simp only [Pi.one_apply, map_one]
  add_mem' := fun {a b} ha hb k k' h => by
    simp only [Pi.add_apply, map_add, ha k k' h, hb k k' h]
  zero_mem' := fun k k' h => by simp only [Pi.zero_apply, map_zero]
  neg_mem' := fun {a} ha k k' h => by simp only [Pi.neg_apply, map_neg, ha k k' h]

theorem exists_padicInt_of_compatible (x : ∀ k : ℕ, ZMod (p ^ k))
    (hx : ∀ k k' (h : k ≤ k'), ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k)) (x k') = x k) :
    ∃ c : ℤ_[p], ∀ k, PadicInt.toZModPow k c = x k := by
  let f : ∀ k : ℕ, compatibleFamiliesSubring p →+* ZMod (p ^ k) := fun k =>
    (Pi.evalRingHom (fun k => ZMod (p ^ k)) k).comp (compatibleFamiliesSubring p).subtype
  have hf : ∀ (k1 k2) (hk : k1 ≤ k2), (ZMod.castHom (pow_dvd_pow p hk) _).comp (f k2) = f k1 :=
    fun k1 k2 hk => RingHom.ext fun s => s.2 k1 k2 hk
  refine ⟨PadicInt.lift hf ⟨x, hx⟩, fun k => ?_⟩
  have := congrArg (fun φ => φ ⟨x, hx⟩) (PadicInt.lift_spec hf k)
  simpa [f] using this

theorem exists_series_of_compatible_maximalIdeal_pow_classes (x : ∀ k, truncatedSeriesRing p d k)
    (hx : ∀ k k' (f : padicIntMvPowerSeries p d), k ≤ k' → Ideal.Quotient.mk _ f = x k' →
      Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) f = x k) :
    ∃ f : padicIntMvPowerSeries p d, ∀ k, Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) f = x k := by
  classical
  let r : ∀ k, padicIntMvPowerSeries p d := fun k => (x k).out
  have hrk : ∀ k, Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (r k) = x k := fun k =>
    Ideal.Quotient.mk_out _
  have hcomp : ∀ k k', k ≤ k' → r k' - r k ∈ padicSeriesMaximalIdeal p d ^ k := by
    intro k k' h
    rw [← Ideal.Quotient.eq, hx k k' (r k') h (hrk k'), hrk k]
  have hcoef : ∀ M : Fin d →₀ ℕ, ∃ c : ℤ_[p], ∀ n, PadicInt.toZModPow n c =
      PadicInt.toZModPow n (coeff M (r (n + M.degree))) := by
    intro M
    refine exists_padicInt_of_compatible p _ (fun n n' h => ?_)
    have e : ∀ a : ℤ_[p], ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) (PadicInt.toZModPow n' a) =
        PadicInt.toZModPow n a := fun a => by
      rw [← PadicInt.zmod_cast_comp_toZModPow n n' h]; rfl
    rw [e, toZModPow_eq_iff_pow_dvd_sub₂, ← map_sub]
    have := (mem_maximalIdeal_pow_iff_dvd_coeff₂ p (n + M.degree) _).1
      (hcomp (n + M.degree) (n' + M.degree) (by omega)) M
    rwa [Nat.add_sub_cancel] at this
  choose c hc using hcoef
  let F : padicIntMvPowerSeries p d := fun M => c M
  refine ⟨F, fun k => ?_⟩
  rw [← hrk k, Ideal.Quotient.eq, mem_maximalIdeal_pow_iff_dvd_coeff₂]
  intro M
  by_cases hM : M.degree ≤ k
  · have hk : (k - M.degree) + M.degree = k := Nat.sub_add_cancel hM
    have h1 := (toZModPow_eq_iff_pow_dvd_sub₂ p _ _ _).1 (hc M (k - M.degree))
    have h2 : (p : ℤ_[p]) ^ (k - M.degree) ∣
        coeff M (r (k - M.degree + M.degree)) - coeff M (r k) := by
      have := (mem_maximalIdeal_pow_iff_dvd_coeff₂ p k _).1 (hcomp k _ hk.ge) M
      rwa [map_sub] at this
    rw [map_sub, show coeff M F = c M from rfl]
    have e : c M - coeff M (r k) = (c M - coeff M (r (k - M.degree + M.degree))) +
        (coeff M (r (k - M.degree + M.degree)) - coeff M (r k)) := by ring
    rw [e]
    exact dvd_add h1 h2
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hM), pow_zero]
    exact one_dvd _

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
