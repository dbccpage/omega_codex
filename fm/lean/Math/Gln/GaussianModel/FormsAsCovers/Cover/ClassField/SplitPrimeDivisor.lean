import Gln.GaussianModel.MaassForms.TwoLegs.Theta.Main
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.PlacesOverPrimes
import Gln.GaussianModel.AllRanks.DegreeOnePrimes.PrimeDivisor
import Gln.GaussianModel.AllRanks.AmbientModel.ErrorTermRules

namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Filter Topology NumberField Maass Maass.Legs Maass.Line Maass.Adelic
open Grand (FPrime SplitsIn)
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {F ι : Type} [Finite ι] [Field F] [NumberField F] (i : F →+* Qbar)

theorem eventually_div_eq : ∀ᶠ p : Nat.Primes in cofinite,
    W.splitting.div p = ∑ᶠ (𝔭 : Ideles.Place F) (_ : (p.1 : 𝓞 F) ∈ 𝔭.asIdeal), Real.logb p (Ideles.pnorm 𝔭) • (W.wide i).div (some 𝔭) := by
  filter_upwards [Subtype.val_injective.tendsto_cofinite (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop (discr F).natAbs)] with p (l : _ < p.1)
  have mem (𝔭 : Ideles.Place F) : some 𝔭 ∈ Adic.placesAbove₂ (Rat.castHom F) (some (GaussianFoundations.Theta.ratPrimes p).1) ↔ (p.1 : 𝓞 F) ∈ 𝔭.asIdeal := by
    simp [Motives.Fields.NumberFieldEmbedding.under_rat]
  rw [W.splitting_div, ← W.part_rat (i.comp (Rat.castHom F)), ← W.sum_part,
    ← Finset.sum_preimage some _ (Option.some_injective _).injOn _ fun v => by cases v <;> simp]
  refine .trans (Finset.sum_congr rfl fun 𝔭 m => ?_) (finsum_cond_eq_sum_of_cond_iff _ fun _ => (Finset.mem_preimage.trans (mem _)).symm).symm
  replace m := (mem 𝔭).1 (Finset.mem_preimage.1 m)
  have prime := Nat.prime_iff_prime_int.1 p.2
  have := (not_dvd_discr_iff_forall_mem F (𝓞 F) prime).1 (fun d => l.not_ge (Int.natAbs_le_of_dvd_ne_zero d (discr_ne_zero F))) 𝔭.asIdeal 𝔭.isPrime (by simpa)
  have : 𝔭.asIdeal.LiesOver (.span {(p.1 : ℤ)}) := (Ideal.liesOver_span_iff 𝔭.isPrime.ne_top prime).2 (by simpa)
  simp [AllFields.part, Motives.Fields.NumberFieldEmbedding.weight, Ideal.ramificationIdx_eq_one, Ideles.pnorm, ← Ideal.pow_inertiaDeg p.1, Real.logb_pow,
    Real.logb_self_eq_one (Nat.one_lt_cast.2 p.2.one_lt)]

theorem pnorm_of_splits {p : Nat.Primes} (h : SplitsIn F p) {v : Ideles.Place F} (m : (p.1 : 𝓞 F) ∈ v.asIdeal) : Ideles.pnorm v = p := by
  let _ := Ideal.Quotient.field v.asIdeal
  have : CharP (𝓞 F ⧸ v.asIdeal) p := (CharP.charP_iff_prime_eq_zero p.2).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m)
  refine Eq.trans (Nat.card_congr (Equiv.subtypeUnivEquiv fun x => ?_).symm) (Subfield.card_bot (𝓞 F ⧸ v.asIdeal) p)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (Subfield.mem_bot_iff_pow_eq_self _ p).2 (Ideal.Quotient.eq.2 (Ideal.mem_of_dvd _ (h c) m))

theorem eventually_distAt_le : ∀ᶠ p : Nat.Primes in cofinite, SplitsIn F p → ∀ {r ε : ℝ} {X Y : L.Sub ι}, 0 < r →
    (∀ f, distAt (r • FPrime.div ⟨p, f⟩ W i) X Y ≤ ε) → distAt (r • W.splitting.div p) X Y ≤ ε := by
  filter_upwards [eventually_div_eq W i, eventually_primesAbove.2 (FPrime.eventually_place F)] with p sum place split r ε X Y pos h
  have z := pos.le
  have norm {v} (m : v ∈ primesAbove F p) := pnorm_of_splits split (mem_primesAbove.1 m)
  rw [finsum_cond_eq_sum_of_cond_iff _ fun _ => mem_primesAbove.symm, Finset.sum_congr rfl (g := fun v => (W.wide i).div (some v)) fun v m => by
    rw [norm m, Real.logb_self_eq_one (Nat.one_lt_cast.2 p.2.one_lt), one_smul]] at sum
  refine le_of_mul_le_mul_left ?_ (Reduction.posDiv_prime W.splitting.toPrimeDivisors p pos).pos
  rw [sum, Finset.smul_sum, mul_distAt_sum _ _ (fun _ _ => smul_nonneg z (Wide.div_nonneg _ _)) fun _ _ _ _ ne => ?_, map_sum, Finset.sum_mul]
  · refine Finset.sum_le_sum fun v m => mul_le_mul_of_nonneg_left ?_ (divisor_degree_nonneg (smul_nonneg z (Wide.div_nonneg _ _)))
    obtain ⟨⟨q, f⟩, rfl⟩ := place v m (norm m ▸ p.2)
    obtain rfl : q = p := Subtype.ext ((FPrime.pnorm_place ⟨q, f⟩).symm.trans (norm m))
    exact h f
  · beta_reduce; rw [Probe.smul_inf z, Wide.div_inf _ (by simpa), smul_zero]

end FormsAsCovers.Cover.ClassField
