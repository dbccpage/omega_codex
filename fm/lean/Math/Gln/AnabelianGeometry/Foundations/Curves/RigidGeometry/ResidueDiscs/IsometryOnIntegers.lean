import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.AnalyticSum
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLogarithm.PrincipalUnits

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

variable {q : ℕ} [Fact q.Prime] {E : Type} [Field E] {io : E →+* ℂ_[q]}

theorem mem_comap_padicComplexInt_iff (c : E) : c ∈ (PadicComplexInt q).comap io ↔ ‖io c‖ ≤ 1 := by
  rw [ValuationSubring.mem_comap]
  exact padicComplexInt_mem_iff_norm_le q _

theorem mem_comap_padicComplexInt_iff_isometry (σE : E ≃+* E) (hn : ∀ c : E, ‖io (σE c)‖ = ‖io c‖) (c : E) :
    c ∈ (PadicComplexInt q).comap io ↔ σE c ∈ (PadicComplexInt q).comap io := by
  rw [mem_comap_padicComplexInt_iff, mem_comap_padicComplexInt_iff, hn]

theorem valuation_isometry_le_iff (σE : E ≃+* E) (hn : ∀ c : E, ‖io (σE c)‖ = ‖io c‖) (x y : E) :
    ((PadicComplexInt q).comap io).valuation (σE x) ≤
        ((PadicComplexInt q).comap io).valuation (σE y) ↔
      ((PadicComplexInt q).comap io).valuation x ≤ ((PadicComplexInt q).comap io).valuation y := by
  rw [comap_valuation_le_iff_norm_le, comap_valuation_le_iff_norm_le, hn, hn]

theorem valuation_isometry_lt_iff (σE : E ≃+* E) (hn : ∀ c : E, ‖io (σE c)‖ = ‖io c‖) (x y : E) :
    ((PadicComplexInt q).comap io).valuation (σE x) <
        ((PadicComplexInt q).comap io).valuation (σE y) ↔
      ((PadicComplexInt q).comap io).valuation x < ((PadicComplexInt q).comap io).valuation y := by
  rw [← not_le, ← not_le, valuation_isometry_le_iff σE hn]

def isometryRestrictIntegers (σE : E ≃+* E) (hn : ∀ c : E, ‖io (σE c)‖ = ‖io c‖) :
    (PadicComplexInt q).comap io →+* (PadicComplexInt q).comap io :=
  σE.toRingHom.restrict _ _ (fun x hx => (mem_comap_padicComplexInt_iff_isometry σE hn x).1 hx)

theorem isometryRestrictIntegers_apply (σE : E ≃+* E) (hn : ∀ c : E, ‖io (σE c)‖ = ‖io c‖)
    (a : (PadicComplexInt q).comap io) : ((isometryRestrictIntegers σE hn a : (PadicComplexInt q).comap io) : E) =
      σE a := rfl

variable {FZ Fb : Type} [Field FZ] [Algebra E FZ] [Field Fb]
  [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]

theorem algebraMap_mem_discRing₂ (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb)
    (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb) (c : E)
    (hc : c ∈ (PadicComplexInt q).comap io) : algebraMap E FZ c ∈ G.discRing2 W := by
  refine ⟨(G.int_iff c).2 hc, ?_, fun V _ => V.2.1 c⟩
  rw [V.Defs_red_mem G ((G.int_iff c).2 hc), G.res_const c hc]
  exact W.2.1 _

theorem coeff_discExpansion_const (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb)
    (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb) (t : FZ)
    (ex : G.discRing2 W →+* PowerSeries ((PadicComplexInt q).comap io)) (h : G.IsDiscExp2 W t ex)
    (c : E) (hc : c ∈ (PadicComplexInt q).comap io) (i : ℕ) :
    ((PowerSeries.coeff i (ex ⟨algebraMap E FZ c, algebraMap_mem_discRing₂ G W c hc⟩) :
      (PadicComplexInt q).comap io) : E) = if i = 0 then c else 0 := by
  set cc : G.discRing2 W := ⟨algebraMap E FZ c, algebraMap_mem_discRing₂ G W c hc⟩
  set a : ℕ → E := fun i => ((PowerSeries.coeff i (ex cc) : (PadicComplexInt q).comap io) : E)
  have hqn : ‖(q : ℂ_[q])‖ < 1 := PadicSections.Y.norm_prime_lt_one_padicComplex₂
  have hq0 : 0 < ‖(q : ℂ_[q])‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : q.Prime).ne_zero)
  have bound : ∀ j n : ℕ, ‖io (c - ∑ i ∈ Finset.range n, a i * ((q : E) ^ (j + 1)) ^ i)‖ ≤
      (‖(q : ℂ_[q])‖ ^ (j + 1)) ^ n := by
    intro j n
    set ta : E := (q : E) ^ (j + 1)
    have hio : io ta = (q : ℂ_[q]) ^ (j + 1) := by simp [ta]
    have hta : ta ∈ (PadicComplexInt q).comap io := by
      rw [mem_comap_padicComplexInt_iff, hio, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hqn.le
    have hlt : ((PadicComplexInt q).comap io).valuation ta < 1 := by
      rw [← map_one ((PadicComplexInt q).comap io).valuation, ← not_le, comap_valuation_le_iff_norm_le, not_le, hio,
        map_one, norm_one, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hqn (Nat.succ_ne_zero j)
    obtain ⟨V, hV1, hVR, hVt⟩ := (h.2.2.2.2 ta hta hlt).1
    have h4 := (h.2.2.2.1 V hV1 hVR ta hVt).2.2 cc c (by simp [cc]) n
    rw [← map_pow, comap_valuation_le_iff_norm_le, map_pow, hio] at h4
    simp only [norm_pow] at h4
    exact h4
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have ih' : ∀ m < i, a m = if m = 0 then c else 0 := ih
    set x : E := (if i = 0 then c else 0) - a i
    have hx : ∀ ta : E, c - ∑ j ∈ Finset.range (i + 1), a j * ta ^ j = x * ta ^ i := by
      intro ta
      rw [Finset.sum_range_succ]
      by_cases hi : i = 0
      · subst hi; simp [x]
      · have hS : ∑ j ∈ Finset.range i, a j * ta ^ j = c := by
          rw [Finset.sum_eq_single 0]
          · have := ih' 0 (Nat.pos_of_ne_zero hi); rw [if_pos rfl] at this; rw [this, pow_zero, mul_one]
          · intro b _ hb
            have := ih' b (Finset.mem_range.1 ‹_›); rw [if_neg hb] at this; rw [this, zero_mul]
          · intro h0; exact absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero hi)) h0
        rw [hS]; simp only [x, if_neg hi]; ring
    have key : ∀ j : ℕ, ‖io x‖ ≤ ‖(q : ℂ_[q])‖ ^ (j + 1) := by
      intro j
      have hb := bound j (i + 1)
      rw [hx] at hb
      have e : ‖io (x * ((q : E) ^ (j + 1)) ^ i)‖ = ‖io x‖ * (‖(q : ℂ_[q])‖ ^ (j + 1)) ^ i := by
        rw [map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_pow, norm_pow]
      rw [e, pow_succ (‖(q : ℂ_[q])‖ ^ (j + 1)) i] at hb
      have hr : 0 < (‖(q : ℂ_[q])‖ ^ (j + 1)) ^ i := pow_pos (pow_pos hq0 _) _
      exact le_of_mul_le_mul_left (by linarith [hb, mul_comm ((‖(q : ℂ_[q])‖ ^ (j + 1)) ^ i) ‖io x‖]) hr
    have hx0 : io x = 0 := by
      by_contra hne
      have hp : 0 < ‖io x‖ := norm_pos_iff.2 hne
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hp hqn
      have := key n
      have : ‖(q : ℂ_[q])‖ ^ (n + 1) ≤ ‖(q : ℂ_[q])‖ ^ n :=
        pow_le_pow_of_le_one (norm_nonneg _) hqn.le (Nat.le_succ n)
      linarith
    have : x = 0 := by
      rw [← map_zero io] at hx0; exact io.injective hx0
    simp only [x, sub_eq_zero] at this
    exact this.symm

theorem discExpansion_const_eq_C (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb)
    (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb) (t : FZ)
    (ex : G.discRing2 W →+* PowerSeries ((PadicComplexInt q).comap io)) (h : G.IsDiscExp2 W t ex)
    (c : E) (hc : c ∈ (PadicComplexInt q).comap io) :
    ex ⟨algebraMap E FZ c, algebraMap_mem_discRing₂ G W c hc⟩ = PowerSeries.C ⟨c, hc⟩ := by
  ext i
  rw [PowerSeries.coeff_C]
  rw [coeff_discExpansion_const G W t ex h c hc i]
  split_ifs <;> rfl

end K
end PadicSections
