import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.FiniteSums
import Gln.AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem tS_finset_sum_mul (hF : DivisorPlaceFiniteness ka K) (pi : B.HPlace ka K → Kˣ) (S : Finset (B.HPlace ka K))
    {ι : Type} (s : Finset ι) (c : ι → PadicAlgCl l) (y : ι → HE.GK K → PadicAlgCl l)
    (χ : Ide ka K →* (PadicAlgCl l)ˣ) {m : ℕ} (hm : 0 < m) :
    tS pi S (fun t => ∑ r ∈ s, c r * y r t) χ m = ∑ r ∈ s, c r * tS pi S (y r) χ m := by
  rw [tS_eq_sum_traceSumTerm hF pi S _ χ hm]
  simp only [tS_eq_sum_traceSumTerm hF pi S _ χ hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · simp
  · simp only [traceSumTerm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring

theorem indFun_congr {G E : Type} [Group G] [Fintype G] [DecidableEq G] [Field E]
    (C : Subgroup G) (d1 d2 : DecidablePred (· ∈ C)) (η : C →* Eˣ) :
    @indFun G E _ _ _ _ C d1 η = @indFun G E _ _ _ _ C d2 η := by
  cases Subsingleton.elim d1 d2; rfl

theorem indFun_one {G E : Type} [Group G] [Fintype G] [DecidableEq G] [Field E] [CharZero E]
    (C : Subgroup G) [DecidablePred (· ∈ C)] (η : C →* Eˣ) :
    indFun C η 1 = (C.index : E) := by
  have hC : (Fintype.card C : E) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∀ x : G, x * 1 * x⁻¹ ∈ C := fun x => by simp [C.one_mem]
  simp only [indFun, dif_pos (h1 _)]
  have : ∀ x : G, ((η ⟨x * 1 * x⁻¹, h1 x⟩ : Eˣ) : E) = 1 := fun x => by
    have : (⟨x * 1 * x⁻¹, h1 x⟩ : C) = 1 := by ext; simp
    rw [this, map_one, Units.val_one]
  rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  have hidx := C.card_mul_index
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hidx
  field_simp
  exact_mod_cast hidx.symm

theorem dvd_big {d e n c : ℕ} (hl : l.Prime) (hd : d ∣ e * l ^ n) (he : 0 < e)
    (hn : c + d ≤ n) : l ^ c ∣ e * l ^ n / d := by
  have hd0 : d ≠ 0 := by
    rintro rfl; rw [zero_dvd_iff] at hd
    exact (Nat.mul_pos he (pow_pos hl.pos n)).ne' hd
  apply Nat.dvd_div_of_mul_dvd
  set b := d.factorization l
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self d l
  have hcop : Nat.Coprime l (d / l ^ b) := Nat.coprime_ordCompl hl hd0
  have hd' : d / l ^ b ∣ e :=
    (Nat.Coprime.pow_right n hcop.symm).dvd_of_dvd_mul_right ((Nat.ordCompl_dvd d l).trans hd)
  have hb : b ≤ d := by
    have h1 : l ^ b ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.ordProj_dvd d l)
    exact ((Nat.lt_pow_self hl.one_lt).le).trans h1
  rw [← hsplit, mul_comm (l ^ b), mul_assoc, ← pow_add]
  exact mul_dvd_mul hd' (pow_dvd_pow l (by omega))

theorem eventually_tS_eq_tS_of_excluded_places (hF : DivisorPlaceFiniteness ka K) (pi : B.HPlace ka K → Kˣ) (S S' : Finset (B.HPlace ka K))
    (hSS : S' ⊆ S) (N : Subgroup (HE.GK K)) [N.Normal] (hp : IsPGroup l (HE.GK K ⧸ N))
    (φ : HE.GK K ⧸ N → PadicAlgCl l) (h1 : φ 1 = 0) (χ : Ide ka K →* (PadicAlgCl l)ˣ) {e : ℕ}
    (he : 0 < e) : ∃ n0 : ℕ, ∀ n ≥ n0,
      tS pi S (fun t => φ (QuotientGroup.mk t)) χ (e * l ^ n) =
        tS pi S' (fun t => φ (QuotientGroup.mk t)) χ (e * l ^ n) := by
  have hl := (Fact.out : l.Prime)
  choose c hc using fun x : B.HPlace ka K => hp (QuotientGroup.mk (frX x))
  refine ⟨∑ x ∈ S, (c x + x.deg), fun n hn => ?_⟩
  have hm : 0 < e * l ^ n := Nat.mul_pos he (pow_pos hl.pos n)
  rw [tS_eq_sum_traceSumTerm hF pi S _ χ hm, tS_eq_sum_traceSumTerm hF pi S' _ χ hm]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hd := (mem_placesDegreeDvd_iff hF hm x).1 hx
  by_cases hxS : x ∈ S
  · by_cases hxS' : x ∈ S'
    · simp [hxS, hxS']
    · rw [if_neg (not_not.2 hxS), if_pos hxS']
      have hle : c x + x.deg ≤ n :=
        (Finset.single_le_sum (f := fun x => c x + x.deg) (fun _ _ => Nat.zero_le _) hxS).trans hn
      obtain ⟨q, hq⟩ := dvd_big hl hd he hle
      have hpow : (QuotientGroup.mk (frX x ^ (e * l ^ n / x.deg)) : HE.GK K ⧸ N) = 1 := by
        rw [QuotientGroup.mk_pow, hq, pow_mul, hc x, one_pow]
      simp only [traceSumTerm, hpow, h1, mul_zero]
  · have hxS' : x ∉ S' := fun h => hxS (hSS h)
    simp [hxS, hxS']

end FunctionFieldLFunctionRoots
end G
end PadicSections
