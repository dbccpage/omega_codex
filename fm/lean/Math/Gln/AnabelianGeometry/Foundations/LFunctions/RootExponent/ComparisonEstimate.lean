import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootExponent.ComparisonDivisibility
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.FiniteSumBound
import Gln.AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.Convergence

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem norm_trace_comparison_le (hF : DivisorPlaceFiniteness ka K) (pi : B.HPlace ka K → Kˣ) (S S' : Finset (B.HPlace ka K))
    (hSS : S' ⊆ S) (y : HE.GK K → PadicAlgCl l) (n a : ℕ)
    (hy1 : ∀ g j, l ^ a ∣ j → y (g ^ j) = n) (B0 : ℝ) (hB0 : 1 ≤ B0)
    (hy2 : ∀ g, ‖y g - n‖ ≤ B0) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (o : ℕ)
    (ho : 0 < o) (hch : ∀ x, ch x ^ o = 1) (k e : ℕ) (he : 1 ≤ e) (hSe : ∀ x ∈ S, x.deg * o ∣ e) (m : ℕ)
    (hm : 1 ≤ m) (N : ℕ) :
    ‖tS pi S' y (ch ^ (l ^ k)) (e * m * l ^ N) -
        (n : PadicAlgCl l) * tS pi S (fun _ => (1 : PadicAlgCl l)) ch (e * m * l ^ N * l ^ k) -
        (n : PadicAlgCl l) * ∑ x ∈ S \ S', (x.deg : PadicAlgCl l)‖ ≤
      B0 * ‖(l : PadicAlgCl l)‖ ^ (N - a) := by
  have hl : l.Prime := Fact.out
  have hlpos : 0 < l := hl.pos
  set M := e * m * l ^ N with hMdef
  have hM : 0 < M := by positivity
  have hMk : 0 < M * l ^ k := by positivity
  have hNM : l ^ N ∣ M := Dvd.intro_left _ rfl
  have hnn : ‖(n : PadicAlgCl l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ n
  have hL0 : 0 ≤ ‖(l : PadicAlgCl l)‖ := norm_nonneg _
  have hbd0 : 0 ≤ B0 * ‖(l : PadicAlgCl l)‖ ^ (N - a) := by positivity
  set P1 := placesDegreeDvd hF M
  set P2 := placesDegreeDvd hF (M * l ^ k)
  have hP12 : P1 ⊆ P2 := by
    intro x hx
    rw [mem_placesDegreeDvd_iff hF hMk]
    exact ((mem_placesDegreeDvd_iff hF hM x).1 hx).mul_right _
  have hSP : S \ S' = P1.filter (fun x => x ∈ S ∧ x ∉ S') := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1, h2⟩
      rw [mem_placesDegreeDvd_iff hF hM]
      exact ((Dvd.intro _ rfl).trans (hSe x h1)).trans
        (by rw [hMdef, mul_assoc]; exact Dvd.intro _ rfl)
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
  set f1 : B.HPlace ka K → PadicAlgCl l :=
    fun x => if x ∉ S' then traceSumTerm pi y (ch ^ (l ^ k)) M x else 0
  set f2 : B.HPlace ka K → PadicAlgCl l :=
    fun x => if x ∉ S then traceSumTerm pi (fun _ => (1 : PadicAlgCl l)) ch (M * l ^ k) x else 0
  set f3 : B.HPlace ka K → PadicAlgCl l :=
    fun x => if x ∈ S ∧ x ∉ S' then (x.deg : PadicAlgCl l) else 0
  have e1 : tS pi S' y (ch ^ (l ^ k)) M = ∑ x ∈ P1, f1 x := tS_eq_sum_traceSumTerm hF pi S' y _ hM
  have e2 : tS pi S (fun _ => (1 : PadicAlgCl l)) ch (M * l ^ k) = ∑ x ∈ P2, f2 x :=
    tS_eq_sum_traceSumTerm hF pi S _ ch hMk
  have e3 : ∑ x ∈ S \ S', (x.deg : PadicAlgCl l) = ∑ x ∈ P1, f3 x := by
    rw [hSP, Finset.sum_filter]
  have e4 : ∑ x ∈ P2, f2 x = ∑ x ∈ P2 \ P1, f2 x + ∑ x ∈ P1, f2 x :=
    (Finset.sum_sdiff hP12).symm
  have hform : tS pi S' y (ch ^ (l ^ k)) M -
        (n : PadicAlgCl l) * tS pi S (fun _ => (1 : PadicAlgCl l)) ch (M * l ^ k) -
        (n : PadicAlgCl l) * ∑ x ∈ S \ S', (x.deg : PadicAlgCl l) =
      ∑ x ∈ P1, (f1 x - (n : PadicAlgCl l) * f2 x - (n : PadicAlgCl l) * f3 x) -
        ∑ x ∈ P2 \ P1, (n : PadicAlgCl l) * f2 x := by
    rw [e1, e2, e3, e4, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hform]
  have hchn : ∀ z, ‖(ch z : PadicAlgCl l)‖ = 1 := fun z => norm_units_eq_one_of_pow_eq_one (ch z) o ho (hch z)
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hbd0 fun x hx => ?_
    have hd : x.deg ∣ M := (mem_placesDegreeDvd_iff hF hM x).1 hx
    obtain ⟨c0, hc0⟩ := hd
    have hdpos : 0 < x.deg := Nat.pos_of_ne_zero (by
      rintro h0; rw [h0, zero_mul] at hc0; exact hM.ne' hc0)
    have hMc : M / x.deg = c0 := by rw [hc0, Nat.mul_div_cancel_left _ hdpos]
    have hMkc : M * l ^ k / x.deg = c0 * l ^ k := by
      rw [hc0, mul_assoc, Nat.mul_div_cancel_left _ hdpos]
    have key : ‖(x.deg : PadicAlgCl l) * (y (frX x ^ c0) - n)‖ ≤
        B0 * ‖(l : PadicAlgCl l)‖ ^ (N - a) := by
      by_cases hc : l ^ a ∣ c0
      · rw [hy1 _ _ hc, sub_self, mul_zero, norm_zero]; exact hbd0
      · have hdv := prime_pow_sub_dvd_of_not_pow_dvd_div hl ⟨c0, hc0⟩ hM.ne' hNM (by rwa [hMc])
        rw [norm_mul, mul_comm B0]
        exact mul_le_mul (padicAlgCl_norm_natCast_le_pow_of_dvd hdv) (hy2 _) (norm_nonneg _) (by positivity)
    set u : PadicAlgCl l := (ch (piE pi (Finsupp.single x 1)) : PadicAlgCl l) with hu
    have hun : ‖u‖ = 1 := hchn _
    have hpw : ((ch ^ (l ^ k)) (piE pi (Finsupp.single x 1)) : PadicAlgCl l) ^ c0 =
        u ^ (c0 * l ^ k) := by
      rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]
    simp only [f1, f2, f3, traceSumTerm, hMc, hMkc, hpw]
    by_cases hS' : x ∈ S'
    · have hS : x ∈ S := hSS hS'
      rw [if_neg (not_not.2 hS'), if_neg (not_not.2 hS), if_neg (fun h => h.2 hS')]
      simp [hbd0]
    · by_cases hS : x ∈ S
      · have hoc : o ∣ c0 := by
          have h1 : x.deg * o ∣ x.deg * c0 := hc0 ▸ ((hSe x hS).trans
            (by rw [hMdef, mul_assoc]; exact Dvd.intro _ rfl))
          exact Nat.dvd_of_mul_dvd_mul_left hdpos h1
        obtain ⟨t, ht⟩ := hoc
        have hz : u ^ (c0 * l ^ k) = 1 := by
          rw [ht, mul_assoc, pow_mul, hu, ← Units.val_pow_eq_pow_val, hch, Units.val_one, one_pow]
        rw [if_pos hS', if_neg (not_not.2 hS), if_pos ⟨hS, hS'⟩, hz]
        have e6 : (x.deg : PadicAlgCl l) * 1 * y (frX x ^ c0) - (n : PadicAlgCl l) * 0 -
            (n : PadicAlgCl l) * (x.deg : PadicAlgCl l) =
            (x.deg : PadicAlgCl l) * (y (frX x ^ c0) - n) := by ring
        rw [e6]; exact key
      · rw [if_pos hS', if_pos hS, if_neg (fun h => hS h.1)]
        have e5 : (x.deg : PadicAlgCl l) * u ^ (c0 * l ^ k) * y (frX x ^ c0) -
            (n : PadicAlgCl l) * ((x.deg : PadicAlgCl l) * u ^ (c0 * l ^ k) * 1) -
            (n : PadicAlgCl l) * 0 =
            u ^ (c0 * l ^ k) * ((x.deg : PadicAlgCl l) * (y (frX x ^ c0) - n)) := by ring
        rw [e5, norm_mul, norm_pow, hun, one_pow, one_mul]
        exact key
  · rw [norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hbd0 fun x hx => ?_
    rw [Finset.mem_sdiff, mem_placesDegreeDvd_iff hF hMk, mem_placesDegreeDvd_iff hF hM] at hx
    have hlN : l ^ N ∣ x.deg := by
      exact prime_pow_dvd_of_dvd_mul_pow_of_not_dvd (E := e * m) (N := N) (k := k) hl (by positivity) hx.1 hx.2
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hnn).trans ?_
    by_cases hxS : x ∉ S
    · simp only [f2, if_pos hxS, traceSumTerm, norm_mul, norm_pow, hchn, one_pow, mul_one]
      refine (padicAlgCl_norm_natCast_le_pow_of_dvd hlN).trans ?_
      refine (pow_le_pow_of_le_one hL0 (PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l).le (Nat.sub_le N a)).trans ?_
      exact le_mul_of_one_le_left (by positivity) hB0
    · simp only [f2, if_neg hxS, norm_zero]; exact hbd0

end FunctionFieldLFunctionRoots
end G
end PadicSections
