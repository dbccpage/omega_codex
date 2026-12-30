import Gln.GaussianModel.AllRanks.DegreeOnePrimes.PrimeIdeals
import Gln.GaussianModel.AllRanks.AmbientModel.LucasCongruence

noncomputable section

namespace Grand.FPrime
open GaussianFoundations Maass RankTwoForms.Planes NumberField Filter Module
open GaussianFoundations.Motives (Qbar)
variable {F : Type} [Field F] [NumberField F] {τ : Scale} {L : Lin} [World L] (𝔭 : FPrime F) (W : AllFields τ L) (e : F →+* Qbar) {V : L.Div} {r : ℝ} {a b c : F}

def div : L.Div := (W.wide e).div (some 𝔭.place)

theorem div_nonneg : 0 ≤ 𝔭.div W e := (W.wide e).div_nonneg _
@[simp] theorem divisorDegree_div : ddeg (𝔭.div W e) = (finrank ℚ F : ℝ)⁻¹ := ((W.wide e).divisorDegree_div _).trans (W.unit_wide e)
theorem posDiv : PosDiv (𝔭.div W e) := ⟨𝔭.div_nonneg W e, by simp [finrank_pos]⟩

theorem div_inf {𝔭 𝔮 : FPrime F} (h : 𝔭 ≠ 𝔮) : 𝔭.div W e ⊓ 𝔮.div W e = 0 := (W.wide e).div_inf fun k => h (place_injective (Option.some.inj k))

theorem div_le : 𝔭.div W e ≤ W.splitting.div 𝔭.p := by
  rw [AllFields.splitting_div, ← W.part_rat (e.comp (Rat.castHom F)), ← W.sum_part]
  refine .trans (fun z => le_mul_of_one_le_left (𝔭.div_nonneg W e z) (Nat.one_le_cast.2 (Motives.Fields.NumberFieldEmbedding.weight_pos (some 𝔭.place))))
    (Finset.single_le_sum (fun v _ => W.part_nonneg e v) (a := some 𝔭.place) (by simp [Motives.Fields.NumberFieldEmbedding.under_rat, mem_place]))

theorem smul_div_le (z : 0 ≤ r) : r • 𝔭.div W e ≤ r • W.splitting.div 𝔭.p := fun v => mul_le_mul_of_nonneg_left (𝔭.div_le W e v) z

def divisors : PrimeDivisors L (FPrime F) where
  div 𝔭 := (finrank ℚ F : ℝ) • 𝔭.div W e
  div_nonneg 𝔭 v := mul_nonneg (Nat.cast_nonneg _) (𝔭.div_nonneg W e v)
  divisorDegree_div 𝔭 := by simp [finrank_pos.ne']
  div_inf h := Subtype.ext <| funext fun z =>
    (mul_min_of_nonneg _ _ (Nat.cast_nonneg (finrank ℚ F))).symm.trans (mul_eq_zero_of_right _ (congrArg (·.1 z) (div_inf W e h)))

theorem divisors_div : (divisors W e).div 𝔭 = (finrank ℚ F : ℝ) • 𝔭.div W e := rfl

theorem smul_div_eq (r : ℝ) : r • 𝔭.div W e = (r / finrank ℚ F) • (divisors W e).div 𝔭 := by
  rw [divisors_div, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]

variable {𝔭 W e}

section
variable (z : 0 ≤ V) (d : V ≤ r • 𝔭.div W e)
include d

theorem le_rat : V ≤ max r 0 • W.splitting.div 𝔭.p :=
  (d.trans fun v => mul_le_mul_of_nonneg_right (le_max_left r 0) (𝔭.div_nonneg W e v) : V ≤ max r 0 • 𝔭.div W e).trans (𝔭.smul_div_le W e (le_max_right ..))

include z

theorem fact_infty : Fact (W.infty ⊓ V = 0) := RankTwoForms.Planes.fact_infty z (le_rat d)

theorem powers (h : c ∈ 𝔭.ring) : Powers (W.Integral V) (e c) := .of_abs e z d ((𝔭.adicAbv_place c).trans_le h)

theorem congruent (ha : a ∈ 𝔭.ring) (hb : b ∈ 𝔭.ring) (h : 𝔭.residue a = 𝔭.residue b) :
    Powers (W.Integral V) (e b) ∧ ∃ y, Powers (W.Integral V) y ∧ e a = e b + (𝔭.p : ℕ) * y :=
  let ⟨_, m, k⟩ := (residue_eq_iff ha hb).1 h
  ⟨powers z d hb, _, powers z d m, by simp [k]⟩

theorem fermat (h : c ∈ 𝔭.ring) : Fermat (W.Integral V) 𝔭.p (e c) := by
  simpa only [map_pow] using! congruent z d (pow_mem h 𝔭.p) h (by rw [residue_pow h, ZMod.pow_card])

theorem distinct (ha : a ∈ 𝔭.ring) (hb : b ∈ 𝔭.ring) (h : 𝔭.residue a ≠ 𝔭.residue b) : Distinct (W.Integral V) (e a) (e b) :=
  ⟨e.injective.ne (ne_of_apply_ne _ h), by
    rw [← sub_ne_zero, ← residue_sub ha hb, residue_ne_zero] at h
    simpa using powers z d (c := (a - b)⁻¹) (by rw [mem_ring, map_inv₀, norm_inv, h, inv_one])⟩

end

variable (e) in
theorem _root_.Grand.SplitsIn.fermat {q : Nat.Primes} (h : SplitsIn F q) (z : 0 ≤ V) (d : V ≤ r • W.splitting.div q) (c : 𝓞 F) : Fermat (W.Integral V) q (e c) := by
  have := RankTwoForms.Planes.fact_infty z d
  let j := e.comp (algebraMap (𝓞 F) F)
  have o (x) : Powers (W.Integral V) (j x) := .of_isIntegral ((RingOfIntegers.isIntegral x).map j.toIntAlgHom)
  obtain ⟨a, k⟩ := h c
  exact ⟨o c, _, o a, by simpa only [map_pow, map_add, map_mul, map_natCast] using! congrArg j (eq_add_of_sub_eq' k)⟩

end Grand.FPrime
