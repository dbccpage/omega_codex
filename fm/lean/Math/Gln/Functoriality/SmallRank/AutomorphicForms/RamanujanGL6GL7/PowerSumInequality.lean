import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.AbstractStatement
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace GLSevenPowerSums

theorem powerSum_add₆ (s t : Multiset ℂ) (m : ℕ) : pw (s + t) m = pw s m + pw t m := by
  simp [pw]

theorem powerSum_scale₃ (c : ℂ) (U : Multiset ℂ) (m : ℕ) : pw (sc c U) m = c ^ m * pw U m := by
  induction U using Multiset.induction_on with
  | empty => simp [pw, sc]
  | cons a s ih =>
    simp only [pw, sc, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [ih, mul_pow, mul_add]

theorem powerSum_singleton (u : ℂ) (m : ℕ) : pw {u} m = u ^ m := by simp [pw]

theorem prod_sc (c : ℂ) (U : Multiset ℂ) : (sc c U).prod = c ^ U.card * U.prod := by
  induction U using Multiset.induction_on with
  | empty => simp [sc]
  | cons a s ih =>
    simp only [sc, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    rw [ih]; ring

theorem prod_inv (c : ℂ) (U : Multiset ℂ) (h : ∀ z ∈ U, z ≠ 0) :
    (U.map fun z => c * z⁻¹).prod * U.prod = c ^ U.card := by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := h a (Multiset.mem_cons_self a s)
    have hs := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    calc c * a⁻¹ * (s.map fun z => c * z⁻¹).prod * (a * s.prod)
        = (a⁻¹ * a) * c * ((s.map fun z => c * z⁻¹).prod * s.prod) := by ring
      _ = c ^ (s.card + 1) := by rw [hs, inv_mul_cancel₀ ha]; ring

theorem norm_prod (U : Multiset ℂ) (h : IsUnitaryMultiset U) : ‖U.prod‖ = 1 := by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, h a (Multiset.mem_cons_self a s),
      ih fun z hz => h z (Multiset.mem_cons_of_mem hz), one_mul]

theorem norm_sc {r : ℝ} (hr : 0 ≤ r) {U : Multiset ℂ} (h : IsUnitaryMultiset U) {a : ℂ} (ha : a ∈ sc (r : ℂ) U) :
    ‖a‖ = r := by
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 ha
  rw [norm_mul, h w hw, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

theorem central {x y : ℝ} (hx : 1 < x) (hy : y = x⁻¹) {U : Multiset ℂ} (hc : U.card = 3) (hU : IsUnitaryMultiset U)
    {u c : ℂ} (hu : ‖u‖ = 1)
    (h : (sc (x : ℂ) U + {u} + sc (y : ℂ) U).map (fun z => c * z⁻¹) = sc (x : ℂ) U + {u} + sc (y : ℂ) U) :
    (sc (x : ℂ) U + {u} + sc (y : ℂ) U).prod / c ^ 3 = u := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y < 1 := by rw [hy]; exact inv_lt_one_of_one_lt₀ hx
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hyx : (y : ℂ) * (x : ℂ) = 1 := by
    rw [hy]; push_cast; exact inv_mul_cancel₀ hxc
  have hUp := norm_prod U hU
  have hne : ∀ z ∈ U, z ≠ 0 := fun z hz h0 => by
    have := hU z hz; rw [h0] at this; simp at this
  set t := sc (x : ℂ) U + {u} + sc (y : ℂ) U with ht
  have hprod : t.prod = U.prod ^ 2 * u := by
    rw [ht, Multiset.prod_add, Multiset.prod_add, prod_sc, prod_sc, hc, Multiset.prod_singleton]
    calc (x : ℂ) ^ 3 * U.prod * u * ((y : ℂ) ^ 3 * U.prod)
        = ((y : ℂ) * (x : ℂ)) ^ 3 * (U.prod ^ 2 * u) := by ring
      _ = _ := by rw [hyx]; ring
  have htn : ‖t.prod‖ = 1 := by
    rw [hprod, norm_mul, norm_pow, hUp, hu]; norm_num
  have hmem : ∀ z ∈ t, ‖z‖ = x ∨ ‖z‖ = 1 ∨ ‖z‖ = y := by
    intro z hz
    rcases Multiset.mem_add.1 hz with hz | hz
    · rcases Multiset.mem_add.1 hz with hz | hz
      · exact Or.inl (norm_sc hx0.le hU hz)
      · rw [Multiset.mem_singleton.1 hz]; exact Or.inr (Or.inl hu)
    · exact Or.inr (Or.inr (norm_sc hy0.le hU hz))
  have htne : ∀ z ∈ t, z ≠ 0 := fun z hz h0 => by
    rcases hmem z hz with h' | h' | h' <;> rw [h0, norm_zero] at h' <;> linarith
  have hcard : t.card = 7 := by
    simp [ht, sc, hc]
  have h7 := prod_inv c t htne
  rw [h, hcard] at h7
  have hc1 : ‖c‖ = 1 := by
    have : ‖c‖ ^ 7 = 1 := by rw [← norm_pow, ← h7, norm_mul, htn]; norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) (by norm_num)).1 this
  have hc0 : c ≠ 0 := fun h0 => by rw [h0, norm_zero] at hc1; norm_num at hc1
  have hf : ∀ z, z ≠ 0 → ‖c * z⁻¹‖ = ‖z‖⁻¹ := fun z _ => by
    rw [norm_mul, hc1, one_mul, norm_inv]
  have hxy : y * x = 1 := by rw [hy]; exact inv_mul_cancel₀ hx0.ne'
  have f1 : t.filter (fun z => ‖z‖ = x) = sc (x : ℂ) U := by
    rw [ht, Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.2, Multiset.filter_eq_nil.2,
      Multiset.filter_eq_nil.2]
    · simp
    · intro z hz; rw [norm_sc hy0.le hU hz]; linarith
    · intro z hz; rw [Multiset.mem_singleton.1 hz, hu]; linarith
    · intro z hz; exact norm_sc hx0.le hU hz
  have f2 : t.filter (fun z => ‖c * z⁻¹‖ = x) = sc (y : ℂ) U := by
    have key : ∀ z ∈ t, (‖c * z⁻¹‖ = x ↔ ‖z‖ = y) := by
      intro z hz
      rw [hf z (htne z hz), hy]
      constructor
      · intro e; rw [← e, inv_inv]
      · intro e; rw [e, inv_inv]
    rw [Multiset.filter_congr key, ht, Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_nil.2,
      Multiset.filter_eq_nil.2, Multiset.filter_eq_self.2]
    · simp
    · intro z hz; exact norm_sc hy0.le hU hz
    · intro z hz; rw [Multiset.mem_singleton.1 hz, hu]; linarith
    · intro z hz; rw [norm_sc hx0.le hU hz]; linarith
  have f3 : sc (x : ℂ) U = (sc (y : ℂ) U).map (fun z => c * z⁻¹) := by
    rw [← f1, ← f2]
    conv_lhs => rw [← h]
    rw [Multiset.filter_map]
    rfl
  have hS := prod_inv c (sc (y : ℂ) U) (fun z hz h0 => by
    have := norm_sc hy0.le hU hz; rw [h0, norm_zero] at this; linarith)
  rw [← f3, prod_sc, prod_sc, show (sc (y : ℂ) U).card = 3 by simp [sc, hc], hc] at hS
  have h3 : U.prod ^ 2 = c ^ 3 := by
    rw [← hS]
    calc U.prod ^ 2 = ((y : ℂ) * (x : ℂ)) ^ 3 * U.prod ^ 2 := by rw [hyx]; ring
      _ = _ := by ring
  rw [hprod, h3]
  field_simp

theorem pt {g g2 u a p : ℂ} {x : ℝ} (hx : 1000 ≤ x) (hu : ‖u‖ = 1) (h : ‖g‖ * (2 - ‖g‖) ≤ ‖g2‖)
    (ha : a = ((x + x⁻¹ : ℝ) : ℂ) * g + u) (hp : p = ((x ^ 2 + (x ^ 2)⁻¹ : ℝ) : ℂ) * g2 + u ^ 2) :
    37 / 10 * (2 * ‖a‖ ^ 2 + 2 - ‖a + u‖ ^ 2) ≤
      31 / 30 * ((x ^ 2)⁻¹ * ‖p‖ ^ 2) + 31 * (x ^ 2)⁻¹ + 4 * ‖a‖ ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hpar := parallelogram_law_with_norm ℂ a u
  rw [hu] at hpar
  set X := (x ^ 2)⁻¹ with hX
  have hX0 : 0 < X := by positivity
  have hXx : X * x ^ 2 = 1 := by rw [hX]; exact inv_mul_cancel₀ (by positivity)
  have hX1 : X ≤ 1 := by
    rw [hX]; exact inv_le_one_of_one_le₀ (by nlinarith)
  set G := ‖g‖ with hG
  have hG0 : 0 ≤ G := norm_nonneg g
  set b := ‖a - u‖ with hb
  have hbG : b = (x + x⁻¹) * G := by
    rw [hb, ha, add_sub_cancel_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hred : 2 * ‖a‖ ^ 2 + 2 - ‖a + u‖ ^ 2 = b ^ 2 := by nlinarith
  rw [hred]
  have hxi : x⁻¹ * x = 1 := inv_mul_cancel₀ hx0.ne'
  have hxi2 : x⁻¹ ^ 2 = X := by rw [hX, inv_pow]
  have hxi0 : 0 < x⁻¹ := by positivity
  have hb2 : b ^ 2 = (x ^ 2 + 2 + X) * G ^ 2 := by
    rw [hbG, ← hxi2]
    have : (x + x⁻¹) ^ 2 = x ^ 2 + 2 * (x⁻¹ * x) + x⁻¹ ^ 2 := by ring
    rw [mul_pow, this, hxi]; ring
  have hA : 0 ≤ ‖a‖ ^ 2 := by positivity
  have hy0 : 0 ≤ ‖p‖ ^ 2 := by positivity
  by_cases hc : G ≤ 1 / 30
  · set w := ‖g2‖ with hw
    have hw0 : 0 ≤ w := norm_nonneg g2
    have h1 : (x ^ 2 + X) * w ≤ ‖p‖ + 1 := by
      have e1 : p - u ^ 2 = ((x ^ 2 + X : ℝ) : ℂ) * g2 := by rw [hp, add_sub_cancel_right]
      have e2 : ‖p - u ^ 2‖ = (x ^ 2 + X) * w := by
        rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [← e2]
      calc ‖p - u ^ 2‖ ≤ ‖p‖ + ‖u ^ 2‖ := norm_sub_le _ _
        _ = ‖p‖ + 1 := by rw [norm_pow, hu]; norm_num
    have h2 : x ^ 2 * w ≤ ‖p‖ + 1 := by nlinarith
    have h3 : (x ^ 2 * w) ^ 2 ≤ 31 / 30 * ‖p‖ ^ 2 + 31 := by
      have : (x ^ 2 * w) ^ 2 ≤ (‖p‖ + 1) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      nlinarith [sq_nonneg (‖p‖ - 30)]
    have h4 : x ^ 2 * w ^ 2 ≤ 31 / 30 * (X * ‖p‖ ^ 2) + 31 * X := by
      have := mul_le_mul_of_nonneg_left h3 hX0.le
      have e : X * (x ^ 2 * w) ^ 2 = (X * x ^ 2) * (x ^ 2 * w ^ 2) := by ring
      rw [e, hXx, one_mul] at this
      linarith
    have h5 : 59 / 30 * G ≤ w := by
      have : G * (59 / 30) ≤ G * (2 - G) := mul_le_mul_of_nonneg_left (by linarith) hG0
      linarith
    have h6 : (59 / 30 * G) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
    have hxx : 300 ≤ x ^ 2 := by nlinarith
    have h7 : (x ^ 2 + 2 + X) ≤ 101 / 100 * x ^ 2 := by linarith
    have h8 : b ^ 2 ≤ 101 / 100 * x ^ 2 * G ^ 2 := by
      rw [hb2]; exact mul_le_mul_of_nonneg_right h7 (by positivity)
    have h9 : x ^ 2 * (59 / 30 * G) ^ 2 ≤ x ^ 2 * w ^ 2 := mul_le_mul_of_nonneg_left h6 (by positivity)
    have h10 : 0 ≤ x ^ 2 * G ^ 2 := by positivity
    have e9 : x ^ 2 * (59 / 30 * G) ^ 2 = 3481 / 900 * (x ^ 2 * G ^ 2) := by ring
    have e8 : 101 / 100 * x ^ 2 * G ^ 2 = 101 / 100 * (x ^ 2 * G ^ 2) := by ring
    rw [e9] at h9
    rw [e8] at h8
    linarith
  · have hc' : 1 / 30 < G := not_le.1 hc
    have hb33 : 33 ≤ b := by
      rw [hbG]
      have : x * G ≤ (x + x⁻¹) * G := mul_le_mul_of_nonneg_right (by linarith) hG0
      nlinarith
    have hab : b - 1 ≤ ‖a‖ := by
      have := norm_sub_le a u
      rw [hu] at this
      linarith
    have h1 : (b - 1) ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ (by linarith) hab 2
    have h2 : 0 ≤ 31 / 30 * (X * ‖p‖ ^ 2) := by positivity
    have h3 : 37 / 10 * b ^ 2 ≤ 4 * (b - 1) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hb33) (sub_nonneg.2 hb33)]
    linarith

end GLSevenPowerSums
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace GLSevenPowerSums

theorem mean_add₂ (h1 : MeanC) (A : Sys) {φ ψ : A.P → ℝ} {s m m' : ℝ} (a : Mean A.q φ s m)
    (b : Mean A.q ψ s m') : Mean A.q (fun v => φ v + ψ v) s (m + m') :=
  (h1 A.P A.q A.plc φ ψ s m m').2.1 a b

theorem mean_const_mul₂ (h1 : MeanC) (A : Sys) {φ : A.P → ℝ} {s m : ℝ} (c : ℝ) (a : Mean A.q φ s m) :
    Mean A.q (fun v => c * φ v) s (c * m) :=
  (h1 A.P A.q A.plc φ φ s m m).2.2.1 c a

theorem mle (h1 : MeanC) (A : Sys) {φ ψ : A.P → ℝ} {s m m' : ℝ} (a : Mean A.q φ s m)
    (b : Mean A.q ψ s m') (h : ∀ᶠ v in cofinite, φ v ≤ ψ v) : m ≤ m' :=
  (h1 A.P A.q A.plc φ ψ s m m').2.2.2.1 a b h

theorem no_false (h1 : MeanC) (h2 : MeanA) (A : Sys) (hf : ∀ᶠ _v : A.P in cofinite, False) : False := by
  have hJ := (h2 A).2.1
  have := mle h1 A hJ (mean_const_mul₂ h1 A 0 hJ) (hf.mono fun _ h => h.elim)
  norm_num at this

theorem sum_le_sd (A : Sys) (a : A.C → ℕ) (ha : ∀ ρ, a ρ ≤ 1 ∧ (a ρ = 1 → A.du ρ = ρ))
    (M : Multiset A.C) : (M.map a).sum ≤ A.sd M := by
  induction M using Multiset.induction_on with
  | empty => simp [Sys.sd]
  | cons r s ih =>
    simp only [Sys.sd] at ih ⊢
    rw [Multiset.map_cons, Multiset.sum_cons]
    by_cases hr : A.du r = r
    · rw [Multiset.filter_cons_of_pos (p := fun ρ => A.du ρ = ρ) _ hr, Multiset.card_cons]
      have := (ha r).1
      omega
    · rw [Multiset.filter_cons_of_neg (p := fun ρ => A.du ρ = ρ) _ hr]
      have h0 : a r = 0 := by
        have := (ha r).1
        by_contra h
        exact hr ((ha r).2 (by omega))
      omega

theorem sd_le (A : Sys) (M : Multiset A.C) : A.sd M ≤ M.card :=
  Multiset.card_le_card (Multiset.filter_le _ _)

theorem multisetInner_singleton_self₂ (A : Sys) (π : A.C) : A.ip {π} {π} = 1 := by simp [Sys.ip]

theorem multisetInner_pair_self (A : Sys) {π κ : A.C} (h : κ ≠ π) : A.ip {π, κ} {π, κ} = 2 := by
  simp [Sys.ip, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, h, h.symm]

theorem localParameterMultiset_singleton (A : Sys) (π : A.C) (v : A.P) : A.localParameterMultiset {π} v = A.sa π v := by simp [Sys.localParameterMultiset]

theorem localParameterMultiset_pair (A : Sys) (π κ : A.C) (v : A.P) : A.localParameterMultiset {π, κ} v = A.sa π v + A.sa κ v := by
  simp [Sys.localParameterMultiset, Multiset.insert_eq_cons]

theorem q_pos (A : Sys) (v : A.P) : 0 < A.q v := by
  have := A.plc.1 v
  linarith

theorem mean_small (h1 : MeanC) (A : Sys) {e : ℝ} (he : 0 < e) :
    Mean A.q (A.J fun v => A.q v ^ (-(2 * e))) 1 0 := by
  refine (h1 A.P A.q A.plc (A.J fun v => A.q v ^ (-(2 * e))) 0 1 0 0).2.2.2.2.2.2.1 ?_
  refine Summable.of_nonneg_of_le ?_ ?_ (A.plc.2 (1 + 2 * e) (by linarith))
  · intro v
    have := q_pos A v
    unfold Sys.J
    split_ifs <;> positivity
  · intro v
    have hv := q_pos A v
    have e1 : A.q v ^ (-(1 + 2 * e)) = A.q v ^ (-(2 * e)) * A.q v ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hv]; congr 1; ring
    rw [e1]
    unfold Sys.J
    split_ifs
    · exact le_rfl
    · rw [zero_mul]; positivity

theorem pw_one_sc_add_singleton_add_sc {x y : ℝ} (hy : y = x⁻¹) (U : Multiset ℂ) (u : ℂ) :
    pw (sc (x : ℂ) U + {u} + sc (y : ℂ) U) 1 = ((x + x⁻¹ : ℝ) : ℂ) * pw U 1 + u := by
  rw [powerSum_add₆, powerSum_add₆, powerSum_scale₃, powerSum_scale₃, powerSum_singleton, hy]
  push_cast
  ring

theorem pw_two_sc_add_singleton_add_sc {x y : ℝ} (hy : y = x⁻¹) (U : Multiset ℂ) (u : ℂ) :
    pw (sc (x : ℂ) U + {u} + sc (y : ℂ) U) 2 = ((x ^ 2 + (x ^ 2)⁻¹ : ℝ) : ℂ) * pw U 2 + u ^ 2 := by
  rw [powerSum_add₆, powerSum_add₆, powerSum_scale₃, powerSum_scale₃, powerSum_singleton, hy]
  push_cast
  ring

end GLSevenPowerSums

end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6

open GLSevenPowerSums in
theorem abstractTemperednessRankSeven_of (h1 : MeanC) (h2 : MeanA) (h3 : MeanB) (p : P7) (sh : Shape) (s : TopShiftCountLeThree) : AbstractTemperednessRankSeven := by
  intro A π κ c hrk hc
  rcases (sh A π).2 hrk with hB | ⟨e, he, hS⟩
  · exact hB
  exfalso
  obtain ⟨he3, Y, hY, hYe, hM⟩ := s A π e he hS
  have hqt : Tendsto A.q cofinite atTop := (h1 A.P A.q A.plc 0 0 0 0 0).2.2.2.2.2.2.2
  have norms_le_uniformBound : ∀ᶠ v in cofinite, 1000 ≤ A.q v ^ e :=
    ((tendsto_rpow_atTop he).comp hqt).eventually_ge_atTop 1000
  have hx1 : ∀ v, 1 < A.q v ^ e := fun v =>
    Real.one_lt_rpow (by have := A.plc.1 v; linarith) he
  have hxy : ∀ v, A.q v ^ (-e) = (A.q v ^ e)⁻¹ := fun v => Real.rpow_neg (q_pos A v).le e
  have hloc : ∀ᶠ v in cofinite, ∃ U u, A.Sh π e U {u} v ∧ A.sa κ v = {u} := by
    filter_upwards [hS, hc] with v hv hcv
    obtain ⟨U, u, hSh⟩ := hv
    obtain ⟨hc3, hU, hu, ht⟩ := id hSh
    obtain ⟨hm, hk⟩ := hcv
    refine ⟨U, u, hSh, ?_⟩
    rw [ht] at hm
    have := central (hx1 v) (hxy v) hc3 hU (hu u (Multiset.mem_singleton_self u)) hm
    rw [hk, ht, this]
  have hne : κ ≠ π := by
    rintro rfl
    refine no_false h1 h2 A (hloc.mono ?_)
    rintro v ⟨U, u, ⟨hc3, -, -, ht⟩, hk⟩
    have := congrArg Multiset.card ht
    rw [hk] at this
    simp [sc, hc3] at this
  have hBd : Bd A.q (A.sa π) e := by
    filter_upwards [hS] with v hv a ha
    obtain ⟨U, u, hc3, hU, hu, ht⟩ := hv
    have hx := hx1 v
    have hy0 : 0 ≤ A.q v ^ (-e) := (Real.rpow_pos_of_pos (q_pos A v) _).le
    rw [ht] at ha
    rcases Multiset.mem_add.1 ha with ha | ha
    · rcases Multiset.mem_add.1 ha with ha | ha
      · exact (norm_sc (by linarith) hU ha).le
      · rw [hu a ha]; exact hx.le
    · rw [norm_sc hy0 hU ha, hxy]
      exact (inv_lt_one_of_one_lt₀ hx).le.trans hx.le
  have hBd2 : Bd A.q (A.localParameterMultiset {π, κ}) e := by
    filter_upwards [hBd, hloc] with v hv hl a ha
    obtain ⟨U, u, ⟨-, -, hu, -⟩, hk⟩ := hl
    rw [localParameterMultiset_pair, hk] at ha
    rcases Multiset.mem_add.1 ha with ha | ha
    · exact hv a ha
    · rw [hu a ha]; exact (hx1 v).le
  have hBd1 : Bd A.q (A.localParameterMultiset {π}) e := by
    filter_upwards [hBd] with v hv a ha
    rw [localParameterMultiset_singleton] at ha
    exact hv a ha
  have hA1 := (h2 A).1 {π} e he3 hBd1
  simp only [localParameterMultiset_singleton, multisetInner_singleton_self₂] at hA1
  have hA2 := (h2 A).1 {π, κ} e he3 hBd2
  simp only [localParameterMultiset_pair, multisetInner_pair_self A hne] at hA2
  have hA3 := (h2 A).2.1
  obtain ⟨-, -, a, ha, hB⟩ := h3 A π Y e he3 hBd hY hYe
  have hD : Mean A.q (fun v => A.q v ^ (-(2 * e)) * A.J (fun v => ‖pw (A.sa π v) 2‖ ^ 2) v) 1
      ((((A.mem Y e).map a).sum : ℕ) - A.sd (A.mem Y e) / 2) := by
    have := (h1 A.P A.q A.plc _ 0 (1 + 2 * e) _ 0).2.2.2.2.1 (-(2 * e)) hB
    rwa [show 1 + 2 * e + -(2 * e) = 1 by ring] at this
  have hE := mean_small h1 A he
  have hL := mean_add₂ h1 A (mean_add₂ h1 A (mean_const_mul₂ h1 A (31 / 30) hD) (mean_const_mul₂ h1 A 31 hE)) (mean_const_mul₂ h1 A 4 hA1)
  have hR := mean_const_mul₂ h1 A (37 / 10) (mean_add₂ h1 A (mean_add₂ h1 A (mean_const_mul₂ h1 A 2 hA1) (mean_const_mul₂ h1 A 2 hA3))
    (mean_const_mul₂ h1 A (-1) hA2))
  have hle := mle h1 A hR hL (by
    filter_upwards [hloc, norms_le_uniformBound] with v hl hx
    obtain ⟨U, u, ⟨hc3, hU, hu, ht⟩, hk⟩ := hl
    by_cases hη : A.η v = -1
    · simp only [Sys.J, if_pos hη]
      have hqv := q_pos A v
      have hX : A.q v ^ (-(2 * e)) = ((A.q v ^ e) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hqv.le, two_mul, Real.rpow_add hqv, sq]
      have hu1 := hu u (Multiset.mem_singleton_self u)
      have := pt (a := pw (A.sa π v) 1) (p := pw (A.sa π v) 2) hx hu1 (p.1 U hc3 hU).1 (by rw [ht]; exact pw_one_sc_add_singleton_add_sc (hxy v) U u)
        (by rw [ht]; exact pw_two_sc_add_singleton_add_sc (hxy v) U u)
      rw [hX, powerSum_add₆, hk, powerSum_singleton, pow_one]
      linarith
    · simp [Sys.J, if_neg hη])
  have hs : ((((A.mem Y e).map a).sum : ℕ) : ℝ) ≤ A.sd (A.mem Y e) := by
    exact_mod_cast sum_le_sd A a ha _
  have hd : (A.sd (A.mem Y e) : ℝ) ≤ 3 := by
    exact_mod_cast (sd_le A _).trans hM
  simp only [Nat.cast_one, Nat.cast_ofNat] at hle
  linarith

end CyclicBaseChange.RamanujanGL6

end
end
section
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6

theorem div3 : Div3 := PointwisePositivity.div3'

theorem z4 : Z4 := by
  intro U V hc hU hV hcard h0
  obtain ⟨u, hu, I, rfl, rfl⟩ := PointwisePositivity.rep hc hU hV
  rw [PointwisePositivity.card_triplePositionMultiset] at hcard
  obtain ⟨e1, e2⟩ := PointwisePositivity.powerSum_eq_zero_of_defect_eq_zero h0
  obtain ⟨i, j, h⟩ := PointwisePositivity.z4core hu I hcard e1 e2
  have m : ∀ k, u k ∈ PointwisePositivity.TripleMultiset u := by
    intro k; fin_cases k <;> simp [PointwisePositivity.TripleMultiset]
  exact ⟨u i, m i, u j, m j, h⟩

theorem p4 (h : Z4) : P4 := by
  have _ := h
  exact PointwisePositivity.p4'

theorem p5 (h : Z4) : P5 := by
  have _ := h
  exact PointwisePositivity.p5'

theorem p7 : P7 := by
  refine ⟨fun U hc hU => ?_, PointwisePositivity.p7c⟩
  obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.mp hc
  have ha : ‖a‖ = 1 := hU a (by simp)
  have hb : ‖b‖ = 1 := hU b (by simp)
  have hcn : ‖c‖ = 1 := hU c (by simp)
  simp only [PointwisePositivity.pw3, pow_one]
  exact ⟨PointwisePositivity.p7a ha hb hcn, PointwisePositivity.p7b ha hb hcn⟩

end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open DirichletSeriesPositivity (logEulerSeriesTerm logEulerSeriesTermComplex)
open scoped Classical
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace EulerLogMeans

theorem hasSum_log1 {w : ℂ} (h : ‖w‖ < 1) :
    HasSum (fun m : ℕ => w ^ (m + 1) / ((m : ℂ) + 1)) (-Complex.log (1 - w)) := by
  have := (hasSum_nat_add_iff' (f := fun n : ℕ => w ^ n / (n : ℂ)) 1).2 (Complex.hasSum_taylorSeries_neg_log h)
  simpa using this

theorem eul_log (t : Multiset ℂ) (x : ℂ) (h : ∀ a ∈ t, ‖a * x‖ < 1) :
    ∃ ρ : ℂ, HasSum (fun m : ℕ => pw t (m + 1) * x ^ (m + 1) / ((m : ℂ) + 1)) ρ ∧
      (eul t x)⁻¹ = Complex.exp ρ := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨0, by simpa [pw] using hasSum_zero, by simp [eul]⟩
  | cons a t ih =>
    obtain ⟨ρ, h1, h2⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have ha := h a (Multiset.mem_cons_self a t)
    have n0 : 1 - a * x ≠ 0 := fun c => by
      have : a * x = 1 := by linear_combination -c
      rw [this] at ha
      simp at ha
    refine ⟨ρ + -Complex.log (1 - a * x), ?_, ?_⟩
    · convert h1.add (hasSum_log1 ha) using 2 with m
      simp only [pw, Multiset.map_cons, Multiset.sum_cons, mul_pow]
      ring
    · rw [Complex.exp_add, ← h2, Complex.exp_neg, Complex.exp_log n0]
      simp only [eul, Multiset.map_cons, Multiset.prod_cons, mul_inv]
      ring

theorem norm_powerSum_le_card_mul_pow₂ (t : Multiset ℂ) {R : ℝ} (hR : 0 ≤ R) (h : ∀ a ∈ t, ‖a‖ ≤ R) (j : ℕ) :
    ‖pw t j‖ ≤ t.card * R ^ j := by
  induction t using Multiset.induction_on with
  | empty => simp [pw]
  | cons a t ih =>
    have i := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have ha : ‖a ^ j‖ ≤ R ^ j := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h a (Multiset.mem_cons_self a t)) j
    have e : pw (a ::ₘ t) j = a ^ j + pw t j := by simp [pw]
    rw [e, Multiset.card_cons]
    push_cast
    calc _ ≤ ‖a ^ j‖ + ‖pw t j‖ := norm_add_le _ _
      _ ≤ _ := by linarith

variable {P : Type} {q : P → ℝ}

theorem term_eq (q : ℝ) (m : ℕ) (z : ℂ) : (q : ℂ) ^ (-(((m : ℂ) + 1) * z)) = ((q : ℂ) ^ (-z)) ^ (m + 1) := by
  have : -(((m : ℂ) + 1) * z) = ((m + 1 : ℕ) : ℂ) * (-z) := by push_cast; ring
  rw [this, Complex.cpow_nat_mul]

theorem exp_of_local (q : P → ℝ) (c : P → ℕ → ℝ) (E : P → ℂ) (hq : ∀ v, 1 ≤ q v) (hc : ∀ v j, 0 ≤ c v j) (x₁ : ℝ)
    (hs : Summable (logEulerSeriesTerm q c x₁)) (z : ℂ) (hz : x₁ ≤ z.re)
    (loc : ∀ v, ∃ ρ : ℂ, HasSum (fun m : ℕ => (c v (m + 1) : ℂ) * ((q v : ℂ) ^ (-z)) ^ (m + 1) / ((m : ℂ) + 1)) ρ ∧ E v = Complex.exp ρ) :
    HasProd E (Complex.exp (∑' x, logEulerSeriesTermComplex q c z x)) := by
  have S : Summable (logEulerSeriesTermComplex q c z) := by
    refine Summable.of_norm ((DirichletSeriesPositivity.ser_mono hq hc hz hs).congr fun x => ?_)
    have q0 : 0 < q x.1 := by linarith [hq x.1]
    have e : ‖((x.2 : ℂ) + 1)‖ = (x.2 : ℝ) + 1 := by
      rw [show ((x.2 : ℂ) + 1) = (((x.2 : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [logEulerSeriesTermComplex, logEulerSeriesTerm, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.norm_real, Real.norm_of_nonneg (hc _ _), e]
    congr 3
    simp
  choose ρ h1 h2 using loc
  have e : ∀ v, HasSum (fun m : ℕ => logEulerSeriesTermComplex q c z (v, m)) (ρ v) := fun v => by
    convert h1 v using 2 with m
    simp only [logEulerSeriesTermComplex]
    rw [term_eq]
  have H := S.hasSum.prod_fiberwise e
  have := (Complex.continuous_exp.tendsto _).comp H
  rw [funext h2]
  refine this.congr fun F => ?_
  simp only [Function.comp, Complex.exp_sum]

theorem ser_le {α : P → ℕ → ℝ} {N : ℝ} {θ d s : ℝ} (hq : ∀ v, 1 ≤ q v) (α0 : ∀ v j, 0 ≤ α v j)
    (N0 : 0 ≤ N) (hα : ∀ v j, 0 < j → α v j ≤ N * (q v ^ θ) ^ j) (hs : θ + d ≤ s) (v : P) (k : ℕ) :
    logEulerSeriesTerm q α s (v, k) ≤ N * (q v ^ (-d)) ^ (k + 1) := by
  have q0 : 0 < q v := by linarith [hq v]
  have e1 : q v ^ (-(((k : ℝ) + 1) * s)) = (q v ^ (-s)) ^ (k + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le]
    congr 1
    push_cast
    ring
  have p : 0 < q v ^ (-s) := Real.rpow_pos_of_pos q0 _
  have e2 : q v ^ θ * q v ^ (-s) ≤ q v ^ (-d) := by
    rw [← Real.rpow_add q0]
    exact Real.rpow_le_rpow_of_exponent_le (hq v) (by linarith)
  have k1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h0 : 0 ≤ α v (k + 1) * (q v ^ (-s)) ^ (k + 1) := mul_nonneg (α0 _ _) (by positivity)
  simp only [logEulerSeriesTerm]
  rw [e1]
  calc _ ≤ α v (k + 1) * (q v ^ (-s)) ^ (k + 1) := div_le_self h0 k1
    _ ≤ N * (q v ^ θ) ^ (k + 1) * (q v ^ (-s)) ^ (k + 1) :=
      mul_le_mul_of_nonneg_right (hα v _ (Nat.succ_pos k)) (by positivity)
    _ = N * (q v ^ θ * q v ^ (-s)) ^ (k + 1) := by rw [mul_pow]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ?_ p.le) e2 _) N0
      exact (Real.rpow_pos_of_pos q0 _).le

theorem ser_nonneg {α : P → ℕ → ℝ} {s : ℝ} (hq : ∀ v, 1 ≤ q v) (α0 : ∀ v j, 0 ≤ α v j) (x : P × ℕ) :
    0 ≤ logEulerSeriesTerm q α s x := by
  have : 0 < q x.1 := by linarith [hq x.1]
  simp only [logEulerSeriesTerm]
  have := Real.rpow_pos_of_pos this (-(((x.2 : ℝ) + 1) * s))
  have := α0 x.1 (x.2 + 1)
  positivity

theorem u_le {d : ℝ} (hq : ∀ v, 2 ≤ q v) (d0 : 0 < d) (v : P) : q v ^ (-d) ≤ 2 ^ (-d) :=
  Real.rpow_le_rpow_of_nonpos (by norm_num) (hq v) (by linarith)

theorem rho {d : ℝ} (d0 : 0 < d) : Summable fun k : ℕ => ((2 : ℝ) ^ (-d)) ^ k :=
  summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))

theorem ser_far {α : P → ℕ → ℝ} {N : ℝ} {θ s : ℝ} (q2 : ∀ v, 2 ≤ q v)
    (hsum : ∀ s : ℝ, 1 < s → Summable fun v => q v ^ (-s)) (α0 : ∀ v j, 0 ≤ α v j)
    (N0 : 0 ≤ N) (hα : ∀ v j, 0 < j → α v j ≤ N * (q v ^ θ) ^ j) (hs : θ + 2 ≤ s) :
    Summable (logEulerSeriesTerm q α s) := by
  have q1 : ∀ v, 1 ≤ q v := fun v => by linarith [q2 v]
  have G : Summable fun x : P × ℕ => (N * q x.1 ^ (-(2 : ℝ))) * ((2 : ℝ) ^ (-(2 : ℝ))) ^ x.2 :=
    Summable.mul_of_nonneg ((hsum 2 one_lt_two).mul_left N) (rho two_pos)
      (fun v => mul_nonneg N0 (Real.rpow_pos_of_pos (by linarith [q2 v]) _).le) (fun k => by positivity)
  refine G.of_nonneg_of_le (ser_nonneg q1 α0) fun x => ?_
  refine (ser_le q1 α0 N0 hα hs x.1 x.2).trans ?_
  have p := Real.rpow_pos_of_pos (show 0 < q x.1 by linarith [q2 x.1]) (-(2 : ℝ))
  rw [pow_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le (u_le q2 two_pos _) _) (by positivity)

end EulerLogMeans
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open DirichletSeriesPositivity (logEulerSeriesTerm logEulerSeriesTermComplex)
open scoped Classical
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace EulerLogMeans
variable {P : Type} {q : P → ℝ}

theorem ser_cast (q1 : ∀ v, 1 ≤ q v) (α : P → ℕ → ℝ) (s : ℝ) (x : P × ℕ) :
    logEulerSeriesTermComplex q α (s : ℂ) x = (logEulerSeriesTerm q α s x : ℂ) := by
  have q0 : 0 ≤ q x.1 := by linarith [q1 x.1]
  simp [logEulerSeriesTermComplex, logEulerSeriesTerm, Complex.ofReal_cpow q0]

theorem ident {α : P → ℕ → ℝ} {f : ℂ → ℂ} {s₀ x₁ : ℝ} (q1 : ∀ v, 1 ≤ q v) (α0 : ∀ v j, 0 ≤ α v j)
    (S : ∀ s : ℝ, s₀ < s → Summable (logEulerSeriesTerm q α s)) (df : DifferentiableOn ℂ f {s | s₀ < s.re})
    (id : ∀ z : ℂ, x₁ < z.re → Complex.exp (∑' x, logEulerSeriesTermComplex q α z x) = f z) (s : ℝ) (hs : s₀ < s) :
    Complex.exp (∑' x, logEulerSeriesTermComplex q α s x) = f s := by
  set σ := (s₀ + s) / 2 with hσ
  have σ0 : s₀ < σ := by rw [hσ]; linarith
  have σ1 : σ < s := by rw [hσ]; linarith
  have h := S σ σ0
  rw [DirichletSeriesPositivity.ser_eq q1] at h
  have U : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have D : DifferentiableOn ℂ f {s | σ < s.re} := df.mono fun w hw => by
    have : σ < w.re := hw
    show s₀ < w.re
    linarith
  have DG : DifferentiableOn ℂ (fun s => Complex.exp (∑' x, logEulerSeriesTermComplex q α s x)) {s | σ < s.re} := by
    simp only [DirichletSeriesPositivity.logEulerSeriesTermComplex_eq q1]
    refine ((DirichletSeriesPositivity.diffOn_tsum (DirichletSeriesPositivity.logEulerCoefficient_nonneg α0) (DirichletSeriesPositivity.logEulerExponent_nonneg q1) h).comp (f := fun s => -s) (by fun_prop)
      fun w hw => ?_).cexp
    have : σ < w.re := hw
    show (-w).re < -σ
    rw [Complex.neg_re]; linarith
  have E := (DG.analyticOnNhd U).eqOn_of_preconnected_of_eventuallyEq (D.analyticOnNhd U)
    (convex_halfSpace_re_gt σ).isPreconnected (z₀ := ((max σ x₁ + 1 : ℝ) : ℂ))
    (by show σ < _; rw [Complex.ofReal_re]; linarith [le_max_left σ x₁]) (by
      have V : IsOpen {s : ℂ | x₁ < s.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [V.mem_nhds (x := ((max σ x₁ + 1 : ℝ) : ℂ))
        (by show x₁ < _; rw [Complex.ofReal_re]; linarith [le_max_right σ x₁])] with w hw using id w hw)
  exact E (show (s : ℂ) ∈ {s : ℂ | σ < s.re} by simpa using σ1)

theorem coeff_le_card_mul_pow {t : P → Multiset ℂ} {α : P → ℕ → ℝ} {N : ℕ} {θ : ℝ} (q1 : ∀ v, 1 ≤ q v)
    (α0 : ∀ v j, 0 ≤ α v j) (hpw : ∀ v j, 0 < j → pw (t v) j = α v j) (hN : ∀ v, (t v).card ≤ N)
    (hb : ∀ v, ∀ x ∈ t v, ‖x‖ ≤ q v ^ θ) (v : P) (j : ℕ) (hj : 0 < j) :
    α v j ≤ (N : ℝ) * (q v ^ θ) ^ j := by
  have p : 0 ≤ q v ^ θ := (Real.rpow_pos_of_pos (by linarith [q1 v]) _).le
  have e : α v j = ‖pw (t v) j‖ := by
    rw [hpw v j hj, Complex.norm_real, Real.norm_of_nonneg (α0 v j)]
  rw [e]
  refine (norm_powerSum_le_card_mul_pow₂ (t v) p (hb v) j).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN v) (pow_nonneg p _)

theorem core (q2 : ∀ v, 2 ≤ q v) (hsum : ∀ s : ℝ, 1 < s → Summable fun v => q v ^ (-s))
    {t : P → Multiset ℂ} {α : P → ℕ → ℝ} {N : ℕ} {θ s₀ : ℝ} {m : ℕ} {f : ℂ → ℂ} {cf : ℂ}
    (α0 : ∀ v j, 0 ≤ α v j) (hpw : ∀ v j, 0 < j → pw (t v) j = α v j) (hN : ∀ v, (t v).card ≤ N)
    (hb : ∀ v, ∀ x ∈ t v, ‖x‖ ≤ q v ^ θ)
    (hL : ∃ x₀ : ℝ, ∀ z : ℂ, x₀ < z.re → HasProd (fun v => (eul (t v) ((q v : ℂ) ^ (-z)))⁻¹) (f z))
    (df : DifferentiableOn ℂ f {s | s₀ < s.re}) (c0 : cf ≠ 0)
    (lim : Tendsto (fun s : ℝ => ((s - s₀ : ℝ) : ℂ) ^ m * f s) (𝓝[>] s₀) (𝓝 cf)) :
    (∀ s : ℝ, s₀ < s → Summable (logEulerSeriesTerm q α s)) ∧
    Tendsto (fun s : ℝ => ∑' x, logEulerSeriesTerm q α s x - m * Real.log (s - s₀)⁻¹) (𝓝[>] s₀) (𝓝 (Real.log ‖cf‖)) := by
  obtain ⟨x₀, hP⟩ := hL
  have q1 : ∀ v, 1 ≤ q v := fun v => by linarith [q2 v]
  have q0 : ∀ v, 0 < q v := fun v => by linarith [q2 v]
  have hαb := coeff_le_card_mul_pow q1 α0 hpw hN hb
  set x₁ := max (max x₀ s₀) (θ + 2) with hx
  have l1 : x₀ ≤ x₁ := (le_max_left _ _).trans (le_max_left _ _)
  have l2 : θ + 2 ≤ x₁ := le_max_right _ _
  have S1 : Summable (logEulerSeriesTerm q α x₁) := ser_far q2 hsum α0 (Nat.cast_nonneg N) hαb l2
  have id : ∀ z : ℂ, x₁ < z.re → Complex.exp (∑' x, logEulerSeriesTermComplex q α z x) = f z := fun z hz => by
    refine HasProd.unique (exp_of_local q α (fun v => (eul (t v) ((q v : ℂ) ^ (-z)))⁻¹) q1 α0 x₁ S1 z hz.le
      fun v => ?_) (hP z (by linarith))
    obtain ⟨ρ, a, b⟩ := eul_log (t v) ((q v : ℂ) ^ (-z)) (fun y hy => by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (q0 v), Complex.neg_re]
      have p := Real.rpow_pos_of_pos (q0 v) (-z.re)
      calc _ ≤ q v ^ θ * q v ^ (-z.re) := mul_le_mul_of_nonneg_right (hb v y hy) p.le
        _ = q v ^ (θ + -z.re) := (Real.rpow_add (q0 v) _ _).symm
        _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith [q2 v]) (by linarith))
    refine ⟨ρ, ?_, b⟩
    convert a using 2 with k
    rw [hpw v (k + 1) (Nat.succ_pos k)]
  have S : ∀ s : ℝ, s₀ < s → Summable (logEulerSeriesTerm q α s) := DirichletSeriesPositivity.landauExp P q α f s₀ x₁ q1 α0 S1 df id
  refine ⟨S, ?_⟩
  have L1 := lim.norm.log (norm_ne_zero_iff.2 c0)
  refine L1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s₀ < s := hs
  have e := ident q1 α0 S df id s hs'
  have w : ∑' x, logEulerSeriesTermComplex q α s x = ((∑' x, logEulerSeriesTerm q α s x : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr (ser_cast q1 α s)
  have fn : ‖f s‖ = Real.exp (∑' x, logEulerSeriesTerm q α s x) := by
    rw [← e, w, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have d0 : 0 < s - s₀ := sub_pos.2 hs'
  rw [norm_mul, norm_pow, fn, Complex.norm_real, Real.norm_of_nonneg d0.le,
    Real.log_mul (pow_ne_zero _ d0.ne') (Real.exp_pos _).ne', Real.log_pow, Real.log_exp, Real.log_inv]
  ring

theorem slice {γ : P → ℕ → ℝ} {s : ℝ} (q1 : ∀ v, 1 ≤ q v) (γ0 : ∀ v j, 0 ≤ γ v j)
    (S : Summable (logEulerSeriesTerm q γ s)) (k : ℕ) :
    (Summable fun v => γ v (k + 1) * q v ^ (-(((k + 1 : ℕ) : ℝ) * s))) ∧
    ∑' v, γ v (k + 1) * q v ^ (-(((k + 1 : ℕ) : ℝ) * s)) ≤ ((k + 1 : ℕ) : ℝ) * ∑' x, logEulerSeriesTerm q γ s x := by
  have hi : Function.Injective fun v : P => (v, k) := fun a b h => (Prod.mk.inj h).1
  have J0 : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have e : ∀ v, γ v (k + 1) * q v ^ (-(((k + 1 : ℕ) : ℝ) * s)) = ((k + 1 : ℕ) : ℝ) * (logEulerSeriesTerm q γ s ∘ fun v => (v, k)) v := fun v => by
    simp only [Function.comp, logEulerSeriesTerm]
    push_cast at J0 ⊢
    field_simp
  have S' := S.comp_injective hi
  refine ⟨(S'.mul_left _).congr fun v => (e v).symm, ?_⟩
  rw [tsum_congr e, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj S (ser_nonneg q1 γ0) hi) (Nat.cast_nonneg _)

def tG (q : P → ℝ) (N d : ℝ) (x : P × ℕ) : ℝ :=
  (N * q x.1 ^ (-(3 * d))) * (((2 : ℝ) ^ (-d)) ^ x.2 / ((2 : ℝ) ^ (-d)) ^ 2)
def tE (q : P → ℝ) (γ : P → ℕ → ℝ) (s : ℝ) (x : P × ℕ) : ℝ := if x.2 = 0 then 0 else logEulerSeriesTerm q γ s x
def tD (q : P → ℝ) (γ : P → ℕ → ℝ) (s : ℝ) (x : P × ℕ) : ℝ := if x.2 = 0 then logEulerSeriesTerm q γ s x else 0

theorem tG_nonneg_of_two_le {N d : ℝ} (q2 : ∀ v, 2 ≤ q v) (N0 : 0 ≤ N) (x : P × ℕ) : 0 ≤ tG q N d x :=
  mul_nonneg (mul_nonneg N0 (Real.rpow_pos_of_pos (by linarith [q2 x.1]) _).le) (by positivity)

theorem summable_tG {N d : ℝ} (q2 : ∀ v, 2 ≤ q v) (hsum : ∀ s : ℝ, 1 < s → Summable fun v => q v ^ (-s))
    (N0 : 0 ≤ N) (d3 : 1 / 3 < d) : Summable (tG q N d) := by
  have h1 : Summable fun v => N * q v ^ (-(3 * d)) := (hsum (3 * d) (by linarith)).mul_left N
  have h2 : Summable fun k : ℕ => ((2 : ℝ) ^ (-d)) ^ k / ((2 : ℝ) ^ (-d)) ^ 2 :=
    (rho (by linarith)).div_const _
  have h3 := Summable.mul_of_nonneg h1 h2
    (fun v => mul_nonneg N0 (Real.rpow_pos_of_pos (by linarith [q2 v]) _).le) (fun k => by positivity)
  exact h3.congr fun x => by simp only [tG]

theorem tE_nonneg_of_one_le {γ : P → ℕ → ℝ} {s : ℝ} (q1 : ∀ v, 1 ≤ q v) (γ0 : ∀ v j, 0 ≤ γ v j) (x : P × ℕ) :
    0 ≤ tE q γ s x := by
  simp only [tE]; split_ifs
  · exact le_rfl
  · exact ser_nonneg q1 γ0 x

theorem tE_le_tG {γ : P → ℕ → ℝ} {N d θ s : ℝ} (q2 : ∀ v, 2 ≤ q v) (N0 : 0 ≤ N) (d0 : 0 < d)
    (γ0 : ∀ v j, 0 ≤ γ v j) (hγ : ∀ v j, 0 < j → γ v j ≤ N * (q v ^ θ) ^ j) (h2 : ∀ v, γ v 2 = 0)
    (hs : θ + d ≤ s) (x : P × ℕ) : tE q γ s x ≤ tG q N d x := by
  have q1 : ∀ v, 1 ≤ q v := fun v => by linarith [q2 v]
  obtain ⟨v, k⟩ := x
  rcases k with _ | _ | i
  · simpa [tE] using tG_nonneg_of_two_le q2 N0 (v, 0)
  · have : logEulerSeriesTerm q γ s (v, 1) = 0 := by
      have : γ v (1 + 1) = 0 := h2 v
      simp [logEulerSeriesTerm, this]
    simpa [tE, this] using tG_nonneg_of_two_le q2 N0 (v, 1)
  · have q0 : 0 < q v := by linarith [q2 v]
    have h := ser_le q1 γ0 N0 hγ hs v (i + 1 + 1)
    have p := Real.rpow_pos_of_pos q0 (-d)
    have ρ0 : (0 : ℝ) < 2 ^ (-d) := by positivity
    have e3 : q v ^ (-(3 * d)) = (q v ^ (-d)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le]
      congr 1
      push_cast
      ring
    have e4 : ((2 : ℝ) ^ (-d)) ^ (i + 1 + 1) / ((2 : ℝ) ^ (-d)) ^ 2 = ((2 : ℝ) ^ (-d)) ^ i := by
      rw [show i + 1 + 1 = i + 2 from rfl, pow_add]; field_simp
    have e5 : (q v ^ (-d)) ^ (i + 1 + 1 + 1) = (q v ^ (-d)) ^ 3 * (q v ^ (-d)) ^ i := by ring
    have e6 : tE q γ s (v, i + 1 + 1) = logEulerSeriesTerm q γ s (v, i + 1 + 1) := by simp [tE]
    rw [e6]
    refine h.trans ?_
    simp only [tG, e3, e4]
    rw [e5, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ p.le (u_le q2 d0 v) _) (by positivity)) N0

theorem tsum_eq_tsum_tD {γ : P → ℕ → ℝ} {s : ℝ} : ∑' v, γ v 1 * q v ^ (-s) = ∑' x, tD q γ s x := by
  have hi : Function.Injective fun v : P => (v, 0) := fun a b h => (Prod.mk.inj h).1
  rw [← hi.tsum_eq (f := tD q γ s)]
  · refine tsum_congr fun v => ?_
    simp [tD, logEulerSeriesTerm]
  · rintro ⟨v, k⟩ h
    have : k = 0 := by
      by_contra c
      exact h (by simp [tD, c])
    subst this
    exact ⟨v, rfl⟩

theorem tail (q2 : ∀ v, 2 ≤ q v) (hsum : ∀ s : ℝ, 1 < s → Summable fun v => q v ^ (-s))
    {N d : ℝ} (N0 : 0 ≤ N) (d3 : 1 / 3 < d) : ∃ M : ℝ, ∀ (γ : P → ℕ → ℝ) (θ s : ℝ), (∀ v j, 0 ≤ γ v j) →
      (∀ v j, 0 < j → γ v j ≤ N * (q v ^ θ) ^ j) → (∀ v, γ v 2 = 0) → θ + d ≤ s → Summable (logEulerSeriesTerm q γ s) →
      ∑' x, logEulerSeriesTerm q γ s x - M ≤ ∑' v, γ v 1 * q v ^ (-s) := by
  have q1 : ∀ v, 1 ≤ q v := fun v => by linarith [q2 v]
  have sG := summable_tG q2 hsum N0 d3
  refine ⟨∑' x, tG q N d x, fun γ θ s γ0 hγ h2 hs S => ?_⟩
  have EG := tE_le_tG q2 N0 (by linarith : 0 < d) γ0 hγ h2 hs
  have sE : Summable (tE q γ s) := sG.of_nonneg_of_le (tE_nonneg_of_one_le q1 γ0) EG
  have eDE : ∀ x, logEulerSeriesTerm q γ s x = tD q γ s x + tE q γ s x := fun x => by
    simp only [tD, tE]; split_ifs <;> simp
  have sD : Summable (tD q γ s) := (S.sub sE).congr fun x => by rw [eDE x]; ring
  rw [tsum_eq_tsum_tD, tsum_congr eDE, sD.tsum_add sE]
  have := sE.tsum_le_tsum EG sG
  linarith

end EulerLogMeans
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open DirichletSeriesPositivity (logEulerSeriesTerm logEulerSeriesTermComplex)
open scoped Classical
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace EulerLogMeans
variable {P : Type} {q : P → ℝ}

def cut (S : Finset P) (x : P → ℕ → ℝ) (v : {v // v ∉ S}) (j : ℕ) : ℝ := if 0 < j then x v.1 j else 0

theorem cut_pos (S : Finset P) (x : P → ℕ → ℝ) (v : {v // v ∉ S}) {j : ℕ} (hj : 0 < j) :
    cut S x v j = x v.1 j := by simp [cut, hj]
theorem cut_succ (S : Finset P) (x : P → ℕ → ℝ) (v : {v // v ∉ S}) (k : ℕ) :
    cut S x v (k + 1) = x v.1 (k + 1) := cut_pos S x v (Nat.succ_pos k)
theorem cut_one (S : Finset P) (x : P → ℕ → ℝ) (v : {v // v ∉ S}) : cut S x v 1 = x v.1 1 :=
  cut_pos S x v one_pos

theorem fin_bd (S : Finset P) (g : P → ℝ → ℝ) (hg : ∀ v, Continuous (g v)) (s₀ : ℝ) :
    ∃ K, ∀ᶠ s in 𝓝[>] s₀, |∑ v ∈ S, g v s| ≤ K := by
  have C : Continuous fun s => |∑ v ∈ S, g v s| := (continuous_finsetSum _ fun v _ => hg v).abs
  refine ⟨|∑ v ∈ S, g v s₀| + 1, ?_⟩
  have := (C.tendsto s₀).mono_left (nhdsWithin_le_nhds (s := Set.Ioi s₀))
  exact (this.eventually_lt_const (lt_add_one _)).mono fun s h => le_of_lt h

theorem split_sum {g : P → ℝ} (S : Finset P) (h : Summable fun v : {v // v ∉ S} => g v) :
    Summable g ∧ ∑' v, g v = ∑ v ∈ S, g v + ∑' v : {v // v ∉ S}, g v :=
  ⟨(Finset.summable_compl_iff S).1 h, (Summable.sum_add_tsum_subtype_compl ((Finset.summable_compl_iff S).1 h) S).symm⟩

theorem finish {c : P → ℕ → ℝ} {S : Finset P} {s₀ μ κ : ℝ} (hP : PlaceNormCondition q)
    (γ0 : ∀ v j, 0 ≤ cut S c v j)
    (Sγ : ∀ s : ℝ, s₀ < s → Summable (logEulerSeriesTerm (fun v : {v // v ∉ S} => q v.1) (cut S c) s))
    (Tγ : Tendsto (fun s : ℝ => ∑' x, logEulerSeriesTerm (fun v : {v // v ∉ S} => q v.1) (cut S c) s x - μ * Real.log (s - s₀)⁻¹)
      (𝓝[>] s₀) (𝓝 κ)) (j : ℕ) (hj : 0 < j) :
    (∀ s : ℝ, s₀ < s → Summable fun v => c v j * q v ^ (-(j * s))) ∧ ∀ ε > (0 : ℝ), ∀ᶠ s : ℝ in 𝓝[>] s₀,
      ∑' v, c v j * q v ^ (-(j * s)) ≤ j * (μ + ε) * Real.log (s - s₀)⁻¹ := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have q1' : ∀ v : {v // v ∉ S}, 1 ≤ q v.1 := fun v => q1 hP v.1
  have sl := fun (s : ℝ) (hs : s₀ < s) => slice (q := fun v : {v // v ∉ S} => q v.1) q1' γ0 (Sγ s hs) k
  simp only [cut_succ] at sl
  have J : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have sp := fun (s : ℝ) (hs : s₀ < s) => split_sum (g := fun v => c v (k + 1) * q v ^ (-(((k + 1 : ℕ) : ℝ) * s))) S (sl s hs).1
  refine ⟨fun s hs => (sp s hs).1, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := fin_bd S (fun v s => c v (k + 1) * q v ^ (-(((k + 1 : ℕ) : ℝ) * s)))
    (fun v => continuous_const.mul (Continuous.rpow continuous_const (by fun_prop)
      fun _ => Or.inl (q0 hP v).ne')) s₀
  have e1 := Tγ.eventually_le_const (lt_add_one κ)
  have e2 := (L_top s₀).eventually_ge_atTop ((K + ((k + 1 : ℕ) : ℝ) * (κ + 1)) / (((k + 1 : ℕ) : ℝ) * ε))
  filter_upwards [hK, e1, e2, self_mem_nhdsWithin] with s a1 a2 a3 hs
  have hs' : s₀ < s := hs
  rw [(sp s hs').2]
  have a4 := (sl s hs').2
  rw [div_le_iff₀ (by positivity)] at a3
  have a5 := mul_le_mul_of_nonneg_left a2 J.le
  have a6 : ∑ v ∈ S, c v (k + 1) * q v ^ (-(((k + 1 : ℕ) : ℝ) * s)) ≤ K := (abs_le.1 a1).2
  linarith

theorem slice1 {γ : P → ℕ → ℝ} {s : ℝ} (q1 : ∀ v, 1 ≤ q v) (γ0 : ∀ v j, 0 ≤ γ v j)
    (S : Summable (logEulerSeriesTerm q γ s)) : (Summable fun v => γ v 1 * q v ^ (-s)) ∧
    ∑' v, γ v 1 * q v ^ (-s) ≤ ∑' x, logEulerSeriesTerm q γ s x := by
  simpa using slice q1 γ0 S 0

theorem finish2 {c : P → ℕ → ℝ} {S : Finset P} {s₀ μ κ θ N : ℝ} (hP : PlaceNormCondition q)
    (γ0 : ∀ v j, 0 ≤ cut S c v j)
    (Sγ : ∀ s : ℝ, s₀ < s → Summable (logEulerSeriesTerm (fun v : {v // v ∉ S} => q v.1) (cut S c) s))
    (Tγ : Tendsto (fun s : ℝ => ∑' x, logEulerSeriesTerm (fun v : {v // v ∉ S} => q v.1) (cut S c) s x - μ * Real.log (s - s₀)⁻¹)
      (𝓝[>] s₀) (𝓝 κ)) (N0 : 0 ≤ N) (hb : ∀ (v : {v // v ∉ S}) j, 0 < j → cut S c v j ≤ N * (q v.1 ^ θ) ^ j)
    (h2 : ∀ v, cut S c v 2 = 0) (hd : θ - s₀ < -1 / 3) : Mean q (fun v => c v 1) s₀ μ := by
  have q1' : ∀ v : {v // v ∉ S}, 1 ≤ q v.1 := fun v => q1 hP v.1
  have sl := fun (s : ℝ) (hs : s₀ < s) => slice1 (q := fun v : {v // v ∉ S} => q v.1) q1' γ0 (Sγ s hs)
  simp only [cut_one] at sl
  have sp := fun (s : ℝ) (hs : s₀ < s) => split_sum (g := fun v => c v 1 * q v ^ (-s)) S (sl s hs).1
  obtain ⟨M, hM⟩ := tail (q := fun v : {v // v ∉ S} => q v.1) (fun v => hP.1 v.1)
    (fun s hs => (Finset.summable_compl_iff (f := fun v => q v ^ (-s)) S).2 (hP.2 s hs)) N0 (d := s₀ - θ) (by linarith)
  refine ⟨fun s hs => (sp s hs).1, ?_⟩
  obtain ⟨K, hK⟩ := fin_bd S (fun v s => c v 1 * q v ^ (-s))
    (fun v => continuous_const.mul (Continuous.rpow continuous_const (by fun_prop)
      fun _ => Or.inl (q0 hP v).ne')) s₀
  have e1 := Tγ.eventually_le_const (lt_add_one κ)
  have e2 := Tγ.eventually_const_le (sub_one_lt κ)
  have hg : ∀ᶠ s in 𝓝[>] s₀, |∑' v, c v 1 * q v ^ (-s) - μ * Real.log (s - s₀)⁻¹| ≤ K + |κ| + 1 + |M| := by
    filter_upwards [hK, e1, e2, self_mem_nhdsWithin] with s a1 a2 a3 hs
    have hs' : s₀ < s := hs
    have u := hM (cut S c) θ s γ0 hb h2 (by linarith) (Sγ s hs')
    simp only [cut_one] at u
    have w := (sl s hs').2
    rw [(sp s hs').2]
    have b1 : -K ≤ ∑ v ∈ S, c v 1 * q v ^ (-s) ∧ ∑ v ∈ S, c v 1 * q v ^ (-s) ≤ K := abs_le.1 a1
    have b2 := le_abs_self κ
    have b3 := neg_abs_le κ
    have b4 := le_abs_self M
    have b5 := neg_abs_le M
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [b1.1, b1.2]
  have T := (bd_div hg).add_const μ
  rw [zero_add] at T
  refine T.congr' ?_
  filter_upwards [(L_top s₀).eventually_gt_atTop 0] with s hl
  rw [sub_div, mul_div_assoc, div_self hl.ne', mul_one, sub_add_cancel]

theorem jm : LandauLemmaDifference := by
  intro P q T T' a b c s₀ r θ m m' N hP r0 H O1 O2
  obtain ⟨S, hS, ⟨f, cf, L1, d1, c1, l1⟩, ⟨f', cf', L2, d2, c2, l2⟩⟩ :=
    ((eventually_ge_atTop (eventually_cofinite.1 H).toFinset).and (O1.and O2)).exists
  have good : ∀ v : {v // v ∉ S}, (T v.1).card ≤ N ∧ (T' v.1).card ≤ N ∧ (∀ α ∈ T v.1 + T' v.1, ‖α‖ ≤ q v.1 ^ θ) ∧
      ∀ j, 0 < j → pw (T v.1) j = a v.1 j ∧ pw (T' v.1) j = b v.1 j ∧ 0 ≤ b v.1 j ∧ 0 ≤ c v.1 j ∧
        a v.1 j = r * b v.1 j + c v.1 j ∧ (Even j → c v.1 j = 0) := fun v => by
    by_contra h
    exact v.2 (hS ((Set.Finite.mem_toFinset _).2 h))
  have q2' : ∀ v : {v // v ∉ S}, 2 ≤ q v.1 := fun v => hP.1 v.1
  have q1' : ∀ v : {v // v ∉ S}, 1 ≤ q v.1 := fun v => q1 hP v.1
  have hs' : ∀ s : ℝ, 1 < s → Summable fun v : {v // v ∉ S} => q v.1 ^ (-s) :=
    fun s hs => (Finset.summable_compl_iff (f := fun v => q v ^ (-s)) S).2 (hP.2 s hs)
  have nn : ∀ (x : P → ℕ → ℝ), (∀ (v : {v // v ∉ S}) j, 0 < j → 0 ≤ x v.1 j) → ∀ v j, 0 ≤ cut S x v j := fun x h v j => by
    simp only [cut]
    split_ifs with hj
    · exact h v j hj
    · exact le_rfl
  have b0 := nn b fun v j hj => ((good v).2.2.2 j hj).2.2.1
  have c0 := nn c fun v j hj => ((good v).2.2.2 j hj).2.2.2.1
  have a0 := nn a fun v j hj => by
    obtain ⟨-, -, h1, h2, h3, -⟩ := (good v).2.2.2 j hj
    rw [h3]
    have := mul_nonneg r0 h1
    linarith
  have pa : ∀ (v : {v // v ∉ S}) j, 0 < j → pw (T v.1) j = (cut S a v j : ℂ) := fun v j hj => by
    rw [cut_pos S a v hj]; exact ((good v).2.2.2 j hj).1
  have pb : ∀ (v : {v // v ∉ S}) j, 0 < j → pw (T' v.1) j = (cut S b v j : ℂ) := fun v j hj => by
    rw [cut_pos S b v hj]; exact ((good v).2.2.2 j hj).2.1
  have ha : ∀ (v : {v // v ∉ S}), ∀ x ∈ T v.1, ‖x‖ ≤ q v.1 ^ θ :=
    fun v x hx => (good v).2.2.1 x (Multiset.mem_add.2 (Or.inl hx))
  have hb : ∀ (v : {v // v ∉ S}), ∀ x ∈ T' v.1, ‖x‖ ≤ q v.1 ^ θ :=
    fun v x hx => (good v).2.2.1 x (Multiset.mem_add.2 (Or.inr hx))
  have CA := core (q := fun v : {v // v ∉ S} => q v.1) (t := fun v => T v.1) (N := N) q2' hs' a0 pa
    (fun v => (good v).1) ha L1 d1 c1 l1
  have CB := core (q := fun v : {v // v ∉ S} => q v.1) (t := fun v => T' v.1) (N := N) q2' hs' b0 pb
    (fun v => (good v).2.1) hb L2 d2 c2 l2
  have eser : ∀ (s : ℝ) (x : {v // v ∉ S} × ℕ), logEulerSeriesTerm (fun v : {v // v ∉ S} => q v.1) (cut S c) s x =
      logEulerSeriesTerm (fun v : {v // v ∉ S} => q v.1) (cut S a) s x - r * logEulerSeriesTerm (fun v : {v // v ∉ S} => q v.1) (cut S b) s x := by
    rintro s ⟨v, k⟩
    simp only [logEulerSeriesTerm, cut_succ]
    rw [((good v).2.2.2 (k + 1) (Nat.succ_pos k)).2.2.2.2.1]
    ring
  have Sγ : ∀ s : ℝ, s₀ < s → Summable (logEulerSeriesTerm (fun v : {v // v ∉ S} => q v.1) (cut S c) s) := fun s hs =>
    ((CA.1 s hs).sub ((CB.1 s hs).mul_left r)).congr fun x => (eser s x).symm
  have Tγ : Tendsto (fun s : ℝ => ∑' x, logEulerSeriesTerm (fun v : {v // v ∉ S} => q v.1) (cut S c) s x -
      ((m : ℝ) - r * m') * Real.log (s - s₀)⁻¹) (𝓝[>] s₀) (𝓝 (Real.log ‖cf‖ - r * Real.log ‖cf'‖)) := by
    refine (CA.2.sub (CB.2.const_mul r)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s₀ < s := hs
    rw [tsum_congr (eser s), (CA.1 s hs').tsum_sub ((CB.1 s hs').mul_left r), tsum_mul_left]
    ring
  refine ⟨fun j hj => finish hP c0 Sγ Tγ j hj, fun hd => finish2 hP c0 Sγ Tγ (Nat.cast_nonneg N) ?_ ?_ hd⟩
  · intro v j hj
    have h1 := coeff_le_card_mul_pow (q := fun v : {v // v ∉ S} => q v.1) (t := fun v => T v.1) (N := N) q1' a0 pa
      (fun v => (good v).1) ha v j hj
    refine le_trans ?_ h1
    obtain ⟨-, -, e1, -, e3, -⟩ := (good v).2.2.2 j hj
    rw [cut_pos S c v hj, cut_pos S a v hj, e3]
    have := mul_nonneg r0 e1
    linarith
  · intro v
    rw [cut_pos S c v two_pos]
    exact ((good v).2.2.2 2 two_pos).2.2.2.2.2 even_two

end EulerLogMeans
end CyclicBaseChange.RamanujanGL6
end
end
section
namespace CyclicBaseChange.RamanujanGL6
theorem meanC : MeanC := fun _ _ hP _ _ _ _ _ =>
  ⟨EulerLogMeans.mean_congr hP, EulerLogMeans.mean_add, EulerLogMeans.mean_smul, EulerLogMeans.mean_le hP,
    EulerLogMeans.mean_shift hP, EulerLogMeans.mean_mul hP, EulerLogMeans.mean_zero hP, EulerLogMeans.q_top hP⟩
theorem jM : LandauLemmaDifference := EulerLogMeans.jm
end CyclicBaseChange.RamanujanGL6
end
