import Gln.GaussianModel.AllRanks.Base.EfficientSystems
import Gln.GaussianModel.AllRanks.Base.MeanHeight
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Descent.Counting Filter Topology Finset Real
open Maass.Descent (hull degree)
open GaussianFoundations.Integers (constants)

variable {Ω : Lin} [World Ω] {k : SubField Ω} {A B C W Z Z' a : Ω.Sub Unit} {ν ν' ε d : ℝ} {f : Ω.Sub Unit → ℝ} {S : Set Site}

structure Layer (k : SubField Ω) (ν : ℝ) (Z a C : Ω.Sub Unit) : Prop where
  source : Neutral Z
  bdl : Bdl a
  lt : a < Z
  mem : k C
  neutral : Neutral C
  compl : IsCompl Z C
  one_le : 1 ≤ ν
  le_hull : ν * exc Z a ≤ rawHull (constants Ω) ν Z a

noncomputable def burden {α : Type*} (f : α → ℝ) (ν : ℝ) (Z a : α) : ℝ := f a - (1 - 2 * ν⁻¹) * f Z

namespace Layer
variable (h : Layer k ν Z a C)
include h

theorem target : 1 - rk (a ⊔ C) = rk Z - rk a := by rw [rk_sup_compl h.compl h.lt.le]; ring
theorem pos : 0 < rk Z - rk a := sub_pos.2 (rk_strictMono h.lt)
theorem ne_top : a ⊔ C ≠ ⊤ := target_pos.1 (h.target ▸ h.pos)

theorem above : Above ν (a ⊔ C) := fun K n => by
  have := (isMinimiser_self (k := constants Ω) h.source (zero_le_one.trans h.one_le) h.le_hull).mul_exc_sup_le_exc (Neutral.sup n h.neutral)
  have e := h.compl.sup_eq_top
  rw [exc, exc, show Z ⊔ (a ⊔ (K ⊔ C)) = ⊤ by order, show Z ⊔ (K ⊔ C) = ⊤ by order, sup_left_comm] at this
  simp only [rk_top, Nat.card_unique, Nat.cast_one] at this
  linarith [rk_mono (le_sup_left : K ≤ K ⊔ C)]

theorem le_burden (g : IsGauge (constants Ω) ⊤ f) : ν⁻¹ * f Z ≤ burden f ν Z a := by
  unfold burden; linarith [g.le_of_above h.source trivial h.lt.le h.one_le h.le_hull]

theorem burden_nonneg (g : IsGauge (constants Ω) ⊤ f) : 0 ≤ burden f ν Z a :=
  (mul_nonneg (inv_nonneg.2 (zero_le_one.trans h.one_le)) (g.nonneg Z)).trans (h.le_burden g)

protected theorem perm (g) : Layer k ν (perm g Z) (perm g a) (perm g C) :=
  ⟨by simpa using h.source, by simpa using h.bdl, by simpa [lt_iff_le_not_ge] using h.lt, by simpa using h.mem, by simpa using h.neutral,
    isCompl_hom h.compl (perm g).toHom, h.one_le, by simpa using h.le_hull⟩

end Layer

theorem entropy_le_add (l : A ≤ B) (one : 1 ≤ ν) (h : ∀ u ≥ ν, hull A u ≤ hull B u + ν * (rk B - rk A)) :
    (1 - rk A) * entropy A ≤ (1 - rk B) * entropy B + (rk B - rk A) * log ν := by
  have := area_linear (profile_profile A) (profile_profile B) (profile_min (zero_le_one.trans one)) (1 - rk A) (1 - rk B) (rk B - rk A) fun u p => by
    replace p := zero_le_one.trans p
    rw [mul_profile A p, mul_profile B p, mul_comm]
    obtain le | le := le_total ν u
    · rw [min_eq_left le]; exact h u le
    · rw [min_eq_right le, hull_eq, hull_eq, ← excess_of_ge₂ l]; exact unnormalisedHull_le_add_kernel p ..
  rw [area_min one] at this; unfold entropy; linarith

noncomputable def total (f : Ω.Sub Unit → ℝ) (d : ℝ) (W A : Ω.Sub Unit) : ℝ := (1 - rk A) * (entropy (A ⊔ W) - entropy A) + ht A / d + f A

theorem total_step (r : k.Rich) (le : k ≤ constants Ω) (o : constants Ω ≤ old k) (g : IsGauge (constants Ω) ⊤ f) (p : 0 < d) (b : Bdl A) (n : W ≠ ⊤)
    (c : S.Countable) (oW : On S W) (oA : On Sᶜ A) (oZ : On Sᶜ Z) (oZ' : On Sᶜ Z') (one : 1 ≤ ν) (lt : ν < ν')
    (m : IsMinimiser (constants Ω) ν ⊤ A Z) (m' : IsMinimiser (constants Ω) ν' ⊤ A Z') (ne : A ⊔ Z' ≠ A ⊔ Z) :
    ∃ a C, Layer k ν Z a C ∧ Indep (a ⊔ C) W ∧ rk Z - rk a = exc Z A - exc Z' A ∧ (rk Z - rk a) * (entropy (a ⊔ C ⊔ W) - log ν') + ht (a ⊔ C) / d +
      burden f ν Z a ≤ total f d W (A ⊔ Z') - total f d W (A ⊔ Z) + 2 * (ν⁻¹ * f Z) := by
  obtain ⟨C, kC, oC, i⟩ := r.exists_isCompl_off (o m.mem) c oZ
  have l := m.le_of_lt m' lt le_rfl le_rfl
  have e : A ⊔ Z' ⊔ Z = A ⊔ Z := by order
  have b' : Bdl (A ⊔ Z') := Bdl.sup b m'.mem.1
  have σ := rk_sup_add_inf (A ⊔ Z') Z
  have ind {X : Ω.Sub Unit} (o : On Sᶜ X) := (On.indep_compl oW o).symm
  rw [e] at σ
  have σ₁ : exc Z (A ⊔ Z') = rk Z - rk ((A ⊔ Z') ⊓ Z) := by rw [excess_eq_rank_sub_rank_inf₂, inf_comm]
  have σ₂ : rk (A ⊔ Z) - rk (A ⊔ Z') = rk Z - rk ((A ⊔ Z') ⊓ Z) := by linarith
  refine ⟨(A ⊔ Z') ⊓ Z, C, ⟨m.mem, Bdl.inf b' m.mem.1, inf_lt_right.2 fun l => ne (by order), kC, le kC, i, one, ?_⟩, ind (by in_class),
    by rw [← σ₁, Hulls.exc_sup_eq_sub_of_le l], ?_⟩
  · rw [inf_comm, unnormalisedHull_inf_kernel m.mem m.nonneg, m.unnormalisedHull_self m.nonneg le_rfl le_sup_left, Hulls.excess_self_inf₃]
  have h₁ := entropy_pieces (A := A ⊔ Z') i m.mem (le kC) (ind (by in_class)) (ind oZ) (ind oC) n
  have h₂ := entropy_le_add (sup_le_sup_left l A) (one.trans lt.le) fun u h => by
    rw [hull_eq, hull_eq, m.unnormalisedHull_quot (Class.top _) le_rfl (lt.le.trans h), σ₂, ← σ₁]
    refine (rawHull_le (m'.nonneg.trans h) m'.mem).trans ?_
    rw [excess_eq_zero₂.2 (le_sup_right : Z' ≤ _)]
    linarith [excess_triangle₄ ⊤ Z Z', m'.exc_le_mul_exc_sup m.mem le_top]
  have h₃ := ht_sup_add_inf b' m.mem.1
  have h₄ := g.sup_inf (A := A ⊔ Z') (B := Z) trivial trivial
  rw [e] at h₁ h₃ h₄
  rw [σ₁] at h₁
  rw [σ₂] at h₂
  unfold total burden
  linear_combination h₁ + h₂ + d⁻¹ * (h₃ + m.mem.2 + ht_sup_neutral (Bdl.inf b' m.mem.1) (le kC)) + h₄

theorem total_le (g : IsGauge (constants Ω) ⊤ f) (p : 0 < d) (b : Bdl A) (n : W ≠ ⊤) (iA : Indep A W) (iZ : Indep Z W) (one : 1 ≤ ν)
    (m : IsMinimiser (constants Ω) ν ⊤ A Z) : total f d W (A ⊔ Z) ≤ total f d W A + ν⁻¹ * f Z + (exc Z A - exc Z A * log (exc Z A)) := by
  obtain z | z := (exc_nonneg Z A).eq_or_lt'
  · simpa [z, excess_eq_zero₂.1 z] using mul_nonneg (inv_nonneg.2 m.nonneg) (g.nonneg Z)
  have e : rk (A ⊔ Z) - rk A = exc Z A := by rw [exc, sup_comm]
  have h₁ := area_linear (profile_profile (A ⊔ Z ⊔ W)) (profile_profile (A ⊔ W)) (profile_profile A) (1 - rk (A ⊔ Z ⊔ W)) (1 - rk (A ⊔ W)) 0 fun u p => by
    replace p := zero_le_one.trans p
    simpa [mul_profile _ p] using Descent.hull_anti (A := A ⊔ W) (B := A ⊔ Z ⊔ W) (by order) p
  rw [target_sup iA, target_sup (iA.sup_left iZ), zero_mul, add_zero, mul_right_comm, mul_right_comm (1 - rk A)] at h₁
  have h₂ := entropy_le_add (A := A) (B := A ⊔ Z) le_sup_left ((one_le_inv₀ z).2 ((excess_le_rk₂ ..).trans (rk_le_one _))) fun u h => by
    replace h := (inv_pos.2 z).le.trans h
    rw [e, inv_mul_cancel₀ z.ne']; linarith [Descent.hull_le_one A h, Descent.hull_nonneg (A ⊔ Z) h]
  have h₃ := g.le_of_above (A := A ⊓ Z) m.mem trivial inf_le_right one
    (by rw [inf_comm, unnormalisedHull_inf_kernel m.mem m.nonneg, m.unnormalisedHull_self m.nonneg le_rfl le_rfl, Hulls.excess_self_inf₃])
  rw [e, log_inv] at h₂
  unfold total
  linear_combination le_of_mul_le_mul_right h₁ (target_pos.2 n) + h₂ + h₃ + g.sup_inf (A := A) (B := Z) trivial trivial + d⁻¹ * ht_sup_neutral b m.mem + e +
    (1 - rk (A ⊔ Z)) * entropy.eq_def (A ⊔ Z ⊔ W) - (1 - rk A) * entropy.eq_def (A ⊔ W)

theorem price_exists_points_riemann_sum_le_integral {F : ℝ → ℝ} (i : IntervalIntegrable F MeasureTheory.volume 0 1) (z : ∀ t, 0 ≤ F t) (top : F 1 = 0) {θ : ℝ} (p : 0 < θ) (lt : θ < 1) :
    ∃ t : ℕ → ℝ, t 0 = 1 ∧ (∀ j, θ ^ j ≤ t j ∧ t (j + 1) < θ ^ j) ∧ ∀ n, (1 - θ) * ∑ j ∈ range (n + 1), t j * F (t j) ≤ ∫ t in 0..1, F t := by
  have mem (j : ℕ) : θ ^ j ∈ Set.uIcc 0 1 := Set.Icc_subset_uIcc ⟨by positivity, pow_le_one₀ p.le lt.le⟩
  have part (a b) := i.mono_set (Set.uIcc_subset_uIcc (mem a) (mem b))
  choose t m h using fun j => exists_mul_le_integral (part (j + 1) j) (pow_lt_pow_right_of_lt_one₀ p lt (by simp))
  refine ⟨fun j => j.casesOn 1 t, rfl, fun j => ⟨j.casesOn (by simp) fun j => (m j).1.le, (m j).2⟩, fun n => ?_⟩
  refine le_trans ?_ (intervalIntegral.integral_mono_interval (pow_pos p n).le (pow_le_pow_of_le_one p.le lt.le n.zero_le) (by simp) (.of_forall z) i)
  induction n with
  | zero => simp [top]
  | succ n ih =>
    have := z (t n)
    have := sub_pos.2 lt
    rw [sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals (part (n + 1) n) (part n 0)]
    linear_combination ih + h n + (1 - θ) * F (t n) * (m n).2.le

theorem exists_layer (r : k.Rich) (le : k ≤ constants Ω) (o : constants Ω ≤ old k) (ε0 : 0 < ε) : ∃ c > 0, ∀ {A W : Ω.Sub Unit} {d : ℝ}, Bdl A → A ≠ ⊤ →
    W ≠ ⊤ → Indep A W → 0 < d → ∃ ν₀, ∀ {f}, IsGauge (constants Ω) ⊤ f → f A ≤ c * (1 - rk A) → ∃ ν ≤ ν₀, ∃ Z a C, Layer k ν Z a C ∧ Indep (a ⊔ C) W ∧
      entropy (a ⊔ C ⊔ W) - log ν + degree (a ⊔ C) / d + burden f ν Z a / (rk Z - rk a) ≤ entropy (A ⊔ W) - entropy A + degree A / d + 4 * ε := by
  obtain ⟨θ, θ0, θ1, eθ⟩ : ∃ θ > 0, θ < 1 ∧ log θ = -ε := ⟨exp (-ε), exp_pos _, by simpa, log_exp _⟩
  have gap := sub_pos.2 θ1
  refine ⟨ε * (1 - θ) / 3, by positivity, fun {A W d} b nA nW i p => ?_⟩
  have r0 := target_pos.2 nA
  generalize eQ : entropy (A ⊔ W) - entropy A + degree A / d = Q
  obtain ⟨ρ, ρ0, small⟩ := Metric.eventually_nhds_iff.1 ((Continuous.tendsto' (f := fun x => x * (Q + 2 * ε) + (x - x * log x))
    (by fun_prop) 0 0 (by simp)).eventually_lt_const (mul_pos ε0 r0))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ρ0 θ1
  refine ⟨(θ ^ n)⁻¹, fun {f} g size => ?_⟩
  have min {Λ} (p : 0 ≤ Λ) := isMinimiser (k := constants Ω) (Class.top _) p A
  obtain ⟨int, J⟩ := g.jensen trivial le_top fun t m => min (inv_nonneg.2 m.1.le)
  obtain ⟨t, t0, ht, sum⟩ := price_exists_points_riemann_sum_le_integral int (fun _ => g.nonneg _) (by rw [minimiser_of_le_one (Class.top _) (by simp) (by simp), g.top]) θ0 θ1
  have pos (j) := (pow_pos θ0 j).trans_le (ht j).1
  have one (j) : 1 ≤ (t j)⁻¹ := (one_le_inv₀ (pos j)).2 (j.casesOn t0.le fun j => (ht j).2.le.trans (pow_le_one₀ θ0.le θ1.le))
  obtain ⟨T, S, -, c, dj, oA, oW⟩ := i.exists_countable
  replace oA := On.compl oA dj.symm
  obtain ⟨Z, eZ⟩ : ∃ Z : ℕ → Ω.Sub Unit, ∀ j, minimiser (constants Ω) (t j)⁻¹ ⊤ A = Z j := ⟨_, fun _ => rfl⟩
  have m (j) := eZ j ▸ min (inv_pos.2 (pos j)).le
  have oZ (j) : On Sᶜ (Z j) := eZ j ▸ on_minimiser (m j).nonneg (Class.top _) oA
  have Z0 : Z 0 = ⊤ := by rw [← eZ, minimiser_of_le_one (Class.top _) (m 0).nonneg (by simp [t0])]
  by_contra! bad
  have := sum_le_sum (s := range (n + 1)) (f := fun j => (exc (Z j) A - exc (Z (j + 1)) A) * (Q + 2 * ε))
      (g := fun j => total f d W (A ⊔ Z (j + 1)) - total f d W (A ⊔ Z j) + 2 * (t j * f (Z j))) fun j l => by
    by_cases ne : A ⊔ Z (j + 1) = A ⊔ Z j
    · simpa [exc, sup_comm _ A, ne] using mul_nonneg (pos j).le (g.nonneg (Z j))
    obtain ⟨a, C, L, i, σ, h⟩ := total_step r le o g p b nW c oW oA (oZ j) (oZ _) (one j) (inv_strictAnti₀ (pos _) ((ht j).2.trans_le (ht j).1)) (m j) (m _) ne
    have z := L.pos
    have bad := (bad _ (inv_anti₀ (pow_pos θ0 n) ((pow_le_pow_of_le_one θ0.le θ1.le (by grind)).trans (ht j).1)) _ _ _ L i).le
    have ratio := log_le_log (mul_pos θ0 (mul_pos θ0 (pos j))) (le_trans (b := θ ^ (j + 1)) (by
      cases j with
      | zero => simpa [t0] using mul_le_of_le_one_right θ0.le θ1.le
      | succ j => linear_combination θ ^ 2 * (ht j).2.le) (ht (j + 1)).1)
    rw [log_mul θ0.ne' (mul_pos θ0 (pos j)).ne', log_mul θ0.ne' (pos j).ne', eθ] at ratio
    rw [degree, L.target, log_inv] at bad
    rw [log_inv, inv_inv] at h
    rw [← σ]
    linear_combination h + (rk (Z j) - rk a) * (bad + ratio) + mul_div_cancel₀ (GaussianFoundations.ht (a ⊔ C) / d + burden f (t j)⁻¹ (Z j) a) z.ne'
  rw [← sum_mul, sum_range_sub' fun j => exc (Z j) A, sum_add_distrib, sum_range_sub fun j => total f d W (A ⊔ Z j), ← mul_sum, Z0, excess_top_unit₂,
    show total f d W (A ⊔ ⊤) = 0 by simp [total, g.top]] at this
  have last := total_le g p b nW i (On.indep_compl oW (oZ _)).symm (one _) (m (n + 1))
  replace small := small (y := exc (Z (n + 1)) A) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (exc_nonneg ..)]
    refine lt_of_le_of_lt ?_ ((ht n).2.trans hn)
    simpa using (inv_mul_le_iff₀ (pos _)).1 ((m (n + 1)).mul_share_le.trans (unnormalisedHull_le_rk (m _).nonneg)))
  have sum : ∑ j ∈ range (n + 1 + 1), t j * f (Z j) ≤ ε * (1 - rk A) / 3 := le_of_mul_le_mul_left (by simp only [← eZ]; linarith [sum (n + 1)]) gap
  rw [sum_range_succ] at sum
  rw [inv_inv, show total f d W A = (1 - rk A) * Q + f A by rw [total, ← eQ, degree]; field_simp] at last
  linarith [mul_nonneg (pos (n + 1)).le (g.nonneg (Z (n + 1))), mul_pos θ0 (mul_pos ε0 r0)]

end Grand.Base
