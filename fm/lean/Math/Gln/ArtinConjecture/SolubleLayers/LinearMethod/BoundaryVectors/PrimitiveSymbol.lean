import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.HolomorphicSeries
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {I X : Type} [Fintype I] {D : Disc p I X} {ρ ρ' : I → ℝ}
  [DecidableEq I]

namespace Lw
open BanachLaurentSeries hiding single_mem const_mem

theorem add_lt {a b : BanachLaurentSeries ℂ_[p] ρ} {ε} (h : ‖a‖ < ε) (k : ‖b‖ < ε) : ‖a + b‖ < ε :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)

variable (p ρ) in
def V : AddSubgroup (BanachLaurentSeries ℂ_[p] ρ) where
  carrier := {F | ∀ a : Pole p I, ‖pp a F‖ < 1}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' h k a := by rw [map_add]; exact Ser.add_lt' (h a) (k a)

variable (p ρ) in
def O : Subring (BanachLaurentSeries ℂ_[p] ρ) where
  carrier := {F | (∀ i, F ∈ reg _ ρ i) ∧ ∀ G ∈ V p ρ, F * G ∈ V p ρ}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' h k := ⟨fun i => add_mem (h.1 i) (k.1 i), fun G g => by rw [add_mul]; exact add_mem (h.2 G g) (k.2 G g)⟩
  mul_mem' h k := ⟨fun i => mul_mem (h.1 i) (k.1 i), fun G g => by rw [mul_assoc]; exact h.2 _ (k.2 G g)⟩

theorem single_mem (a : I → PInvertedNaturals p) {c : ℂ_[p]} (h : ‖c‖ ≤ 1) : single ρ (rat a) c ∈ O p ρ :=
  ⟨fun i => BanachLaurentSeries.single_mem (a := rat a) (Rat.cast_nonneg.1 (Ser.exponent_nonneg₂ (a i))) _, fun G g b => by
    rw [pp, coeff_single_mul, ← neg_add', norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt (g (b.add a))⟩

theorem const_mem {c : ℂ_[p]} (h : ‖c‖ ≤ 1) : BanachLaurentSeries.const ρ c ∈ O p ρ := const_eq ρ c ▸ single_mem 0 h
theorem mon_mem (x a) : BanachLaurentSeries.const ρ (D.mon a x) ∈ O p ρ := const_mem ((Disc.mem_int.1 (Disc.mon_mem a)).2 x)

variable (D ρ) in
def w (x : X) (k : ℕ) (i : I) : BanachLaurentSeries ℂ_[p] ρ :=
  single ρ (rat (Pi.single i (ppow p (-k)))) 1 - BanachLaurentSeries.const ρ (D.mon (Pi.single i (ppow p (-k))) x)

variable (D ρ) in
abbrev J (x : X) (k : ℕ) : Submodule (O p ρ) (BanachLaurentSeries ℂ_[p] ρ) := .span _ (Set.range (w D ρ x k))

theorem mem_closure (x : X) (hρ : IsRad ρ) {f} (hf : f ∈ D.int) :
    ofFun D ρ f - BanachLaurentSeries.const ρ (f x) ∈ closure {F | ∀ᶠ k in atTop, F ∈ J D ρ x k} := by
  let S (k : ℕ) : AddSubmonoid (I → PInvertedNaturals p) :=
    { carrier := {a | single ρ (rat a) 1 - BanachLaurentSeries.const ρ (D.mon a x) ∈ J D ρ x k}
      zero_mem' := by simp [Ser.mon_zero, show rat (0 : I → PInvertedNaturals p) = 0 from rfl]
      add_mem' := fun {a b} ha hb => by
        rw [Set.mem_setOf]
        convert add_mem ((J D ρ x k).smul_mem ⟨_, single_mem a norm_one.le⟩ hb) ((J D ρ x k).smul_mem ⟨_, mon_mem (D := D) x b⟩ ha) using 1
        simp only [Subring.smul_def, smul_eq_mul, mul_sub, single_mul, HolomorphicLaurentSeries.rat_add, Ser.mon_add, Pi.mul_apply, map_mul, mul_one]; ring }
  have hS (a : I → PInvertedNaturals p) : ∀ᶠ k in atTop, a ∈ S k := by
    choose n m e using fun i => (a i).2
    filter_upwards [eventually_all.2 fun i => eventually_ge_atTop (n i)] with k hk
    rw [← Finset.univ_sum_single a]
    refine sum_mem fun i _ => ?_
    have : a i = (m i * p ^ (k - n i)) • ppow p (-k) := Subtype.ext (by
      have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      simp [ppow, Ser.coe_nat, ← e, pow_sub₀ _ this (hk i)]; field_simp)
    rw [this, Pi.single_smul]
    exact (S k).nsmul_mem (Submodule.subset_span ⟨i, rfl⟩) _
  have hh := Disc.mem_hol hf
  rw [const_eq]
  refine mem_closure_of_tendsto (((HolomorphicLaurentSeries.good_id D hρ).hasSum hh).sub (((Disc.isSeries_coeff hh).sum x).map _ (BanachLaurentSeries.continuous_single ρ 0)))
    (.of_forall fun s => (s.eventually_all.2 fun a _ => hS a).mono fun k hk => sum_mem fun a ha => ?_)
  convert (J D ρ x k).smul_mem ⟨_, const_mem ((Disc.norm_le_iff hh).1 (Disc.mem_int.1 hf).2 a)⟩ (hk a ha) using 1
  simp [Subring.smul_def, mul_sub, const_eq, single_mul]

theorem exists_cof {u v : I → BanachLaurentSeries ℂ_[p] ρ} {c} (hc : Symbol.IsCof (reg _ ρ) u c) {C : ℝ} (hC : 1 ≤ C) (cC : ∀ i j, ‖c i j‖ ≤ C)
    (hv : ∀ i, ‖u i - v i‖ < 1 / C ^ (Fintype.card I + 1)) (hr : ∀ i l, v i ∈ reg _ ρ l) :
    ∃ c', Symbol.IsCof (reg _ ρ) v c' ∧ ‖c.det - c'.det‖ < 1 := by
  have C0 : 0 < C := by linarith
  have e0 : 0 < 1 / C ^ Fintype.card I := by positivity
  have e1 : 1 / C ^ Fintype.card I ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hC) (by positivity)
  have h1 (i) : ‖1 - c i ⬝ᵥ v‖ < 1 / C ^ Fintype.card I := by
    rw [← hc.one i, ← dotProduct_sub, dotProduct]
    refine Finset.sum_induction _ (‖·‖ < _) (fun _ _ => add_lt) (by rwa [norm_zero]) fun j _ => ?_
    exact ((norm_mul_le _ _).trans_lt (mul_lt_mul' (cC i j) (hv j) (norm_nonneg _) C0)).trans_eq (by rw [pow_succ]; field_simp)
  choose k k1 k2 k3 using fun i => BanachLaurentSeries.exists_inv ((h1 i).trans_le e1)
  have mul {a b : BanachLaurentSeries ℂ_[p] ρ} {ε} (ha : ‖1 - a‖ < 1) (hb : ‖b‖ < ε) : ‖a * b‖ < ε := by
    rw [show a * b = b + -((1 - a) * b) by ring]
    exact add_lt hb (by rw [norm_neg]; exact (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) ha.le).trans_lt hb))
  refine ⟨.of fun i j => k i * c i j, ⟨fun i j l h => mul_mem (k3 i l ?_) (hc.mem i j l h), fun i => (smul_dotProduct (k i) (c i) v).trans (k1 i)⟩, ?_⟩
  · rw [dotProduct]; exact sum_mem fun j _ => mul_mem (hc.mem i j l h) (hr j l)
  have hd : ‖c.det‖ ≤ C ^ Fintype.card I := by
    rw [Matrix.det_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun s _ => ?_
    rw [norm_units_zsmul]
    exact (Finset.norm_prod_le _ _).trans ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => cC _ _).trans (by simp))
  have : ‖1 - ∏ i, k i‖ < 1 / C ^ Fintype.card I := Finset.prod_induction _ (‖1 - ·‖ < _)
    (fun a b ha hb => by rw [show 1 - a * b = 1 - a + a * (1 - b) by ring]; exact add_lt ha (mul (ha.trans_le e1) hb))
    (by rwa [sub_self, norm_zero]) fun i _ => by
      have := mul (k2 i) (h1 i)
      rwa [mul_sub, k1, mul_one, norm_sub_rev] at this
  rw [Matrix.det_mul_column, ← one_sub_mul]
  exact (norm_mul_le_of_le le_rfl hd).trans_lt ((lt_div_iff₀ (by positivity)).1 this)

theorem exists_cof_w (x : X) (hρ : IsRad ρ) (hx : ∀ i, ‖D.T x i 1‖ < ρ i) (k : ℕ) :
    ∃ (c : _) (a : Pole p I), Symbol.IsCof (reg _ ρ) (w D ρ x k) c ∧ pp a c.det = 1 := by
  have d0 : (0 : ℚ) < ppow p (-k) := zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  unfold w
  generalize ppow p (-k) = d at d0
  have hr (i : I) : rat (Pi.single i d) = Pi.single i d.1 := by funext j; by_cases e : j = i <;> simp [rat, e]
  let y (i : I) := single ρ (-Pi.single i d.1) (D.T x i d)
  have hy (i) : ‖y i‖ < 1 := by
    rw [BanachLaurentSeries.norm_single, wgt_neg_eq_inv, mul_inv_lt_iff₀ (radiusWeight_pos _ _), radiusWeight_eq_prod _ hρ.pos, Fintype.prod_eq_single i fun j h => by simp [h], norm_addChar]
    simpa using Real.rpow_lt_rpow (norm_nonneg _) (hx i) (Rat.cast_pos.2 d0)
  have hs (i) := (summable_geometric_of_norm_lt_one (hy i)).hasSum
  refine ⟨.diagonal fun i => (∑' n : ℕ, y i ^ n) * single ρ (-Pi.single i d.1) 1, ⟨fun _ => d, fun _ => d0⟩, ⟨fun i j l h => ?_, fun i => ?_⟩, ?_⟩
  · have (c : ℂ_[p]) : single ρ (-Pi.single i d.1) c ∈ reg _ ρ l := BanachLaurentSeries.single_mem (by simp [h]) _
    rw [Matrix.diagonal_apply]; split_ifs
    exacts [mul_mem ((isClosed_reg l).mem_of_tendsto (hs i) (.of_forall fun _ => sum_mem fun _ _ => pow_mem (this _) _)) (this _), zero_mem _]
  · rw [diagonal_dotProduct, mul_assoc]
    exact (congrArg _ (by simp [y, hr, mul_sub, const_eq, single_mul, Ser.mon_single])).trans (geom_series_mul_neg _ (hy i))
  have key (s : Finset I) : ∀ a : I → ℚ, 0 ≤ a →
      coeff (a - ∑ i ∈ s, Pi.single i d.1) (∏ i ∈ s, (∑' n : ℕ, y i ^ n) * single ρ (-Pi.single i d.1) 1) = if 0 = a then 1 else 0 := by
    induction s using Finset.induction_on with
    | empty => intro a _; rw [Finset.prod_empty, ← BanachLaurentSeries.single_one, coeff_single]; simp
    | insert i s hi ih =>
      intro a ha
      have pw (n : ℕ) : y i ^ n = single ρ (-(n • Pi.single i d.1)) (D.T x i d ^ n) := by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, ih, single_mul, succ_nsmul, neg_add, pow_succ]
      rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_assoc, mul_left_comm, coeff_single_mul, one_mul, sub_neg_eq_add,
        sub_add_eq_sub_sub_swap, sub_add_cancel, ← (((hs i).mul_right _).map _ (continuous_coeff _)).tsum_eq, tsum_eq_single 0 fun n hn => ?_]
      · simpa using ih a ha
      rw [comp_apply, pw, coeff_single_mul, sub_right_comm, sub_neg_eq_add,
        ih _ (add_nonneg ha (nsmul_nonneg (Pi.single_nonneg.2 d0.le) _)), if_neg, mul_zero]
      exact fun e => (add_pos_of_nonneg_of_pos (ha i) (nsmul_pos d0 hn)).ne (by simpa using congrFun e i)
  have := key .univ 0 le_rfl
  rw [if_pos rfl, zero_sub, Finset.univ_sum_single fun _ => d.1] at this
  rw [Matrix.det_diagonal]; exact this
end Lw

open Lw in
theorem IsKernel.exists_one_le {u : I → X → ℂ_[p]} {g : X → ℂ_[p]} {C : ℝ} {κ} (h : IsKernel D ρ u g C κ) (hρ : IsRad ρ)
    (hC : 1 ≤ C) (hu : ∀ i, u i ∈ D.int) (hg : g ∈ D.int) {x : X} (hx : ∀ i, ‖D.T x i 1‖ < ρ i) (hgx : ‖g x‖ = 1)
    (hux : ∀ i, ‖u i x‖ * C ^ (Fintype.card I + 1) < 1) : ∃ a, 1 ≤ ‖κ 0 a‖ := by
  obtain ⟨c, hc, cC, hκ⟩ := h
  by_contra! H
  have C0 : 0 < C := by linarith
  have k0 : Symbol.kap c 0 = c.det := by
    rw [Symbol.kap, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod, Finset.prod_eq_one, mul_one]
    have (F : MvPowerSeries I (BanachLaurentSeries ℂ_[p] ρ)) (h : F.constantCoeff = 1) : (Ring.inverse F).constantCoeff = 1 := by
      simpa [h] using congrArg MvPowerSeries.constantCoeff (Ring.inverse_mul_cancel F (MvPowerSeries.isUnit_iff_constantCoeff.2 (h ▸ isUnit_one)))
    exact fun i _ => this _ (by simp)
  have H : ofFun D ρ g * c.det ∈ V p ρ := fun a => by rw [← k0, ← hκ]; exact H a
  have ball {F : BanachLaurentSeries ℂ_[p] ρ} (h : ‖F‖ < 1) : F ∈ V p ρ := fun a => (hρ.norm_principalPart_le a F).trans_lt h
  have triv {F} (h : F ∈ Symbol.triv (BanachLaurentSeries.reg ℂ_[p] ρ)) : F ∈ V p ρ := fun a => by simp [pp_eq_zero_of_mem_triv h]
  have (i : I) : ∃ v, (∀ᶠ k in atTop, v ∈ J D ρ x k) ∧ ‖ofFun D ρ (u i) - v‖ < 1 / C ^ (Fintype.card I + 1) := by
    obtain ⟨v, a, b⟩ := Metric.mem_closure_iff.1 (mem_closure x hρ (hu i)) (1 / C ^ (Fintype.card I + 1)) (by positivity)
    rw [dist_eq_norm, sub_right_comm] at b
    exact ⟨v, a, by simpa using add_lt b ((BanachLaurentSeries.norm_const ρ _).trans_lt ((lt_div_iff₀ (by positivity)).2 (hux i)))⟩
  choose v vJ hv using this
  have JO {k F} (h : F ∈ J D ρ x k) : F ∈ O p ρ := by
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
    exact sum_mem fun i _ => mul_mem (b i).2 (sub_mem (single_mem _ norm_one.le) (mon_mem x _))
  obtain ⟨c', hc', near⟩ := exists_cof hc hC cC hv fun i => (JO (vJ i).exists.choose_spec).1
  obtain ⟨G, hG, GJ⟩ := mem_closure_iff.1 (mem_closure x hρ hg) {G | ‖(ofFun D ρ g - BanachLaurentSeries.const ρ (g x) - G) * c'.det‖ < 1}
    (isOpen_lt (by fun_prop) continuous_const) (by simp)
  have g1 : ‖ofFun D ρ g‖ ≤ 1 := (hρ.norm_ofFun_le_iff (Disc.mem_hol hg)).2 fun y _ => (Disc.mem_int.1 hg).2 y
  have H : (BanachLaurentSeries.const ρ (g x) + G) * c'.det ∈ V p ρ := by
    convert sub_mem (sub_mem H (ball (F := ofFun D ρ g * (c.det - c'.det))
      ((norm_mul_le _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) g1).trans_lt near)))) (ball hG) using 1
    ring
  obtain ⟨k, vk, Gk⟩ := ((eventually_all.2 vJ).and GJ).exists
  choose B hB using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 (vk i)
  obtain ⟨b, rfl : ∑ i, (b i).1 * w D ρ x k i = G⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 Gk
  obtain rfl : (Matrix.of fun i j => (B i j).1).mulVec (w D ρ x k) = v := funext hB
  obtain ⟨d, a, hd, ha⟩ := exists_cof_w x hρ hx k
  have gO := add_mem (const_mem (ρ := ρ) hgx.le) (JO Gk)
  have : BanachLaurentSeries.const ρ (g x) * d.det ∈ V p ρ := by
    convert sub_mem (add_mem (gO.2 _ (triv (hd.transform hc' fun i j => (B i j).2.1)))
      ((Symbol.det_mem (c := .of fun i j => (B i j).1) (O p ρ) fun i j => (B i j).2).2 _ H))
      (sum_mem (t := .univ) fun i _ => (b i).2.2 _ (triv (hd.mul_det i))) using 1
    simp only [← mul_assoc, ← Finset.sum_mul]; ring
  simpa [ha, hgx] using this a

end ArtinSoluble.L.Vec
