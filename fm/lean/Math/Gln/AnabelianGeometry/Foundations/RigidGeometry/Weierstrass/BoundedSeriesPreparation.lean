import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.Weierstrass.RingOfIntegers
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.LeadingTerm
noncomputable section
open Classical Filter IsLocalRing
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory PadicSections.B
section
variable {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l)

theorem exists_uniformiser_finite_extension : ∃ ϖ : ℂ_[l], ϖ ∈ k.1 ∧ ϖ ≠ 0 ∧ ‖ϖ‖ < 1 ∧ ∀ a ∈ k.1, ‖a‖ < 1 → ‖a‖ ≤ ‖ϖ‖ := by
  obtain ⟨ϖ, f, hU⟩ := exists_Uf_even_power k
  exact ⟨ϖ, ϖ.2, fun h => hU.1 (Subtype.ext h), hU.2.1, fun a ha h => (hU.2.2.2 a ha).1 h⟩

theorem finiteExtIntegers_isUnit_of_norm_eq_one {z : FiniteExtIntegers k} (h : ‖(z : ℂ_[l])‖ = 1) : IsUnit z := by
  have hz : (z : ℂ_[l]) ≠ 0 := by intro e; rw [e, norm_zero] at h; exact zero_ne_one h
  refine IsUnit.of_mul_eq_one (a := z) ⟨(z : ℂ_[l])⁻¹, k.1.inv_mem z.2.1, by rw [norm_inv, h, inv_one]⟩ ?_
  exact Subtype.ext (mul_inv_cancel₀ hz)

theorem finiteExtIntegers_norm_eq_one_of_isUnit {z : FiniteExtIntegers k} (h : IsUnit z) : ‖(z : ℂ_[l])‖ = 1 := by
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 h
  have e0 : (z : ℂ_[l]) * (w : ℂ_[l]) = 1 := congrArg Subtype.val hw
  have e : ‖(z : ℂ_[l])‖ * ‖(w : ℂ_[l])‖ = 1 := by rw [← norm_mul, e0, norm_one]
  have h1 := z.2.2
  have h2 := w.2.2
  nlinarith [norm_nonneg (z : ℂ_[l]), norm_nonneg (w : ℂ_[l])]

theorem norm_one_sub_eq_one_of_norm_lt_one {a : ℂ_[l]} (h : ‖a‖ < 1) : ‖1 - a‖ = 1 := by
  apply le_antisymm
  · calc ‖1 - a‖ = ‖1 + -a‖ := by rw [sub_eq_add_neg]
      _ ≤ max ‖(1 : ℂ_[l])‖ ‖-a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le (by rw [norm_one]) (by rw [norm_neg]; exact h.le)
  · have : ‖(1 : ℂ_[l])‖ ≤ max ‖1 - a‖ ‖a‖ := by
      have := IsUltrametricDist.norm_add_le_max (1 - a) a
      rwa [sub_add_cancel] at this
    rw [norm_one] at this
    rcases le_max_iff.1 this with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 h)

instance IsLocalRingFiniteExtIntegers : IsLocalRing (FiniteExtIntegers k) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    by_cases h : ‖(a : ℂ_[l])‖ = 1
    · exact Or.inl (finiteExtIntegers_isUnit_of_norm_eq_one k h)
    · right
      apply finiteExtIntegers_isUnit_of_norm_eq_one
      have h1 : ‖(a : ℂ_[l])‖ < 1 := lt_of_le_of_ne a.2.2 h
      have e : ((1 - a : FiniteExtIntegers k) : ℂ_[l]) = 1 - (a : ℂ_[l]) := rfl
      rw [e]; exact norm_one_sub_eq_one_of_norm_lt_one h1

theorem finiteExtIntegers_mem_maximalIdeal_iff (z : FiniteExtIntegers k) : z ∈ maximalIdeal (FiniteExtIntegers k) ↔ ‖(z : ℂ_[l])‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h; exact lt_of_le_of_ne z.2.2 (fun e => h (finiteExtIntegers_isUnit_of_norm_eq_one k e))
  · intro h hu; rw [finiteExtIntegers_norm_eq_one_of_isUnit k hu] at h; exact lt_irrefl _ h
end

section
variable {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l)

theorem finiteExtIntegers_mem_maximalIdeal_pow_iff {ϖ : ℂ_[l]} (hϖ : ϖ ∈ k.1) (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1)
    (hm : ∀ a ∈ k.1, ‖a‖ < 1 → ‖a‖ ≤ ‖ϖ‖) (n : ℕ) (z : FiniteExtIntegers k) :
    z ∈ ((maximalIdeal (FiniteExtIntegers k)) ^ n • ⊤ : Submodule (FiniteExtIntegers k) (FiniteExtIntegers k)) ↔
      ‖(z : ℂ_[l])‖ ≤ ‖ϖ‖ ^ n := by
  set p : FiniteExtIntegers k := ⟨ϖ, hϖ, h1.le⟩ with hpdef
  have hpc : (p : ℂ_[l]) = ϖ := rfl
  have hmax : maximalIdeal (FiniteExtIntegers k) = Ideal.span {p} := by
    ext z
    rw [finiteExtIntegers_mem_maximalIdeal_iff, Ideal.mem_span_singleton']
    constructor
    · intro hz
      have hz' := hm _ z.2.1 hz
      refine ⟨⟨(z : ℂ_[l]) / ϖ, k.1.div_mem z.2.1 hϖ, ?_⟩, Subtype.ext ?_⟩
      · rw [norm_div, div_le_one (norm_pos_iff.2 h0)]; exact hz'
      · push_cast; rw [hpc]; field_simp
    · rintro ⟨a, rfl⟩
      push_cast; rw [hpc, norm_mul]
      calc ‖(a : ℂ_[l])‖ * ‖ϖ‖ ≤ 1 * ‖ϖ‖ := mul_le_mul_of_nonneg_right a.2.2 (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact h1
  rw [smul_eq_mul, Ideal.mul_top, hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  have hp : (0 : ℝ) < ‖ϖ‖ ^ n := pow_pos (norm_pos_iff.2 h0) n
  constructor
  · rintro ⟨a, rfl⟩
    push_cast; rw [hpc, norm_mul, norm_pow]
    calc ‖(a : ℂ_[l])‖ * ‖ϖ‖ ^ n ≤ 1 * ‖ϖ‖ ^ n := mul_le_mul_of_nonneg_right a.2.2 hp.le
      _ = _ := one_mul _
  · intro hz
    refine ⟨⟨(z : ℂ_[l]) / ϖ ^ n, k.1.div_mem z.2.1 (pow_mem hϖ n), ?_⟩, Subtype.ext ?_⟩
    · rw [norm_div, norm_pow, div_le_one hp]; exact hz
    · push_cast; rw [hpc]; field_simp

instance IsAdicCompleteFiniteExtIntegers : IsAdicComplete (maximalIdeal (FiniteExtIntegers k)) (FiniteExtIntegers k) := by
  obtain ⟨ϖ, hϖ, h0, h1, hm⟩ := exists_uniformiser_finite_extension k
  have hP := finiteExtIntegers_mem_maximalIdeal_pow_iff k hϖ h0 h1 hm
  have hr0 : 0 ≤ ‖ϖ‖ := norm_nonneg _
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    have hle : ∀ n : ℕ, ‖(x : ℂ_[l])‖ ≤ ‖ϖ‖ ^ n := fun n => by
      have := hx n
      rw [SModEq.sub_mem, sub_zero] at this
      exact (hP n x).1 this
    have ht : Tendsto (fun n : ℕ => ‖ϖ‖ ^ n) atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 h1
    have h2 : ‖(x : ℂ_[l])‖ ≤ 0 := ge_of_tendsto ht (Eventually.of_forall hle)
    exact Subtype.ext (norm_le_zero_iff.1 h2)
  · intro f hf
    have hd : ∀ m n, m ≤ n → ‖(f m : ℂ_[l]) - f n‖ ≤ ‖ϖ‖ ^ m := fun m n h => (hP m _).1 (SModEq.sub_mem.1 (hf h))
    have hc : CauchySeq (fun n => (f n : ℂ_[l])) := by
      apply cauchySeq_of_le_geometric ‖ϖ‖ 1 h1
      intro n; rw [dist_eq_norm, one_mul]; exact hd n (n + 1) (Nat.le_succ n)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    have hLk : L ∈ k.1 := (isClosed_finite_extension_padicComplex k).mem_of_tendsto hL (Eventually.of_forall fun n => (f n).2.1)
    have hL1 : ‖L‖ ≤ 1 := le_of_tendsto hL.norm (Eventually.of_forall fun n => (f n).2.2)
    refine ⟨⟨L, hLk, hL1⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, hP]
    show ‖(f n : ℂ_[l]) - L‖ ≤ _
    have ht : Tendsto (fun m => ‖(f n : ℂ_[l]) - f m‖) atTop (nhds ‖(f n : ℂ_[l]) - L‖) :=
      (tendsto_const_nhds.sub hL).norm
    exact le_of_tendsto ht (eventually_atTop.2 ⟨n, fun m hm => hd n m hm⟩)
end

section
variable {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l)

theorem powerSeries_map_finiteExtIntegers_coe (P0 : Polynomial (FiniteExtIntegers k)) :
    PowerSeries.map (FiniteExtIntegers k).subtype (P0 : PowerSeries (FiniteExtIntegers k)) =
      ((P0.map (FiniteExtIntegers k).subtype : Polynomial ℂ_[l]) : PowerSeries ℂ_[l]) := by
  ext n
  rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]

theorem weierstrass_preparation_bounded_series (f : ℕ → ℂ_[l]) (hk : ∀ n, f n ∈ k.1) (hB : ∃ B : ℝ, ∀ n, ‖f n‖ ≤ B) (h0 : f ≠ 0) :
    ∃ (P : Polynomial ℂ_[l]) (u v : PowerSeries ℂ_[l]), P ≠ 0 ∧ (∀ i, P.coeff i ∈ k.1) ∧
      (∀ n, PowerSeries.coeff n u ∈ k.1 ∧ ‖PowerSeries.coeff n u‖ ≤ 1) ∧
      (∀ n, PowerSeries.coeff n v ∈ k.1 ∧ ‖PowerSeries.coeff n v‖ ≤ 1) ∧ u * v = 1 ∧
      PowerSeries.mk f = (P : PowerSeries ℂ_[l]) * u := by
  set a : ℤ → ℂ_[l] := fun n => if 0 ≤ n then f n.toNat else 0 with ha
  have hak : ∀ n, a n ∈ k.1 := fun n => by
    simp only [ha]; split_ifs
    · exact hk _
    · exact k.1.zero_mem
  obtain ⟨B, hB⟩ := hB
  have haB : ∃ B : ℝ, ∀ n, ‖a n‖ ≤ B := ⟨max B 0, fun n => by
    simp only [ha]; split_ifs
    · exact (hB _).trans (le_max_left _ _)
    · rw [norm_zero]; exact le_max_right _ _⟩
  have hat : Tendsto a atBot (nhds 0) := by
    apply tendsto_const_nhds.congr'
    rw [EventuallyEq, eventually_atBot]
    exact ⟨-1, fun n hn => by simp only [ha]; rw [if_neg (by omega)]⟩
  have ha0 : a ≠ 0 := by
    intro e; apply h0; funext n
    have := congrFun e (n : ℤ)
    simp only [ha, Pi.zero_apply] at this
    rw [if_pos (by omega)] at this
    simpa using this
  obtain ⟨i0, hi0, hmax, -⟩ := exists_leading_term_of_bounded k a hak haB hat ha0
  have hi0p : 0 ≤ i0 := by
    by_contra h; apply hi0; simp only [ha]; rw [if_neg h]
  set d := i0.toNat with hd
  have hai : a i0 = f d := by simp only [ha]; rw [if_pos hi0p]
  set c := f d with hc
  have hc0 : c ≠ 0 := by rw [← hai]; exact hi0
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hfm : ∀ n, ‖f n‖ ≤ ‖c‖ := fun n => by
    have := hmax (n : ℤ)
    rw [hai] at this
    simp only [ha] at this
    rw [if_pos (by omega)] at this
    simpa using this
  set gO : PowerSeries (FiniteExtIntegers k) := PowerSeries.mk fun n =>
    ⟨f n / c, k.1.div_mem (hk n) (hk d), by rw [norm_div, div_le_one hcn]; exact hfm n⟩ with hgO
  have hgd : PowerSeries.coeff d gO = 1 := by
    rw [hgO, PowerSeries.coeff_mk]; exact Subtype.ext (div_self hc0)
  have hg : gO.map (IsLocalRing.residue (FiniteExtIntegers k)) ≠ 0 := by
    intro e
    have := congrArg (PowerSeries.coeff d) e
    rw [PowerSeries.coeff_map, hgd, map_one, map_zero] at this
    exact one_ne_zero this
  obtain ⟨P0, h1, H⟩ := PowerSeries.exists_isWeierstrassFactorization hg
  set ι := (FiniteExtIntegers k).subtype with hι
  refine ⟨Polynomial.C c * P0.map ι, PowerSeries.map ι h1, PowerSeries.map ι ↑(H.isUnit.unit⁻¹), ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · intro i
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    exact k.1.mul_mem (hk d) (P0.coeff i).2.1
  · intro n; rw [PowerSeries.coeff_map]; exact (PowerSeries.coeff n h1).2
  · intro n; rw [PowerSeries.coeff_map]; exact (PowerSeries.coeff n (↑(H.isUnit.unit⁻¹) : PowerSeries (FiniteExtIntegers k))).2
  · rw [← map_mul, IsUnit.mul_val_inv, map_one]
  · ext n
    rw [Polynomial.coe_mul, Polynomial.coe_C, ← powerSeries_map_finiteExtIntegers_coe, mul_assoc, ← map_mul, ← H.eq_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk, hgO, PowerSeries.coeff_mk]
    show f n = c * (f n / c)
    field_simp
  · intro e
    apply h0; funext n
    have h2 : PowerSeries.mk f = ((Polynomial.C c * P0.map ι : Polynomial ℂ_[l]) : PowerSeries ℂ_[l]) * PowerSeries.map ι h1 := by
      ext m
      rw [Polynomial.coe_mul, Polynomial.coe_C, ← powerSeries_map_finiteExtIntegers_coe, mul_assoc, ← map_mul, ← H.eq_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk, hgO, PowerSeries.coeff_mk]
      show f m = c * (f m / c)
      field_simp
    rw [e, Polynomial.coe_zero, zero_mul] at h2
    have := congrArg (PowerSeries.coeff n) h2
    rw [PowerSeries.coeff_mk, map_zero] at this
    exact this
end
end PadicSections.G.LocalCurveModels
