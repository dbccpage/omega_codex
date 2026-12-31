import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Disc

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise

theorem iterate_derivation_mul {k K : Type} [CommRing k] [CommRing K] [Algebra k K] (d : Derivation k K K)
    (n : ℕ) (a b : K) :
    d^[n] (a * b) = ∑ i ∈ Finset.range (n + 1), n.choose i • (d^[i] a * d^[n - i] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_choose_succ_nsmul (fun i j => d^[i] a * d^[j] b), Function.iterate_succ_apply', ih,
      map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_nsmul, Derivation.leibniz, Nat.sub_add_comm (Finset.mem_range_succ_iff.1 hi)]
    simp only [Function.iterate_succ_apply', smul_eq_mul]
    ring

theorem valuation_iterate_le_of_mul {k K : Type} [CommRing k] [Field K] [Algebra k K] (d : Derivation k K K)
    (w : ValuationSubring K) {f b : K} (hb₀ : b ≠ 0)
    (ha : ∀ n : ℕ, w.valuation (d^[n] (f * b)) ≤ w.valuation (n.factorial * (f * b)))
    (hb : ∀ n : ℕ, w.valuation (d^[n] b) ≤ w.valuation (n.factorial * b)) (n : ℕ) :
    w.valuation (d^[n] f) ≤ w.valuation (n.factorial * f) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  have e : d^[n] f * b = d^[n] (f * b) - ∑ i ∈ Finset.range n, n.choose i • (d^[i] f * d^[n - i] b) := by
    simp [iterate_derivation_mul, Finset.sum_range_succ]
  refine le_of_mul_le_mul_right ?_ (w.valuation.pos_iff.2 hb₀)
  rw [← map_mul, ← map_mul, e, mul_assoc]
  refine w.valuation.map_sub_le (ha n) (w.valuation.map_sum_le fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [nsmul_eq_mul, map_mul, map_mul]
  grw [ih i hi, hb]
  rw [← map_mul, ← map_mul, ← Nat.choose_mul_factorial_mul_factorial hi.le]
  exact le_of_eq (congrArg _ (by push_cast; ring))

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Y : X.Cover} {v z : ValuationSubring X.Ω} {f x : X.Ω}

namespace ResidueDisc
variable (D : ResidueDisc Y v z)

theorem derivation_mem_cover (hf : f ∈ Y ⊔ X.geometric) : derivation D.coord f ∈ Y ⊔ X.geometric :=
  Forms.derivation_mem (D.mem_cover D.coord_mem) hf

theorem hasse_mem_nonunits (hf : f ∈ Y ⊔ X.geometric) (hv : f ∈ v.nonunits) (n : ℕ) :
    (derivation D.coord)^[n] f / n.factorial ∈ v.nonunits := by
  obtain ⟨w, hw⟩ := D.isParameter.exists_isGaussPoint
  have h₀ (n : ℕ) : (n.factorial : X.Ω) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have gauss {a : X.Ω} (ha : a ∈ D.ring) := hw.isGreatest a ⟨D.mem_germs ha, 1, D.norm_coeff_le ha⟩
  have bound {a : X.Ω} (ha : a ∈ D.ring) (n : ℕ) :
      w.valuation ((derivation D.coord)^[n] a) ≤ w.valuation (n.factorial * a) := by
    obtain ⟨i, hi⟩ := (gauss (Function.Iterate.rec (· ∈ D.ring) ha (fun _ => D.derivation_mem) n)).1
    have e : (taylorCoeff z D.coord ((derivation D.coord)^[n] a) i : X.Ω) =
        (i + n).choose n * (n.factorial * taylorCoeff z D.coord a (i + n)) := by
      simp only [taylorCoeff, ← Function.iterate_add_apply]
      push_cast
      field_simp [h₀]
      rw [← Nat.add_choose_mul_factorial_mul_factorial]
      push_cast
      ring
    simp only [← hi, e, map_mul]
    exact mul_le_of_le_one_of_le ((w.valuation_le_one_iff _).2 (natCast_mem w _))
      (mul_le_mul' le_rfl ((gauss ha).2 ⟨_, rfl⟩))
  have key : w.valuation ((derivation D.coord)^[n] f) ≤ w.valuation (n.factorial * f) := by
    obtain ⟨a, ha, b, hb, rfl⟩ := D.fraction f hf
    rcases eq_or_ne b 0 with rfl | hb₀
    · simp
    · exact valuation_iterate_le_of_mul _ w hb₀ (by rw [div_mul_cancel₀ _ hb₀]; exact bound ha) (bound hb) n
  rw [← mem_nonunits_of_mem_fibre (D.gauss w hw) hf, w.mem_nonunits_iff] at hv
  rw [← mem_nonunits_of_mem_fibre (D.gauss w hw) (div_mem (Function.Iterate.rec
    (· ∈ Y ⊔ X.geometric) hf (fun _ => D.derivation_mem_cover) n) (natCast_mem _ _)),
    w.mem_nonunits_iff]
  refine lt_of_le_of_lt ?_ hv
  rwa [map_div₀, div_le_iff₀' (w.valuation.pos_iff.2 (h₀ n)), ← map_mul]

include D in
theorem exists_pow_mul_mem_nonunits (hf : f ∈ Y ⊔ X.geometric) (hv : f ∈ v.nonunits)
    (hx : x ∈ Y ⊔ X.geometric) : ∃ n : ℕ, f ^ n * x ∈ v.nonunits := by
  obtain ⟨a, ha⟩ := D.exists_valuation_eq hf
  obtain ⟨b, hb⟩ := D.exists_valuation_eq hx
  rw [v.mem_nonunits_iff, ha, ← v.mem_nonunits_iff, mem_nonunits_iff_norm_lt D.isPadic] at hv
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hv).mul_const
    ‖toComplex X b‖).eventually_lt_const (u := 1) (by simp)).exists
  have h := (mem_nonunits_iff_norm_lt D.isPadic (a ^ n * b)).2 (by
    rwa [map_mul, map_pow, norm_mul, norm_pow])
  refine ⟨n, ?_⟩
  rwa [v.mem_nonunits_iff, map_mul, map_pow, ha, hb, ← map_pow, ← map_mul, ← v.mem_nonunits_iff]

theorem exists_approximate_primitive (hf : f ∈ Y ⊔ X.geometric) (hv : f - 1 ∈ v.nonunits)
    (hx : IsAlgebraic X.k x) :
    ∃ h ∈ Y ⊔ X.geometric, x * logDerivative D.coord f - derivation D.coord h ∈ v.nonunits := by
  have hf₀ : f ≠ 0 := by rintro rfl; simp [v.mem_nonunits_iff] at hv
  have hxY : x ∈ Y ⊔ X.geometric := le_sup_right (a := Y) (mem_geometric_of_isAlgebraic hx)
  have key (n : ℕ) : ∃ h ∈ Y ⊔ X.geometric,
      derivation D.coord h = (1 - (1 - f) ^ n) * (x * logDerivative D.coord f) := by
    induction n with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ n ih =>
      obtain ⟨h, hh, e⟩ := ih
      refine ⟨h - x * (1 - f) ^ (n + 1) / (n + 1 : ℕ),
        sub_mem hh (div_mem (mul_mem hxY (pow_mem (sub_mem (one_mem _) hf) _)) (natCast_mem _ _)), ?_⟩
      have hn : ((n + 1 : ℕ) : X.Ω) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
      simp only [map_sub, e, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow,
        Derivation.map_natCast, Derivation.map_one_eq_zero, derivation_of_isAlgebraic _ hx, smul_eq_mul,
        nsmul_eq_mul, Nat.add_sub_cancel, logDerivative]
      field_simp
      ring
  obtain ⟨n, hn⟩ := D.exists_pow_mul_mem_nonunits (sub_mem (one_mem _) hf) (by simpa using neg_mem hv)
    (mul_mem hxY (div_mem (D.derivation_mem_cover hf) hf))
  obtain ⟨h, hh, e⟩ := key n
  exact ⟨h, hh, by rwa [e, one_sub_mul, sub_sub_cancel]⟩

end ResidueDisc

end MainClauses.AnabelianReciprocity.PadicSection.Forms
