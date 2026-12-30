import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity

noncomputable section

namespace PadicSections
namespace G
namespace PadicUnitBallNorm

open KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime]

def padicClosedUnitBall (p : ℕ) [Fact p.Prime] : Subring (PadicAlgCl p) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

theorem wf_le {k : Type} [Field k] (om : TeichmullerMapData k p) (Q : ℕ) : TeichmullerWittSubring k om Q ≤ padicClosedUnitBall p := by
  unfold TeichmullerWittSubring
  rw [Subring.closure_le]
  rintro x (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩)
  · show ‖algebraMap ℚ_[p] (PadicAlgCl p) (y : ℚ_[p])‖ ≤ 1
    rw [norm_algebraMap']
    exact PadicInt.norm_le_one y
  · show ‖om.om y‖ ≤ 1
    by_cases h0 : y = 0
    · simp [h0, om.zero]
    · obtain ⟨n, hn, hr⟩ := om.root y h0
      have h1 : ‖om.om y‖ ^ (p ^ n - 1) = 1 := by rw [← norm_pow, hr, norm_one]
      have hpn : p ^ n - 1 ≠ 0 := by
        have := Nat.one_lt_pow (by omega : n ≠ 0) (Fact.out : p.Prime).one_lt
        omega
      exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hpn).1 h1)

variable {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p} {W0 : Subring (PadicAlgCl p)}

theorem w0_le (hW : WRing X om W0) (x : W0) : ‖(x : PadicAlgCl p)‖ ≤ 1 :=
  wf_le om _ (hW.1 x.2)

theorem unit_norm (hW : WRing X om W0) (x : W0) (hx : IsUnit x) : ‖(x : PadicAlgCl p)‖ = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have h1 := w0_le hW (u : W0)
  have h2 := w0_le hW ((u⁻¹ : W0ˣ) : W0)
  have h3 : ‖((u : W0) : PadicAlgCl p)‖ * ‖(((u⁻¹ : W0ˣ) : W0) : PadicAlgCl p)‖ = 1 := by
    rw [← norm_mul, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, norm_one]
  have h4 := norm_nonneg ((u : W0) : PadicAlgCl p)
  have h5 := norm_nonneg (((u⁻¹ : W0ˣ) : W0) : PadicAlgCl p)
  nlinarith

theorem mk_norm (hW : WRing X om W0) (a b : W0) (k : ℕ)
    (h : Ideal.Quotient.mk (Ideal.span {(p : W0) ^ k}) a = Ideal.Quotient.mk _ b) :
    ‖(a : PadicAlgCl p) - b‖ ≤ ‖(p : PadicAlgCl p) ^ k‖ := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨c, hc⟩ := h
  have h2 : (a : PadicAlgCl p) - b = (c : PadicAlgCl p) * (p : PadicAlgCl p) ^ k := by
    have := congrArg (fun z : W0 => (z : PadicAlgCl p)) hc
    push_cast at this
    rw [← this]
  rw [h2, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (w0_le hW c)

theorem isUnit_of_mk_span_pow_one_ne_zero (hW : WRing X om W0) (a : W0)
    (h : (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ 1}) a) ≠ 0) : IsUnit a := by
  rcases hW.2.2.2 a with h1 | h1
  · exact h1
  · exfalso
    apply h
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, Ideal.mem_span_singleton]
    exact h1

theorem one_ne (hW : WRing X om W0) : (1 : TruncatedWittModel.PowerQuotientRing W0 (p : W0) 1) ≠ 0 := by
  intro h
  have h' : (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ 1}) (1 : W0)) = 0 := by
    rw [map_one]; exact h
  rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, Ideal.mem_span_singleton] at h'
  exact hW.2.2.1 (isUnit_of_dvd_one h')

theorem norm_prime_padicAlgCl_eq_padic : ‖(p : PadicAlgCl p)‖ = ‖(p : ℚ_[p])‖ := by
  rw [← norm_algebraMap' (PadicAlgCl p) (p : ℚ_[p]), map_natCast]

theorem norm_prime_padicAlgCl_pos : 0 < ‖(p : PadicAlgCl p)‖ := by
  rw [norm_prime_padicAlgCl_eq_padic, norm_pos_iff]
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem norm_prime_padicAlgCl_lt_one₅ : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [norm_prime_padicAlgCl_eq_padic]
  exact Padic.norm_p_lt_one

theorem nat_le (r : ℕ) : ‖(r : PadicAlgCl p)‖ ≤ 1 :=
  (isUltrametricDist_iff_forall_norm_natCast_le_one.mp inferInstance) r

theorem p_dvd_q (hX : SrcAx p X) : p ∣ qq X := by
  obtain ⟨hfin, hch, -⟩ := hX
  letI := Fintype.ofFinite X.k
  rw [qq, Nat.card_eq_fintype_card, ← CharP.cast_eq_zero_iff X.k p]
  exact Nat.cast_card_eq_zero X.k

theorem norm_base_pow_lt_norm_prime_pow (hX : SrcAx p X) (n m : ℕ) (hmn : m < n) :
    ‖((qq X ^ n : ℕ) : PadicAlgCl p)‖ < ‖(p : PadicAlgCl p) ^ m‖ := by
  obtain ⟨r, hr⟩ := p_dvd_q hX
  rw [hr]
  push_cast
  rw [norm_pow, norm_mul, norm_pow]
  calc (‖(p : PadicAlgCl p)‖ * ‖(r : PadicAlgCl p)‖) ^ n ≤ ‖(p : PadicAlgCl p)‖ ^ n :=
        pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) (nat_le r)) n
    _ < ‖(p : PadicAlgCl p)‖ ^ m := pow_lt_pow_right_of_lt_one₀ norm_prime_padicAlgCl_pos norm_prime_padicAlgCl_lt_one₅ hmn

end PadicUnitBallNorm
end G
end PadicSections
