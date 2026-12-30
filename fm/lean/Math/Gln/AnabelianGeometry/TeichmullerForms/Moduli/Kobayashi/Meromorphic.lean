import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Kobayashi.Discs
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Series

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi
open Filter Topology Metric

def laurentSeries : discFunctions →+* LaurentSeries ℂ := (HahnSeries.ofPowerSeries ℤ ℂ).comp taylorSeries

def DiscField : Type := Subfield.closure (laurentSeries.range : Set (LaurentSeries ℂ))

namespace DiscField

instance instField : Field DiscField := inferInstanceAs (Field (Subfield.closure _))

def series : DiscField →+* LaurentSeries ℂ := Subfield.subtype _

def of : discFunctions →+* DiscField :=
  laurentSeries.codRestrict (Subfield.closure (laurentSeries.range : Set (LaurentSeries ℂ)))
    fun f => Subfield.subset_closure ⟨f, rfl⟩

def const : ℂ →+* DiscField := of.comp (algebraMap ℂ _)

theorem series_of (f : discFunctions) : series (of f) = (taylorSeries f : PowerSeries ℂ) := rfl

theorem series_const (c : ℂ) : series (const c) = HahnSeries.C c := by simp [const, series_of]

theorem of_eq_iff {f g : discFunctions} : of f = of g ↔ Set.EqOn f.1 g.1 (ball 0 1) := by
  rw [← series.injective.eq_iff, series_of, series_of, HahnSeries.ofPowerSeries_injective.eq_iff,
    taylorSeries_eq_iff]

theorem exists_mul_eq (a : DiscField) : ∃ p q, of q ≠ 0 ∧ a * of q = of p := by
  have := Subfield.mem_closure_iff.1 a.2
  rw [Subring.closure_eq] at this
  obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, h⟩ := this
  obtain rfl : of p / of q = a := series.injective ((map_div₀ _ _ _).trans h)
  by_cases hq : of q = 0
  · exact ⟨0, 1, by simp [hq]⟩
  · exact ⟨p, q, by simp [hq]⟩

theorem exists_ringHom {F : Type} [Field F] [Algebra Qbar F] {ι : Qbar →+* ℂ} {φ : Arc F ι} (hφ : φ.IsDisc) :
    ∃ ψ : F →+* DiscField, ∀ f, series (ψ f) = φ.1 f := by
  refine ⟨φ.1.codRestrict (Subfield.closure (laurentSeries.range : Set (LaurentSeries ℂ))) fun f => ?_,
    fun _ => rfl⟩
  obtain ⟨a, b, ha, hb, h0, h⟩ := hφ f
  obtain ⟨p, rfl⟩ := convergesOnDisc_iff.1 ha
  obtain ⟨q, rfl⟩ := convergesOnDisc_iff.1 hb
  rw [eq_div_of_mul_eq ((map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 h0) h]
  exact div_mem (of p).2 (of q).2

theorem derivative_series_of (f : discFunctions) :
    LaurentSeries.derivative ℂ (series (of f)) = series (of (discDeriv f)) := by
  rw [series_of, series_of, derivative_coe, derivative_taylorSeries]

theorem exists_derivative : ∃ D : DiscField →+ DiscField,
    ∀ a, series (D a) = LaurentSeries.derivative ℂ (series a) := by
  have (a : DiscField) : ∃ b, series b = LaurentSeries.derivative ℂ (series a) := by
    obtain ⟨p, q, hq, h⟩ := a.exists_mul_eq
    refine ⟨(of (discDeriv p) - a * of (discDeriv q)) / of q, ?_⟩
    rw [map_div₀, div_eq_iff (by simpa), map_sub, map_mul, ← derivative_series_of, ← derivative_series_of, ← h,
      map_mul, Rigidity.laurent_derivative_mul, add_sub_cancel_right]
  choose D hD using this
  exact ⟨.mk' D fun a b => series.injective (by simp only [hD, map_add]), hD⟩

def derivative : DiscField →+ DiscField := exists_derivative.choose

theorem series_derivative (a : DiscField) : series (derivative a) = LaurentSeries.derivative ℂ (series a) :=
  exists_derivative.choose_spec a

theorem derivative_mul (a b : DiscField) : derivative (a * b) = derivative a * b + a * derivative b :=
  series.injective (by simp only [series_derivative, map_add, map_mul, Rigidity.laurent_derivative_mul])

theorem derivative_of (f : discFunctions) : derivative (of f) = of (discDeriv f) :=
  series.injective (by rw [series_derivative, derivative_series_of])

theorem derivative_const (c : ℂ) : derivative (const c) = 0 :=
  (derivative_of _).trans ((of_eq_iff.2 fun z _ => deriv_const z c).trans of.map_zero)

def HasValue (a : DiscField) (z c : ℂ) : Prop :=
  z ∈ ball 0 1 ∧ ∃ p q : discFunctions, q.1 z ≠ 0 ∧ a * of q = of p ∧ c * q.1 z = p.1 z

def value (a : DiscField) (z : ℂ) : ℂ := Classical.epsilon (a.HasValue z)

variable {a b : DiscField} {z c d : ℂ}

theorem hasValue_const (hz : z ∈ ball 0 1) (c : ℂ) : (const c).HasValue z c :=
  ⟨hz, algebraMap ℂ _ c, 1, by simp [const]⟩

theorem hasValue_zero (hz : z ∈ ball 0 1) : HasValue 0 z 0 := by simpa using hasValue_const hz 0

theorem hasValue_one (hz : z ∈ ball 0 1) : HasValue 1 z 1 := by simpa using hasValue_const hz 1

namespace HasValue

theorem unique (h : a.HasValue z c) (h' : a.HasValue z d) : c = d := by
  obtain ⟨hz, p, q, hq, h, e⟩ := h
  obtain ⟨-, p', q', hq', h', e'⟩ := h'
  have : p.1 z * q'.1 z = p'.1 z * q.1 z := of_eq_iff (f := p * q') (g := p' * q).1 (by simp [← h, ← h']; ring) hz
  grind

theorem value_eq (h : a.HasValue z c) : a.value z = c := (Classical.epsilon_spec ⟨c, h⟩).unique h

theorem mul (h : a.HasValue z c) (h' : b.HasValue z d) : (a * b).HasValue z (c * d) := by
  obtain ⟨hz, p, q, hq, h, e⟩ := h
  obtain ⟨-, p', q', hq', h', e'⟩ := h'
  exact ⟨hz, p * p', q * q', mul_ne_zero hq hq', by simp [← h, ← h']; ring, by simp [← e, ← e']; ring⟩

theorem add (h : a.HasValue z c) (h' : b.HasValue z d) : (a + b).HasValue z (c + d) := by
  obtain ⟨hz, p, q, hq, h, e⟩ := h
  obtain ⟨-, p', q', hq', h', e'⟩ := h'
  exact ⟨hz, p * q' + p' * q, q * q', mul_ne_zero hq hq', by simp [← h, ← h']; ring, by simp [← e, ← e']; ring⟩

theorem neg (h : a.HasValue z c) : (-a).HasValue z (-c) := by simpa using h.mul (hasValue_const h.1 (-1))

theorem pow (h : a.HasValue z c) (m : ℕ) : (a ^ m).HasValue z (c ^ m) := by
  induction m with
  | zero => simpa using hasValue_one h.1
  | succ m ih => simpa [pow_succ] using ih.mul h

theorem sum (hz : z ∈ ball 0 1) {J : Type} {s : Finset J} {a : J → DiscField} {c : J → ℂ}
    (h : ∀ j ∈ s, (a j).HasValue z (c j)) : (∑ j ∈ s, a j).HasValue z (∑ j ∈ s, c j) := by
  induction s using Finset.cons_induction with
  | empty => exact hasValue_zero hz
  | cons j s _ ih => simpa using (h j (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem ne_zero (h : a.HasValue z c) (hc : c ≠ 0) : a ≠ 0 := fun e => hc (h.unique (e ▸ hasValue_zero h.1))

theorem inv (h : a.HasValue z c) (hc : c ≠ 0) : a⁻¹.HasValue z c⁻¹ := by
  have ha := h.ne_zero hc
  obtain ⟨hz, p, q, hq, h, e⟩ := h
  exact ⟨hz, q, p, by simp [← h, ← e, hq, hc, ha]⟩

theorem hasDerivAt (h : a.HasValue z c) : ∃ d, (derivative a).HasValue z d ∧ HasDerivAt a.value d z := by
  obtain ⟨hz, p, q, hq, h, -⟩ := h
  refine ⟨_, ⟨hz, discDeriv p * q - p * discDeriv q, q ^ 2, pow_ne_zero 2 hq, ?_, ?_⟩,
    ((p.2 z hz).differentiableAt.hasDerivAt.div (q.2 z hz).differentiableAt.hasDerivAt hq).congr_of_eventuallyEq ?_⟩
  · simp [← derivative_of, ← h, derivative_mul]; ring
  · simp [hq, discDeriv]
  · filter_upwards [isOpen_ball.mem_nhds hz, (q.2 z hz).continuousAt.eventually_ne hq] with w hw hq
    exact value_eq ⟨hw, p, q, hq, h, by simp [hq]⟩

theorem differentiableAt (h : a.HasValue z c) : DifferentiableAt ℂ a.value z :=
  h.hasDerivAt.choose_spec.2.differentiableAt

theorem coeff_zero (h : a.HasValue 0 c) : (series a).coeff 0 = c := by
  obtain ⟨-, p, q, hq, h, e⟩ := h
  have h0 (f : discFunctions) : (taylorSeries f).constantCoeff = f.1 0 := by simpa using coeff_taylorSeries f 0
  have : series a = (taylorSeries p * (taylorSeries q)⁻¹ : PowerSeries ℂ) := by
    rw [map_mul, ← series_of, ← h, map_mul, series_of, mul_assoc, ← map_mul,
      PowerSeries.mul_inv_cancel _ (by rwa [h0]), map_one, mul_one]
  rw [this, PowerSeries.coeff_coe]
  simp [h0, ← e, hq]

end HasValue

theorem hasValue_or_inv (a : DiscField) (hz : z ∈ ball 0 1) :
    (∃ c, a.HasValue z c) ∨ a ≠ 0 ∧ a⁻¹.HasValue z 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact .inl ⟨0, hasValue_zero hz⟩
  obtain ⟨p, q, hq, h⟩ := a.exists_mul_eq
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (show analyticOrderAt q.1 z ≠ ⊤ from fun e => hq <|
    (of_eq_iff.2 ((analyticOnNhd q).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected hz (analyticOrderAt_eq_top.1 e))).trans of.map_zero)
  let u : discFunctions := ⟨(· - z), fun _ _ => by fun_prop⟩
  have hu (f : discFunctions) (hf : f.1 z = 0) : ∃ g, f = g * u :=
    ⟨⟨dslope f.1 z, ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hz)).2
      (analyticOnNhd f).differentiableOn).analyticOnNhd isOpen_ball⟩, by
        ext w; simpa [hf, u, mul_comm] using (sub_smul_dslope f.1 z w).symm⟩
  induction m using Nat.strong_induction_on generalizing p q with | _ m ih =>
  rcases ne_or_eq (q.1 z) 0 with hq0 | hq0
  · exact .inl ⟨_, hz, p, q, hq0, h, div_mul_cancel₀ _ hq0⟩
  rcases ne_or_eq (p.1 z) 0 with hp0 | hp0
  · exact .inr ⟨ha, hz, q, p, hp0, by simp [← h, ha], by simp [hq0]⟩
  obtain ⟨p, rfl⟩ := hu p hp0
  obtain ⟨q, rfl⟩ := hu q hq0
  simp only [map_mul, mul_ne_zero_iff, ← mul_assoc] at h hq
  rw [Subalgebra.coe_mul, analyticOrderAt_mul (q.2 z hz) (u.2 z hz),
    show analyticOrderAt u.1 z = 1 by simp [u]] at hm
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (show analyticOrderAt q.1 z ≠ ⊤ from fun e => by simp [e] at hm)
  exact ih k (by rw [← hk] at hm; norm_cast at hm; omega) p q hq.1 (mul_right_cancel₀ hq.2 h) hk

theorem exists_hasValue_of_root (hz : z ∈ ball 0 1) {m : ℕ} {b : Fin m → DiscField} {d : Fin m → ℂ}
    (hb : ∀ k, (b k).HasValue z (d k)) (h : a ^ m = ∑ k, b k * a ^ k.1) :
    ∃ c, a.HasValue z c ∧ c ^ m = ∑ k, d k * c ^ k.1 := by
  obtain ⟨c, hc⟩ | ⟨ha, hc⟩ := a.hasValue_or_inv hz
  · exact ⟨c, hc, (hc.pow m).unique (h ▸ .sum hz fun k _ => (hb k).mul (hc.pow _))⟩
  have e : ∑ k, b k * a⁻¹ ^ (m - k.1) = 1 := by
    simp_rw [inv_pow_sub₀ ha (Fin.is_lt _).le, mul_left_comm (b _), ← Finset.mul_sum, ← h]
    simp [ha]
  have := HasValue.sum (s := .univ) hz fun k _ => (hb k).mul (hc.pow (m - k.1))
  rw [e] at this
  replace := this.unique (hasValue_one hz)
  simp [zero_pow (Nat.sub_ne_zero_of_lt (Fin.is_lt _))] at this

end DiscField

end MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi
