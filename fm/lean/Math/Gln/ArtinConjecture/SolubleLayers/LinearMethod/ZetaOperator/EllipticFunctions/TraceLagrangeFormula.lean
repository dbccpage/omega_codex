import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.HondaDisc
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.Polynomials
noncomputable section
open Filter Topology PowerSeries
namespace ArtinSoluble.L.Op.EllipticFunctions.Tr
open C.Rec Loc

section
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (D : Derivation K A A) (φ : A →ₐ[K] K) {t : A}

def sd (W : A) : Derivation K A A := W • D
@[simp] theorem sd_apply (W F : A) : sd D W F = W * D F := rfl
def J (r : ℕ) : A →ₗ[K] K := φ.toLinearMap ∘ₗ (D.toLinearMap ^ r)
theorem J_zero (F : A) : J D φ 0 F = φ F := rfl
theorem J_succ (r : ℕ) (F : A) : J D φ (r + 1) F = J D φ r (D F) := rfl

variable {φ} (t0 : φ t = 0)
include t0

theorem J_pow (r : ℕ) (F : A) : J D φ r (t ^ r * F) = r.factorial * φ (D t) ^ r * φ F := by
  induction r generalizing F with
  | zero => simp [J_zero]
  | succ r ih =>
    rw [J_succ, show D (t ^ (r + 1) * F) = t ^ r * (t * D F + (r + 1) * D t * F) by simp; ring, ih]
    simp [t0, Nat.factorial_succ]; ring

variable {D} (t1 : D t = 1)
include t1

theorem J_mul (r : ℕ) (F : A) : J D φ (r + 1) (t * F) = (r + 1) * J D φ r F := by
  induction r generalizing F with
  | zero => simp [J_succ, J_zero, t0, t1]
  | succ r ih =>
    rw [J_succ, D.leibniz, t1, smul_eq_mul, smul_eq_mul, mul_one, map_add, ih, J_succ]
    push_cast; ring

theorem J_taylor (r : ℕ) {w : ℕ → A} {a : ℕ → K} (h : ∀ r, w r = algebraMap K A (a r) + t * w (r + 1)) :
    J D φ r (w 0) = r.factorial * a r := by
  induction r generalizing w a with
  | zero => rw [h]; simp [J_zero, t0]
  | succ r ih =>
    rw [h, map_add, J_mul t0 t1, ih (w := fun r => w (r + 1)) fun r => h _]
    simp [J_succ, Nat.factorial_succ, mul_assoc]

theorem J_res (div : ∀ F : A, ∃ (c : K) (G : A), F = c • 1 + t * G) {R : ℕ → A →ₗ[K] K} (R0 : ∀ F, R 0 F = 0)
    (R1 : ∀ r F, R (r + 1) (t * F) = R r F) {w : ℕ → A} (h : ∀ r, w r = algebraMap K A (R (r + 1) 1) + t * w (r + 1)) (r : ℕ) (F : A) :
    J D φ r (F * w 0) = r.factorial * R (r + 1) F := by
  induction r using Nat.strong_induction_on generalizing F with | _ r ih
  obtain ⟨c, G, rfl⟩ := div F
  rw [add_mul, map_add, map_add, smul_one_mul, map_smul, map_smul, J_taylor t0 t1 r h, R1, mul_assoc]
  cases r with
  | zero => simp [J_zero, t0, R0]
  | succ r => rw [J_mul t0 t1, ih r r.lt_succ_self]; simp [Nat.factorial_succ]; ring

theorem lagrange {U W : A} (e : W * D (t * U) = 1) (r : ℕ) (G : A) : J (sd D W) φ r (G * U ^ (r + 1)) = J D φ r (G * D (t * U)) := by
  induction r generalizing G with
  | zero => simp [J_zero, t0, t1]
  | succ r ih =>
    rw [J_succ, show (sd D W) (G * U ^ (r + 1 + 1)) = (D (G * U) + (r + 1) • (G * D U)) * W * U ^ (r + 1) by simp; ring,
      ih, mul_assoc, e, mul_one, show G * D (t * U) = G * U + t * (G * D U) by simp [t1]; ring, map_add, map_add,
      J_mul t0 t1, J_succ, map_nsmul]
    simp

theorem change {U W h : A} (e : W * D (t * U) = 1) {r : ℕ} {S : A →ₗ[K] K} (S0 : ∀ F, S (F * t ^ (r + 1)) = 0)
    (S1 : ∀ F, S (F * U ^ (r + 1)) = J D φ r (F * (h * D (t * U)))) (g : A) : S g = J (sd D W) φ r (g * h) := by
  obtain ⟨a, b, k⟩ : IsCoprime (t ^ (r + 1)) (U ^ (r + 1)) := .pow ⟨W * D U, W, by rw [← e]; simp [t1]; ring⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b, a * t ^ (r + 1) + b * U ^ (r + 1) = g := ⟨g * a, g * b, by linear_combination g * k⟩
  rw [show (a * t ^ (r + 1) + b * U ^ (r + 1)) * h = t ^ r * (t * a * h) + b * h * U ^ (r + 1) by ring, map_add, map_add,
    S0, S1, J_pow _ t0, lagrange t0 t1 e]
  simp [t0, mul_assoc]

end

variable {p : ℕ} [hp : Fact p.Prime] {c : ℂ_[p]} {g : ℂ_[p]⟦X⟧} {B : ℝ}

theorem le_C (c : ℂ_[p]) : SeriesBoundedBy (.C c) ‖c‖ := fun n => by rw [coeff_C]; split_ifs <;> simp

variable (p) in
def cv : Subalgebra ℂ_[p] ℂ_[p]⟦X⟧ where
  carrier := {g | Conv g}
  add_mem' := Conv.add
  mul_mem' := Conv.mul
  algebraMap_mem' c := (le_C c).conv

def at' (h : ‖c‖ < 1) : cv p →ₐ[ℂ_[p]] ℂ_[p] where
  toFun g := ev g.1 c
  map_one' := by simp [ev]
  map_zero' := by simp [ev]
  map_add' f g := ev_add f.2 g.2 h
  map_mul' f g := ev_mul f.2 g.2 h
  commutes' a := by simp [ev, coeff_C]

variable (p) in
def dd : Derivation ℂ_[p] (cv p) (cv p) :=
  .mk' ⟨⟨fun g => ⟨CompatibilityTheory.PowerSeries.derivative ℂ_[p] g.1, conv_derivative.2 g.2⟩, fun _ _ => Subtype.ext (by simp)⟩, fun _ _ => Subtype.ext (by simp)⟩
    fun _ _ => Subtype.ext (by simp)

@[simp] theorem coe_dd_eq_derivative (g : cv p) : (dd p g).1 = CompatibilityTheory.PowerSeries.derivative ℂ_[p] g.1 := rfl

def lin (c : ℂ_[p]) : cv p := ⟨X - .C c, (cv p).sub_mem (SeriesBoundedBy.conv (C := 1) fun n => by rw [coeff_X]; split_ifs <;> simp) (le_C c).conv⟩

theorem derivation_linear_eq_one (c : ℂ_[p]) : dd p (lin c) = 1 := Subtype.ext (by simp [lin])
theorem at_lin {x : ℂ_[p]} (h : ‖x‖ < 1) (c : ℂ_[p]) : at' h (lin c) = x - c := by
  rw [show lin c = lin 0 - algebraMap _ _ c from Subtype.ext (by simp [lin]), map_sub, AlgHom.commutes]
  simp [at', lin, ev, coeff_X]
theorem at_self (h : ‖c‖ < 1) : at' h (lin c) = 0 := by rw [at_lin, sub_self]

theorem eq_of_rec {a : ℕ → ℂ_[p]} (h : ∀ k, a k = coeff k g + c * a (k + 1)) : g = .C (a 0) + (X - .C c) * .mk fun k => a (k + 1) := by
  ext (_ | k)
  · rw [h 0]; simp
  · simp [sub_mul, coeff_C, h (k + 1)]

theorem div (h : ‖c‖ < 1) (F : cv p) : ∃ (a : ℂ_[p]) (G : cv p), F = a • 1 + lin c * G := by
  have null {R : ℝ} (h0 : ‖c‖ < R) (k n : ℕ) : ‖coeff (n + k) F.1 * c ^ n‖ ≤ ‖coeff (n + k) F.1‖ * R ^ (n + k) / R ^ k := by
    have := (norm_nonneg c).trans_lt h0
    rw [norm_mul, norm_pow, pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]; gcongr
  have S (k) : Summable fun n => coeff (n + k) F.1 * c ^ n := by
    obtain ⟨R, h0, h1⟩ := exists_between h
    exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (null h0 k) (by
      simpa [Nat.cofinite_eq_atTop] using ((F.2 R ((norm_nonneg c).trans h0.le) h1).comp (tendsto_add_atTop_nat k)).div_const (R ^ k)))
  let a (k) := ∑' n, coeff (n + k) F.1 * c ^ n
  refine ⟨a 0, ⟨.mk fun k => a (k + 1), fun r r0 r1 => ?_⟩, Subtype.ext ?_⟩
  · obtain ⟨R, h0, h1⟩ := exists_between (max_lt h r1)
    rw [max_lt_iff] at h0
    have R0 := r0.trans_lt h0.2
    refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
    filter_upwards [eventually_forall_ge_atTop.2 ((F.2 R R0.le h1).eventually_le_const (mul_pos hε R0))] with k hk
    have : ‖a (k + 1)‖ ≤ ε * R / R ^ (k + 1) := IsUltrametricDist.norm_tsum_le_of_forall_le fun n => by
      grw [null h0.1, hk _ (by omega)]
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (by positivity), coeff_mk]
    grw [this, h0.2.le]
    exact le_of_eq (by field_simp; ring)
  · refine (eq_of_rec (a := a) (c := c) fun k => ?_).trans (by simp [lin, smul_eq_C_mul])
    simp only [a]
    rw [(S k).tsum_eq_zero_add, ← tsum_mul_left]
    exact congrArg₂ _ (by simp) (tsum_congr fun n => by ring_nf)

theorem coeff_hondaLog (i : ℕ) : coeff (p ^ (2 * i)) (HondaQuasiLog₂ p 0) = ((p : ℂ_[p]) ^ i)⁻¹ := by
  have h : ∃ j : ℕ, p ^ (2 * i) = p ^ (0 + 2 * j) := ⟨i, by simp⟩
  have := Nat.pow_right_injective hp.out.two_le h.choose_spec
  rw [HondaQuasiLog₂, coeff_mk, dif_pos h, show h.choose = i by omega]

theorem dLg_zero : constantCoeff (CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]; simpa using coeff_hondaLog (p := p) 0
theorem dLg_le : SeriesBoundedBy (CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0)) 1 := derivative_hondaLog_bound 0
theorem inv_le : SeriesBoundedBy (CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0))⁻¹ 1 := dLg_le.inv (by rw [dLg_zero, norm_one])
theorem inv_dLg : (CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0))⁻¹ * CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0) = 1 :=
  PowerSeries.inv_mul_cancel _ (by rw [dLg_zero]; exact one_ne_zero)

theorem tendsto_p : Tendsto (fun n : ℕ => (p : ℂ_[p]) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one Ser.norm_p_lt

theorem dLg_null : Tendsto (fun k => coeff k (CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0))) atTop (𝓝 0) := fun U hU => by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_p.eventually_mem hU)
  refine (eventually_ge_atTop (p ^ (2 * N))).mono fun k hk => ?_
  show coeff k _ ∈ U
  rw [coeff_derivative]
  by_cases h : ∃ i : ℕ, k + 1 = p ^ (0 + 2 * i)
  · obtain ⟨i, e⟩ := h
    have := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 ((hk.trans k.le_succ).trans e.le)
    rw [← Nat.cast_add_one, e, zero_add, coeff_hondaLog]
    simpa [two_mul, pow_add, hp.out.ne_zero] using hN i (by omega)
  · rw [HondaQuasiLog₂, coeff_mk, dif_neg h, zero_mul]; exact mem_of_mem_nhds hU

variable (𝔈 : Curve p) (s : Bool)

def auxRingElement : cv p := ⟨𝔈.per s s • HondaQuasiLog₂ p 0, (converges_hondaLog 0).smul _⟩
def ww : cv p := ⟨(𝔈.per s s)⁻¹ • (CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0))⁻¹, inv_le.conv.smul _⟩

theorem J_der (h : ‖c‖ < 1) (r : ℕ) (g : cv p) : J (sd (dd p) (ww 𝔈 s)) (at' h) r g = ev ((der 𝔈 s)^[r] g.1) c := by
  induction r generalizing g with
  | zero => rfl
  | succ r ih =>
    have : ((sd (dd p) (ww 𝔈 s)) g).1 = der 𝔈 s g.1 := by simp [ww, der, mul_comm]
    rw [J_succ, ih, this, Function.iterate_succ_apply]

variable {𝔈 s} (p0 : 𝔈.per s s ≠ 0)
include p0

theorem ww_mul_dd_zz_eq_one : ww 𝔈 s * dd p (auxRingElement 𝔈 s) = 1 := Subtype.ext (by simp [ww, auxRingElement, inv_dLg, p0])

theorem eq_zero_of_jets (h : ‖c‖ < 1) (hg : SeriesBoundedBy g B) (H : ∀ r, ev ((der 𝔈 s)^[r] g) c = 0) : g = 0 := by
  have w0 := ((IsUnit.of_mul_eq_one _ (ww_mul_dd_zz_eq_one p0)).map (at' h)).ne_zero
  have this (r : ℕ) : ∃ F : cv p, SeriesBoundedBy F.1 B ∧ g = (lin c ^ r * F).1 := by
    induction r with
    | zero => exact ⟨⟨g, hg.conv⟩, hg, by simp⟩
    | succ r ih =>
      obtain ⟨F, hF, rfl⟩ := ih
      have := H r
      rw [← J_der 𝔈 s h, J_pow _ (at_self h)] at this
      replace : at' h F = 0 := by simpa [derivation_linear_eq_one, w0, Nat.factorial_ne_zero] using this
      obtain ⟨G, hG, e⟩ := hF.exists_div {c} (by simpa using ⟨h, this⟩)
      exact ⟨⟨G, hG.conv⟩, hG, by simp [e, lin]; ring⟩
  suffices SeriesBoundedBy g 0 from ext fun n => by simpa using this n
  refine hg.conv.le_iff.2 fun x hx => ge_of_tendsto' (zero_mul B ▸
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Ser.sub_lt' hx h)).mul_const B) fun r => ?_
  obtain ⟨F, hF, rfl⟩ := this r
  show ‖at' hx _‖ ≤ _
  rw [map_mul, map_pow, at_lin]
  exact norm_mul_le_of_le (norm_pow _ _).le (hF.conv.le_iff.1 hF x hx)

theorem const_of_jets (h : ‖c‖ < 1) (r₀ : ℕ) (hg : SeriesBoundedBy g B) (H : ∀ r ≥ r₀, ev ((der 𝔈 s)^[r] g) c = 0) : ∃ a, g = .C a := by
  induction r₀ generalizing g B with
  | zero => exact ⟨0, by simpa using eq_zero_of_jets p0 h hg fun r => H r r.zero_le⟩
  | succ r₀ ih =>
    have : SeriesBoundedBy (CompatibilityTheory.PowerSeries.derivative ℂ_[p] g) (B * 1) := fun n => by
      rw [coeff_derivative, ← Nat.cast_add_one]; exact norm_mul_le_of_le (hg _) (IsUltrametricDist.norm_natCast_le_one _ _)
    obtain ⟨a, e⟩ := ih (g := der 𝔈 s g) ((this.mul inv_le).smul _) fun r k => H (r + 1) (by omega)
    replace e : CompatibilityTheory.PowerSeries.derivative ℂ_[p] g = (𝔈.per s s * a) • CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0) := by
      rw [mul_smul, smul_eq_C_mul _ a, ← e, der, smul_mul_assoc, mul_assoc, inv_dLg]; simp [p0]
    generalize 𝔈.per s s * a = a at e
    replace e (n) (hn : n ≠ 0) : coeff n g = a * coeff n (HondaQuasiLog₂ p 0) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simpa [coeff_derivative, ← mul_assoc, Nat.cast_add_one_ne_zero] using congrArg (coeff n) e
    have : ‖a‖ ≤ B * ‖(0 : ℂ_[p])‖ := ge_of_tendsto' (tendsto_p.norm.const_mul B) fun i => by
      grw [← hg (p ^ (2 * i))]
      rw [e _ (pow_ne_zero _ hp.out.ne_zero), coeff_hondaLog]; simp [hp.out.ne_zero]
    obtain rfl : a = 0 := by simpa using this
    exact ⟨coeff 0 g, by ext (_ | n) <;> simp [e, coeff_C]⟩

end ArtinSoluble.L.Op.EllipticFunctions.Tr
