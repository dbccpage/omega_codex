import Gln.GaussianModel.ArthurParameters.Ramified.Tempered.WallsPanels

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace ArthurParameters.Ramified.Tempered
open Change NumberField Matrix Filter Topology Cartan IsDedekindDomain.HeightOneSpectrum
open Chevalley (char Disc InCell)
open KatoIdentity (root value)
open GaussianFoundations.Ideles (Place)
open scoped InnerProductSpace ComplexConjugate Pointwise MatrixGroups
variable {ι n E H H' : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} [Field E] [NumberField E] {v : Place E}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
local notation "K" => adicCompletion E v
local notation "O" => adicCompletionIntegers E v
open MeasureTheory
open scoped ENNReal
variable {A B X Y : Type} [Group A] [Group B] [MeasurableSpace X] [MeasurableSpace Y] [MulAction A X] [MulAction B Y] [MeasurableConstSMul A X] [MeasurableConstSMul B Y]
  {m : Measure X} {μ : Measure Y} [SMulInvariantMeasure A X m] [SMulInvariantMeasure B Y μ] {f : Lp ℂ 2 m} {φ : X → ℂ}
attribute [local irreducible] IwahoriSubgroup₂ loc affineWeylLift

theorem coe_regular' (e : f =ᵐ[m] φ) (g : A) : regular A m g f =ᵐ[m] fun x => φ (g⁻¹ • x) :=
  (coe_regular g f).trans ((measurePreserving_smul g⁻¹ m).quasiMeasurePreserving.ae e)

theorem around_eq_zero (e : f =ᵐ[m] φ) (j : G.points K →* A) (s) :
    around ((regular A m).comp j) s f = 0 ↔ ∀ᵐ x ∂m, ∑ o, φ ((j (side G v s o))⁻¹ • x) = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero, around_apply]; refine eventually_congr ?_
  filter_upwards [Lp.coeFn_finsetSum .univ fun o => regular A m (j (side G v s o)) f, ae_all_iff.2 fun o => coe_regular' e (j (side G v s o))] with x a b
  simp only [MonoidHom.comp_apply, a, Finset.sum_apply, b, Pi.zero_apply]

theorem lintegral_sq (e : f =ᵐ[m] φ) (meas : Measurable φ) : ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂m = .ofReal (‖f‖ ^ 2) := by
  rw [← Spectrum.eLpNorm_sq _ meas, ← eLpNorm_congr_ae e, ← Lp.enorm_def]; simp

theorem fibre_le (e : f =ᵐ[m] φ) (meas : Measurable φ) (g : A) {z : ℂ} (one : ‖z‖ = 1) {b : ℝ} (pos : 0 ≤ b) :
    ∫⁻ x, ‖φ x + z * φ (g⁻¹ • x)‖ₑ ^ 2 ∂m ≤ .ofReal (2 + 2 * b) * ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂m ↔ (z * ⟪f, regular A m g f⟫_ℂ).re ≤ b * ‖f‖ ^ 2 := by
  rw [lintegral_sq e meas, lintegral_sq (f := f + z • regular A m g f) ((Lp.coeFn_add ..).trans (e.add ((Lp.coeFn_smul ..).trans ((coe_regular' e g).const_smul z))))
    (φ := fun x => φ x + z * φ (g⁻¹ • x)) (by fun_prop), ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), @norm_add_sq ℂ,
    norm_smul, one, LinearIsometryEquiv.norm_map, inner_smul_right, RCLike.re_to_complex]
  constructor <;> intro <;> linarith

theorem decays_of_fibres [SFinite m] {j : G.points K →* A} (meas : Measurable fun p : X × G.points K => (j p.2)⁻¹ • p.1) {c : ℝ} {N} (pos : 0 ≤ c)
    (h : ∀ F F' : X → ℝ≥0∞, Measurable F → Measurable F' → ∫⁻ x, F x ∂m < ∫⁻ x, F' x ∂m → ∃ (e : Y → X) (i : G.points K →* B), Measurable e ∧
      (∀ s y, e (i s • y) = j s • e y) ∧ Decays ((regular B μ).comp i) c N ∧ ∫⁻ y, F (e y) ∂μ < ∫⁻ y, F' (e y) ∂μ) :
    Decays ((regular A m).comp j) c N := fun f st x => by
  have big : 0 < √v.asIdeal.absNorm ^ (G.pos (disc v) x).length := by have := Spectrum.absNorm_ne_zero v; positivity
  obtain ⟨b, nonneg, iff⟩ : ∃ b ≥ 0, ∀ r s : ℝ, √v.asIdeal.absNorm ^ (G.pos (disc v) x).length * r ≤ c * (1 + (G.pos (disc v) x).length) ^ N * s ↔ r ≤ b * s :=
    ⟨c * (1 + (G.pos (disc v) x).length) ^ N / _, div_nonneg (by positivity) big.le, fun r s => by rw [div_mul_eq_mul_div, le_div_iff₀' big]⟩
  obtain ⟨fix, zero⟩ := isSteinberg_iff.1 st
  have := KatoIdentity.finitary_of_compact (IwahoriSubgroup₂ G v) (IwahoriSubgroup₂ G v) isCompact_iwahoriSubgroup le_rfl isOpen_iwahoriSubgroup
  obtain ⟨φ, mφ, eq, inv⟩ := KatoIdentity.exists_invariant j (IwahoriSubgroup₂ G v) isCompact_iwahoriSubgroup meas fix
  obtain ⟨z, one, abs⟩ := Complex.exists_norm_eq_mul_self ⟪f, regular A m (j x) f⟫_ℂ
  let bad (ω) := ∑ i, ‖∑ o, φ ((j (side G v (.inl i) o))⁻¹ • ω)‖ₑ
  have mb : Measurable bad := Finset.measurable_sum _ fun i _ => (Finset.measurable_sum _ fun o _ => mφ.comp (measurable_const_smul _)).enorm
  have good {ω} : bad ω = 0 ↔ ∀ i, ∑ o, φ ((j (side G v (.inl i) o))⁻¹ • ω) = 0 := by simp only [bad, Finset.sum_eq_zero_iff, enorm_eq_zero, Finset.mem_univ, true_imp_iff]
  clear_value bad
  rw [iff]; by_contra out
  obtain ⟨e, i, me, equi, decay, lt⟩ := h (fun ω => .ofReal (2 + 2 * b) * ‖φ ω‖ₑ ^ 2 + ⊤ * bad ω) (fun ω => ‖φ ω + z * φ ((j x)⁻¹ • ω)‖ₑ ^ 2) (by fun_prop) (by fun_prop) <| by
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ mb, lintegral_const_mul _ (by fun_prop),
      lintegral_eq_zero_of_ae_eq_zero (f := bad) ((ae_all_iff.2 fun i => (around_eq_zero eq j _).1 (zero i)).mono fun _ => good.2), mul_zero, add_zero, ← not_le,
      fibre_le eq mφ _ one nonneg, ← abs]
    exact out
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)] at lt
  obtain ⟨p, q⟩ := ENNReal.add_ne_top.1 lt.ne_top
  have l2 : MemLp (φ ∘ e) 2 μ := by
    have := ENNReal.lt_top_of_mul_ne_top_right p (by simp; positivity)
    rw [← Spectrum.eLpNorm_sq _ (by fun_prop)] at this
    exact memLp_iff.2 (by simpa using! this)
  have equi (s y) : e ((i s)⁻¹ • y) = (j s)⁻¹ • e y := by simp only [← map_inv, equi]
  obtain ⟨f', eq'⟩ : ∃ f' : Lp ℂ 2 μ, f' =ᵐ[μ] φ ∘ e := ⟨_, l2.coeFn_toLp⟩
  have st : IsSteinberg ((regular B μ).comp i) f' := by
    refine isSteinberg_iff.2 ⟨fun k m => Lp.ext ((coe_regular' eq' (i k)).trans (eq'.mono fun y h => ?_)), fun s => (around_eq_zero eq' i _).2 <|
      ((lintegral_eq_zero_iff (mb.comp me)).1 (by_contra fun ne => q (ENNReal.top_mul ne))).mono fun y h => ?_⟩
    · simpa only [h, Function.comp_apply, equi, map_inv] using inv _ (inv_mem m) (e y)
    · simpa only [Function.comp_apply, equi] using good.1 h s
  have := (iff _ _).1 (decay f' st x)
  rw [MonoidHom.comp_apply] at this
  refine lt.not_ge (le_add_right ?_)
  simpa only [Function.comp_apply, equi] using (fibre_le eq' (mφ.comp me) (i x) one nonneg).2 ((Complex.re_le_norm _).trans (by rwa [norm_mul, one, one_mul]))

end ArthurParameters.Ramified.Tempered
