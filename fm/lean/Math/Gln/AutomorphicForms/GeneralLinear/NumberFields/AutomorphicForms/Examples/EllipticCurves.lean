import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.WeierstrassEquations
import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.GoodReduction

open WeierstrassCurve NumberField Filter RamanujanSelberg

namespace GeneralLinearForms.Examples₂
namespace EllipticCurveExamples
variable {K : Type} [Field K] [NumberField K]

theorem exists_model (E : WeierstrassCurve K) [E.IsElliptic] : ∃ W : WeierstrassCurve (𝓞 K), W.Δ ≠ 0 ∧ ∃ c : VariableChange K, W.baseChange K = c • E := by
  obtain ⟨⟨d, d0⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) ![E.a₁, E.a₂, E.a₃, E.a₄, E.a₆]
  choose b hb using h
  have u : algebraMap (𝓞 K) K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d0
  have e : (⟨b 0, d * b 1, d ^ 2 * b 2, d ^ 3 * b 3, d ^ 5 * b 4⟩ : WeierstrassCurve (𝓞 K)).baseChange K = (⟨(Units.mk0 _ u)⁻¹, 0, 0, 0⟩ : VariableChange K) • E := by
    simp only [Algebra.smul_def] at hb
    ext <;> simp only [baseChange, WeierstrassCurve.map, variableChange_def, map_mul, map_pow, hb, inv_inv, Units.val_mk0, Matrix.cons_val] <;> ring
  refine ⟨_, fun z => ?_, _, e⟩
  have := congrArg Δ e
  rw [baseChange, map_Δ, z, map_zero] at this
  exact (isUnit_Δ _).ne_zero this.symm

theorem normalise (t : ℂ) {Q : ℕ} (h : Q ≠ 0) : (two t Q).map (fun z : ℂ => z / (√(Q : ℝ) ^ 1 : ℝ)) = two (t / rt Q) 1 := by
  obtain ⟨α, β, s, p, e⟩ := exists_two t Q
  have r : rt Q * rt Q = Q := by rw [rt, ← Complex.ofReal_mul, Real.mul_self_sqrt Q.cast_nonneg, Complex.ofReal_natCast]
  have : α / rt Q * (β / rt Q) = 1 := by rw [div_mul_div_comm, r, p, div_self (Nat.cast_ne_zero.2 h)]
  rw [e, ← s, add_div, ← this, two_eq, pow_one]
  simp

theorem one_member (Y : RealIsobaricSum K) (u : Y.Unitary) (r : Y.r = 1) (n : Y.rank = 2) :
    ∃ φ : G K 2 → ℂ, RamanujanSelberg.IsCuspForm φ ∧ (∀ v a, Y.HasIsobaricSatakeParameters v a → Sat v φ a) ∧ ∀ τ l, Y.HasIsobaricInfinitesimalCharacter τ l → RamanujanSelberg.HasInfinitesimalCharacter τ φ l := by
  obtain ⟨_, f, x⟩ := Y
  obtain rfl := r
  obtain rfl : x = 0 := funext u
  obtain ⟨⟨m, p, φ, c⟩, rfl⟩ : ∃ g, f = fun _ => g := ⟨f 0, funext fun i => congrArg f (Subsingleton.elim _ _)⟩
  obtain rfl : m = 2 := by simpa [RealIsobaricSum.rank] using n
  refine ⟨φ, c, ?_, ?_⟩
  · rintro v _ ⟨b, h, rfl⟩; simpa using h 0
  · rintro τ _ ⟨b, h, rfl⟩; simpa using h 0

end EllipticCurveExamples
open EllipticCurveExamples

theorem s_ell (h15 : ∀ (K : Type) [Field K] [NumberField K], St_exp K) : St_ell := by
  rintro ⟨⟨-, -, -, R, A, P⟩, -⟩ V K _ _ E _
  obtain ⟨W, d, c⟩ := exists_model E
  obtain ⟨s, n⟩ := s_curves.places K W d
  have g : ∀ᶠ v : Pl K in cofinite, Link.CountsAt K 1 (cubic W) v (weil (GaussianFoundations.EllipticCurves.trace E v) (nm v)) := by
    refine (Ideal.finite_factors (mt Ideal.span_singleton_eq_bot.1 d)).compl_mem_cofinite |> (mem_of_superset · fun v hv => ?_)
    have hv : W.Δ ∉ v.asIdeal := mt Ideal.dvd_span_singleton.2 hv
    have := n v hv
    rw [weierstrassFrobeniusTrace, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply] at this
    rw [Set.mem_ofPred_eq, (GaussianFoundations.SlidingFunctions.Elliptic.of_model ⟨hv, c⟩).2]
    exact this
  have e : (fun v : Pl K => (weil (GaussianFoundations.EllipticCurves.trace E v) (nm v) 1).map (fun z : ℂ => z / (√(Ideal.absNorm v.asIdeal : ℝ) ^ 1 : ℝ))) = ofCurve E :=
    funext fun v => normalise _ (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
  have a := ((V.automorphic K).1 1 1 _ s).2 _ g 1 one_le_two
  have m := (V.automorphic K).2 1 1 _ s _ g 1 one_le_two
  rw [e] at a m
  refine ⟨a, m, ?_⟩
  obtain ⟨Y, L, -, H, I, -⟩ := m
  have x (τ) := h15 K (P.functoriality.2.2 K).2.1 Y _ τ _ H (I τ).1 (I τ).2
  have r := (x (Classical.arbitrary _)).1
  have i (τ) : Y.HasIsobaricInfinitesimalCharacter τ {1 / 2, -(1 / 2)} := (x τ).2.1 ▸ (I τ).1
  refine ⟨⟨Y, H, r, i⟩, fun ⟨t⟩ => ?_⟩
  obtain ⟨φ, k, S, J⟩ := one_member Y H.1 ((x (Complex.ofRealHom.comp t)).2.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun z => Complex.conj_ofReal _))) r
  exact ⟨φ, k, H.2.mono fun v => S v _, fun τ => J τ _ (i τ)⟩

end GeneralLinearForms.Examples₂
