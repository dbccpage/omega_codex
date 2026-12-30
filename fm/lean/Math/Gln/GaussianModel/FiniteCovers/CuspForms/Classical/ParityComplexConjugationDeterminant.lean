import Gln.GaussianModel.FiniteCovers.Statement.ClassicalModularForms
import Gln.GaussianModel.FiniteCovers.Assembly.GaloisNumberFieldEmbedding
import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.Motives
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Calculus

namespace FiniteCoverTheory.Rational
open NumberField IsDedekindDomain Filter Topology Statement
variable {F : Type} [Field F] [NumberField F] {N : ℕ} [NeZero N]

theorem exists_frobenius {Q : HeightOneSpectrum (𝓞 F) → Prop} (h : ∀ᶠ v in cofinite, Q v) {c : GaloisGroup F} {U} (n : U ∈ 𝓝 c) :
    ∃ σ ∈ U, ∃ v, Q v ∧ ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsPrime ∧ 𝔓.LiesOver v.asIdeal ∧ ∀ x, σ • x - x ^ v.asIdeal.absNorm ∈ 𝔓 := by
  obtain ⟨k, _, ⟨e⟩⟩ := Join.exists_subfield F
  obtain ⟨g, i⟩ := Join.exists_identifies e
  obtain ⟨σ, ⟨𝔭, q, -, f⟩, m⟩ := (GaussianFoundations.SlidingFunctions.Elliptic.dense_frobenius ((Join.under e).symm.injective.tendsto_cofinite.eventually h)).inter_nhds_nonempty
    (g.symm.continuous.tendsto' (g c) c (g.symm_apply_apply c) n)
  refine ⟨g.symm σ, m, _, q, (i ..).2 ?_⟩
  rwa [← Join.normOf_under e, Equiv.apply_symm_apply, g.apply_symm_apply]

theorem eventually_notMem (F : Type) [Field F] [NumberField F] (N : ℕ) [NeZero N] : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ↑N ∉ v.asIdeal := by
  simpa using Ideal.finite_factors (I := .span {(N : 𝓞 F)}) (by simp [NeZero.ne N])

theorem det_conj {χ : ZMod N → ℂ} {r : GaloisGroup F →ₜ* GL (Fin 2) ℂ} (fin : (Set.range r).Finite)
    (h : ∀ᶠ v in cofinite, ∃ P, HasPolynomial r v P ∧ P.coeff 0 = χ v.asIdeal.absNorm) (ι : AlgebraicClosure F →+* ℂ) (c : GaloisGroup F)
    (e : ∀ x, ι (c x) = star (ι x)) : (r c).1.det = χ (-1) := by
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) N
  have a : ∀ᶠ σ in 𝓝 c, r σ = r c := (fin.isDiscrete.nhdsWithin _ ⟨c, rfl⟩ ▸ tendsto_nhdsWithin_range.2 (map_continuous r).continuousAt :) (mem_pure.2 (Set.mem_singleton _))
  have b := ((continuous_const_mul c⁻¹).tendsto' c 1 (inv_mul_cancel c)).eventually (Join.eventually_fixes ζ)
  obtain ⟨σ, ⟨a, b⟩, v, ⟨⟨P, p, q⟩, n⟩, 𝔓, i, o, f⟩ := exists_frobenius (h.and (eventually_notMem F N)) (a.and b)
  have one : σ • z.toInteger * z.toInteger = 1 := RingOfIntegers.ext (ι.injective (by
    change ι (σ ζ * ζ) = ι 1
    rw [show σ ζ = c ζ from c.symm_apply_eq.1 b, map_mul, e, map_one]
    exact (Complex.conj_mul' _).trans (by simp [(z.map_of_injective ι.injective).norm'_eq_one (NeZero.ne N)])))
  have w := z.toInteger_isPrimitiveRoot
  generalize z.toInteger = x at one w
  have k : Ideal.Quotient.mk 𝔓 (x ^ (v.asIdeal.absNorm + 1)) = 1 := by rw [pow_succ, map_mul, ← Ideal.Quotient.eq.2 (f x), ← map_mul, one, map_one]
  have g := geom_sum_mul (x ^ (v.asIdeal.absNorm + 1)) N
  rw [pow_right_comm _ _ N, w.pow_eq_one, one_pow, sub_self, mul_eq_zero, sub_eq_zero, w.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_succ, add_eq_zero_iff_eq_neg] at g
  rw [Matrix.det_eq_sign_charpoly_coeff, ← a, (p 𝔓 i o σ).2 f, q, g.resolve_left fun g => n ?_]
  · simp
  replace g := congrArg (Ideal.Quotient.mk 𝔓) g
  simp only [map_sum, map_pow _ (x ^ _), k] at g
  rw [𝔓.mem_of_liesOver, ← Ideal.Quotient.eq_zero_iff_mem]; simpa using g

end FiniteCoverTheory.Rational
