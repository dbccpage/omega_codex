import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.Steps
import Gln.GaussianModel.FiniteCovers.Main
import Gln.GaussianModel.Foundations.MotivesFromCodes

open NumberField Filter Complex RamanujanSelberg Matrix Polynomial
open scoped Classical
noncomputable section

namespace GeneralLinearForms.RankTwo
open FiniteCoverTheory.Join (under)
open GaussianFoundations.EllipticCurves (IsGood angle)
open GaussianFoundations.SlidingFunctions

namespace Curve
variable {K : Type} [Field K] [NumberField K]

theorem good {k : IntermediateField ℚ GaussianFoundations.Motives.Qbar} [NumberField k] (e : k ≃+* K) {E : WeierstrassCurve K} {v : Pl K} (h : IsGood E v) :
    IsGood (E.map e.symm.toRingHom) (under e v) ∧
      GaussianFoundations.EllipticCurves.trace (E.map e.symm.toRingHom) (under e v) = GaussianFoundations.EllipticCurves.trace E v := by
  obtain ⟨W, w⟩ := Elliptic.exists_model h
  let ε := RingOfIntegers.mapRingEquiv e
  have inv x : ε (RingOfIntegers.mapRingEquiv e.symm x) = x := RingOfIntegers.ext (e.apply_symm_apply _)
  obtain ⟨g, t⟩ := Elliptic.of_model (Elliptic.model_map e.symm w (𝔮 := under e v) fun x => iff_of_eq (congrArg (· ∈ v.asIdeal) (inv x)))
  refine ⟨g, t.trans (Eq.trans ?_ (Elliptic.of_model w).2.symm)⟩
  rw [← Elliptic.count_equiv _ (Ideal.quotientEquiv (under e v).asIdeal v.asIdeal ε (Ideal.map_comap_of_surjective _ ε.surjective _).symm),
    WeierstrassCurve.map_map, WeierstrassCurve.map_map, ← FiniteCoverTheory.Join.normOf_under e v]
  congr 4
  exact RingHom.ext fun x => congrArg (Ideal.Quotient.mk v.asIdeal) (inv x)

def P (E : WeierstrassCurve K) (v : Pl K) : ℤ[X] := X ^ 2 - C (GaussianFoundations.EllipticCurves.trace E v) * X + C (v.asIdeal.absNorm : ℤ)

variable (E : WeierstrassCurve K) [E.IsElliptic]

theorem tate (ℓ : ℕ) [Fact ℓ.Prime] : ∃ r : FiniteCoverTheory.Statement.GaloisGroup K →ₜ* GL (Fin 2) (PadicAlgCl ℓ),
    ∀ᶠ v in cofinite, FiniteCoverTheory.Statement.HasPolynomial r v ((P E v).map (Int.castRingHom _)) := by
  obtain ⟨k, _, ⟨e⟩⟩ := FiniteCoverTheory.Join.exists_subfield K
  obtain ⟨g, hg⟩ := FiniteCoverTheory.Join.exists_identifies e
  obtain ⟨b, ρ, S, -, -, -, h⟩ := GaussianFoundations.Fourth.tate_modules k (E.map e.symm.toRingHom) ℓ
  let μ : ℤ_[ℓ] →+* PadicAlgCl ℓ := (algebraMap ℚ_[ℓ] _).comp PadicInt.Coe.ringHom
  have c : Continuous fun σ => (ρ σ).map μ := ρ.continuous.matrix_map ((continuous_algebraMap ℚ_[ℓ] _).comp continuous_subtype_val)
  let R : k.fixingSubgroup →ₜ* GL (Fin 2) (PadicAlgCl ℓ) :=
    ⟨(μ.mapMatrix.toMonoidHom.comp ρ.toMonoidHom).toHomUnits, Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩⟩
  have val σ : (R σ).val = (ρ σ).map μ := rfl
  have away : ∀ᶠ v : Pl K in cofinite, (ℓ : 𝓞 K) ∉ v.asIdeal :=
    (Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 K)}) (by simpa using (Fact.out : ℓ.Prime).ne_zero)).subset fun v hv => by
      simpa [Ideal.dvd_span_singleton] using hv
  refine ⟨R.comp (g : FiniteCoverTheory.Statement.GaloisGroup K →ₜ* _), ?_⟩
  filter_upwards [(GaussianFoundations.Fourth.elliptic_curves K E).good, away] with v a l
  obtain ⟨a, t⟩ := good e a
  have l : (ℓ : 𝓞 k) ∉ (under e v).asIdeal := by rwa [FiniteCoverTheory.Join.asIdeal_under, Ideal.mem_comap, map_natCast]
  refine (hg.hasPolynomial_iff R).2 ⟨fun σ i => Units.ext ?_, fun σ f => ?_⟩
  · rw [val, ((h _ σ a l).1 i).1]; simp
  · rw [val, charpoly_map, (h _ σ a l).2 f, t, FiniteCoverTheory.Join.normOf_under]; simp [P]

variable {E} {v : Pl K}

theorem sum (h : IsGood E v) : (√(v.asIdeal.absNorm : ℝ) : ℂ) * (curveSys E v).sum = GaussianFoundations.EllipticCurves.trace E v := by
  have := congrArg ofReal ((GaussianFoundations.Fourth.elliptic_curves K E).hasse h).2
  push_cast at this
  rw [this, Complex.cos]
  simp [curveSys]
  ring

theorem map_P (h : IsGood E v) : (P E v).map (Int.castRingHom ℂ) = FiniteCoverTheory.Statement.polynomial (curveSys E) 1 v := by
  have s := congrArg C (sum h)
  have p : (√(v.asIdeal.absNorm : ℝ) : ℂ) * exp (angle E v * I) * (√(v.asIdeal.absNorm : ℝ) * exp (-(angle E v * I))) = v.asIdeal.absNorm := by
    rw [mul_mul_mul_comm, ← Complex.exp_add, ← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  replace p := congrArg C p
  simp [P, FiniteCoverTheory.Statement.polynomial, curveSys] at s p ⊢
  linear_combination X * s - p

theorem weil (h : IsGood E v) : ∀ z ∈ (FiniteCoverTheory.Statement.polynomial (curveSys E) 1 v).roots,
    IsIntegral ℤ z ∧ ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = √(v.asIdeal.absNorm : ℝ) ^ 1 := fun z hz => by
  have m : (P E v).Monic := Polynomial.monic_of_injective (f := Int.castRingHom ℂ) Int.cast_injective (map_P h ▸ FiniteCoverTheory.Join.monic_polynomial v)
  have a w : w ∈ (FiniteCoverTheory.Statement.polynomial (curveSys E) 1 v).roots ↔ aeval w (P E v) = 0 := by
    rw [mem_roots (FiniteCoverTheory.Join.monic_polynomial v).ne_zero, ← map_P h, IsRoot, eval_map]; rfl
  refine ⟨⟨_, m, (a z).1 hz⟩, fun w hw => ?_⟩
  have d := minpoly.dvd ℚ z ((aeval_map_algebraMap ℚ z (P E v)).trans ((a z).1 hz))
  have := (a w).2 ((aeval_map_algebraMap ℚ w (P E v)).symm.trans (aeval_eq_zero_of_dvd_aeval_eq_zero d (mem_aroots.1 hw).2))
  rw [FiniteCoverTheory.Join.roots_polynomial] at this
  simp only [curveSys, Multiset.mem_map, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
  obtain ⟨x, rfl | rfl, rfl⟩ := this <;> simp [FiniteCoverTheory.Join.scale, Complex.norm_exp]

end Curve

theorem s_curve (K : Type) [Field K] [NumberField K] : St_curve K := fun E _ => by
  have G := (GaussianFoundations.Fourth.elliptic_curves K E).good
  refine ⟨fun L _ _ Θ hE => ?_, G.mono fun v g => ⟨g, Curve.sum g⟩⟩
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  have Λ : LanglandsGroupTheory.Labels N K := (FiniteCoverTheory.Main.setting.labels hE hA hι K).1.some
  let F := (algebraMap ℚ ℂ).fieldRange
  have n : NumberField F := .of_ringEquiv ℚ F (algebraMap ℚ ℂ).rangeRestrictFieldEquiv
  obtain ⟨ρ, -, h⟩ := FiniteCoverTheory.Main.one_prime hE hA hι K Λ 2 1 2 (curveSys E)
    ⟨F, n, G.mono fun v g => ⟨fun i => by rw [← Curve.map_P g, coeff_map]; exact intCast_mem _ _, Curve.weil g⟩⟩
    ⟨F, fun v => (Curve.P E v).map (Int.castRingHom F), n, G.mono fun v g => by rw [← Curve.map_P g, Polynomial.map_map, Subsingleton.elim (RingHom.comp _ _)],
      fun μ => (Curve.tate E 2).imp fun r h => h.mono fun v h => by rwa [Polynomial.map_map, Subsingleton.elim (μ.comp _) (Int.castRingHom _)]⟩
  exact ⟨Z, N, Λ, 2, ρ, h⟩

end GeneralLinearForms.RankTwo
