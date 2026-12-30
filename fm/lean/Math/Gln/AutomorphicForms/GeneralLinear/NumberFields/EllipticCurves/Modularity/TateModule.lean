import Gln.AutomorphicForms.GeneralLinear.NumberFields.EllipticCurves.Modularity.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.ChartsAlongIsomorphism
open NumberField Filter RamanujanSelberg Matrix Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Reciprocity.Curve
open ArithmeticRepresentations₂
open FiniteCoverTheory.Statement (GaloisGroup)
open FiniteCoverTheory.Join (under)
open GaussianFoundations.Motives (Qbar tateModule)
open GaussianFoundations.EllipticCurves (IsGood)
open GaussianFoundations.SlidingFunctions

namespace Module

theorem points {k F F' : Type} [Field k] [Field F] [Field F'] [DecidableEq F] [DecidableEq F'] [Algebra k F] (f : k →+* F') (φ : F ≃+* F')
    (hφ : ∀ x, φ (algebraMap k F x) = f x) (W : Affine k) (W' : Affine F') (h : W.map f = W') :
    ∃ T : (W⁄F).Point ≃+ W'.Point, ∀ x y n, ∃ n', T (.some x y n) = .some (φ x) (φ y) n' := by
  subst h
  let _ := f.toAlgebra
  let ψ : F ≃ₐ[k] F' := .ofRingEquiv (f := φ) hφ
  refine ⟨.ofBijective (Point.map (W' := W) ψ.toAlgHom) ⟨Point.map_injective _, fun P => ⟨Point.map (W' := W) ψ.symm.toAlgHom P, ?_⟩⟩, fun x y n => ⟨_, rfl⟩⟩
  cases P
  · rfl
  · exact (Point.some.injEq ..).mpr ⟨φ.apply_symm_apply _, φ.apply_symm_apply _⟩

def terms (ℓ : ℕ) {A B : Type} [AddCommGroup A] [AddCommGroup B] (T : A ≃+ B) : tateModule ℓ A ≃+ tateModule ℓ B where
  toFun P := ⟨fun n => T (P.1 n), (congrArg T P.2.1).trans T.map_zero, fun n => (map_nsmul T _ _).symm.trans (congrArg T (P.2.2 n))⟩
  invFun P := ⟨fun n => T.symm (P.1 n), (congrArg T.symm P.2.1).trans T.symm.map_zero, fun n => (map_nsmul T.symm _ _).symm.trans (congrArg T.symm (P.2.2 n))⟩
  left_inv _ := Subtype.ext (funext fun _ => T.symm_apply_apply _)
  right_inv _ := Subtype.ext (funext fun _ => T.apply_symm_apply _)
  map_add' _ _ := Subtype.ext (funext fun _ => T.map_add _ _)

variable {K : Type} [Field K] [NumberField K] {k : IntermediateField ℚ Qbar} [NumberField k] (e : k ≃+* K)

theorem good {E : WeierstrassCurve K} {v : Pl K} (h : IsGood E v) :
    IsGood (E.map e.symm.toRingHom) (under e v) ∧ GaussianFoundations.EllipticCurves.trace (E.map e.symm.toRingHom) (under e v) = av E v := by
  obtain ⟨W, w⟩ := Elliptic.exists_model h
  let ε := RingOfIntegers.mapRingEquiv e
  have inv x : ε (RingOfIntegers.mapRingEquiv e.symm x) = x := RingOfIntegers.ext (e.apply_symm_apply _)
  obtain ⟨g, t⟩ := Elliptic.of_model (Elliptic.model_map e.symm w (𝔮 := under e v) fun x => iff_of_eq (congrArg (· ∈ v.asIdeal) (inv x)))
  refine ⟨g, t.trans (Eq.trans ?_ (Elliptic.of_model w).2.symm)⟩
  rw [← Elliptic.count_equiv _ (Ideal.quotientEquiv (under e v).asIdeal v.asIdeal ε (Ideal.map_comap_of_surjective _ ε.surjective _).symm),
    WeierstrassCurve.map_map, WeierstrassCurve.map_map, ← FiniteCoverTheory.Join.normOf_under e v]
  congr 4
  exact RingHom.ext fun x => congrArg (Ideal.Quotient.mk v.asIdeal) (inv x)

end Module

theorem s_module {K : Type} [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (E : WeierstrassCurve K) : St_module ℓ E := by
  intro _
  obtain ⟨φ⟩ := Res.closure K
  obtain ⟨C, ext, act⟩ := Res.chart φ
  obtain ⟨b, ρ, S, hb, -, -, h⟩ := GaussianFoundations.Fourth.tate_modules C.k (E.map C.e.symm.toRingHom) ℓ
  obtain ⟨T, hT⟩ := Module.points ((algebraMap K _).comp C.e.toRingHom) φ ext (E.map C.e.symm.toRingHom).toAffine (E.toAffine⁄(AlgebraicClosure K)) <| by
    refine (WeierstrassCurve.map_map ..).trans (congrArg E.map (RingHom.ext fun x => ?_))
    exact congrArg (algebraMap K _) (C.e.apply_symm_apply x)
  let μ : ℤ_[ℓ] →+* PadicAlgCl ℓ := (algebraMap ℚ_[ℓ] _).comp PadicInt.Coe.ringHom
  have c : Continuous fun σ => (ρ σ).map μ := ρ.continuous.matrix_map ((continuous_algebraMap ℚ_[ℓ] _).comp continuous_subtype_val)
  let R : C.k.fixingSubgroup →ₜ* GL (Fin 2) (PadicAlgCl ℓ) :=
    ⟨(μ.mapMatrix.toMonoidHom.comp ρ.toMonoidHom).toHomUnits, Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩⟩
  have val σ : (R σ).val = (ρ σ).map μ := rfl
  refine ⟨R.comp (C.g : GaloisGroup K →ₜ* _), ⟨b.trans (Module.terms ℓ T), fun σ => ρ (C.g σ), fun σ => ⟨rfl, fun x n => ?_⟩⟩, fun v g l => ?_⟩
  · refine Eq.trans ?_ (congrArg T (hb (C.g σ) x n))
    change Point.map σ.toAlgHom (T ((b x).1 n)) = _
    rcases (b x).1 n with _ | ⟨x, y, m⟩
    · exact (congrArg _ T.map_zero).trans T.map_zero.symm
    · obtain ⟨n₁, h₁⟩ := hT x y m
      rw [h₁, Point.map_some, Point.map_some]
      refine ((hT _ _ _).choose_spec.trans ?_).symm
      simp only [Point.some.injEq]
      exact ⟨act σ x, act σ y⟩
  · obtain ⟨g, t⟩ := Module.good C.e g
    have l : (ℓ : 𝓞 C.k) ∉ (under C.e v).asIdeal := by rwa [FiniteCoverTheory.Join.asIdeal_under, Ideal.mem_comap, map_natCast]
    refine (C.ok.hasPolynomial_iff R).2 ⟨fun σ i => Units.ext ?_, fun σ f => ?_⟩
    · rw [val, ((h _ σ g l).1 i).1]; simp
    · rw [val, charpoly_map, (h _ σ g l).2 f, t, FiniteCoverTheory.Join.normOf_under]; simp

end GeneralLinearForms.Reciprocity.Curve
