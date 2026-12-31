import Gln.GaussianModel.Cohomology.Lifting.SingleLift

noncomputable section
namespace GaussianCohomology.Lift
open RamanujanBound Function GaussianFoundations GaussianFoundations.Laurent
open ClassSpace
open scoped PowerSeries
variable {k K σ R F : Type} [Field k] [Field K] [Algebra k K] [Unique σ] {t : σ → K} [OpField R] [Algebra k R] [OpField F] [Algebra k F] [Algebra K F] [IsScalarTower k K F]

theorem exists_laurent (v : Variables k t) : ∃ ε : K →+* LaurentSeries k, (∀ c, ε (algebraMap k K c) = .single 0 c) ∧ ε (t default) = .single 1 1 := by
  let := (MvPolynomial.aeval (R := k) t).toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial σ k) K).2 v.indep
  have : IsFractionRing (MvPolynomial σ k) K := .of_field _ _ fun c => let ⟨p, q, e⟩ := v.frac c; ⟨p, q, e.symm⟩
  have i : Injective ((algebraMap (Polynomial k) (LaurentSeries k)).comp (MvPolynomial.uniqueAlgEquiv k σ).toRingHom) :=
    (Polynomial.algebraMap_hahnSeries_injective ℤ).comp (AlgEquiv.injective _)
  have e (p : MvPolynomial σ k) : IsFractionRing.lift i (p.aeval t) = _ := IsFractionRing.lift_algebraMap i p
  exact ⟨IsFractionRing.lift i, fun c => by simpa [Polynomial.algebraMap_hahnSeries_apply] using e (.C c), by simpa [Polynomial.algebraMap_hahnSeries_apply] using e (.X default)⟩

theorem exists_expansion (v : Variables k t) {i : R →ₒ[k] F} (r : IsRational K i) (E : Ext k R) : ∃ (L : Ext K F) (_ : Algebra k L) (_ : IsScalarTower k K L)
    (θ : Expansion k E L t), (θ.comap E.emb).alg.comp (constant k R) = (L.emb.alg.restrictScalars k).comp i.alg := by
  obtain ⟨ε, const, var⟩ := exists_laurent v
  let f : K →+* Scalar (Ser E) := (Ser.of.comp ((Laurent.Formal.map (algebraMap k E)).comp ε)).codRestrict (lying _ ∅) fun _ => Lies.of_fixed fun g =>
    (Ser.of_smul ..).symm.trans (congrArg Ser.of (by ext; simp [RamanujanBound.smul_algebraMap]))
  have val {c n a} (e : ε c = .single n a) : algebraMap _ (Ser E) (f c) = Ser.of (.single n (algebraMap k E a)) := congrArg Ser.of (by
    ext; simp [e, HahnSeries.coeff_single, apply_ite (algebraMap k E)])
  let := algebraOfScalar f
  let := algebraAlong k (Ser.C (F := E))
  obtain ⟨φ, a, b⟩ := r.exists_hom (Ser.C.comp E.emb.toOpHom) f (fun c => (val (const c)).trans (by simp [Ser.C_def, AlgHomClass.commutes]))
    ((Indep.laurent (f := algebraMap k E) (by simpa [AlgHomClass.commutes] using Indep.self k E.emb.toOpHom)).mono (Set.range_subset_iff.2 fun c => ⟨ε c, rfl⟩))
  refine ⟨⟨⟨φ, b⟩⟩, algebraAlong k (Ser.C (F := E)), .of_algebraMap_eq fun c => (Ser.C_def _).trans (val (const c)).symm, ⟨⟨Ser.of.comp (HahnSeries.ofPowerSeries ℤ E), fun c =>
    (congrArg Ser.of (by simp [PowerSeries.algebraMap_apply] : HahnSeries.ofPowerSeries ℤ E (algebraMap k _ c) = .single 0 (algebraMap k E c))).trans (Ser.C_def _).symm⟩, .trans (by simp) (val var).symm, fun e p => ?_⟩, AlgHom.ext fun x => .trans ?_ (a x).symm⟩
  · obtain ⟨T, g, l, s⟩ := exists_copyAlong e (Ser.of (HahnSeries.ofPowerSeries ℤ E p))
    refine .trans (congrArg Ser.of ?_) ((copyAlong_eq l s).trans (Ser.of_smul ..).symm).symm
    ext n
    have := copyAlong_eq ((Ser.lies_iff_coeff (Ser.of_mem_series _)).1 l n) s
    rw [Ser.coeff_of] at this
    refine .trans ?_ this
    simp [PowerSeries.coeff_coe, apply_ite (copyAlong e), copyAlg, PowerSeries.mapAlgHom_apply]
  · simp [Expansion.comap, constant, PowerSeries.mapAlgHom_apply, Ser.C_def]

end GaussianCohomology.Lift
