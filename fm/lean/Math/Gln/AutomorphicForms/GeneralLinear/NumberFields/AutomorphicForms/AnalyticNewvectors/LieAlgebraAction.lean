import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.LieSmoothVectorDerivatives
import Gln.AutomorphicForms.GeneralLinear.Proofs.CayleyRelation.LocalSmoothness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.NearIdentityTestVectors
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.DeterminantOperators (sS uS)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

namespace Lie
theorem place {𝕜 : Type} [RCLike 𝕜] (φ : AdelicBoundedContinuous k n) (s : IsSmoothVector₃ φ) (ι : 𝕜 →ₙ+* Ad k) (u : 𝕜 →ₗ[ℝ] EE k) (h : ∀ t, ι t = infiniteInclusion (u t)) :
    SmoothAt (emb ι) φ ∧ ∀ X, lie (emb ι) X φ = der (X.map u) φ := by
  have B := GeneralLinearForms.Main.Top.adelic_analysis_basis_statement k
  let U := (u.mapMatrix (m := Fin n) (n := Fin n)).toContinuousLinearMap
  have hu : ∀ x : GL (Fin n) 𝕜, (glInfiniteComponent (emb ι x : G k n)).val = 1 + U (x.val - 1) := fun x => Matrix.ext fun a b => by
    show pinf ((1 : Matrix _ _ _) a b + ι ((x.val - 1) a b)) = (1 : Matrix _ _ _) a b + u ((x.val - 1) a b)
    rw [map_add, h, (B.infiniteEmbeddingComponents _).1, one_apply, one_apply]; split_ifs <;> simp
  have e : ∀ (x : GL (Fin n) 𝕜) g, φ (g * emb ι x) = orb φ (1 + U (x.val - 1)) g := fun x g => by
    rw [← hu, show orb φ _ = _ from SmoothVectorOrbitMap.orb_unit (pE k n) φ _]
    refine congrArg (fun y => φ (g * y)) (Units.ext (Matrix.ext fun a b => ?_))
    show (1 : Matrix _ _ _) a b + ι ((x.val - 1) a b) = (1 : Matrix _ _ _) a b + infiniteInclusion (((glInfiniteComponent (emb ι x : G k n)).val - 1) a b)
    rw [hu, add_sub_cancel_left, h]; rfl
  refine ⟨fun g => ⟨fun x => orb φ (1 + U (Matrix.of x - 1)) g, ?_, fun x => e x g⟩, fun X => funext fun g => ?_⟩
  · let O := (Matrix.ofLinearEquiv ℝ : (Fin n → Fin n → 𝕜) ≃ₗ[ℝ] Matrix (Fin n) (Fin n) 𝕜).toLinearMap.toContinuousLinearMap
    refine ((BoundedContinuousFunction.evalCLM ℝ g).contDiff.comp_contDiffOn (s.comp (f := fun x => 1 + U (O x - 1))
      (contDiff_const.add (U.contDiff.comp (O.contDiff.sub contDiff_const))).contDiffOn fun x hx => ?_))
    exact ⟨_, hu (GeneralLinearGroup.mkOfDetNeZero _ hx)⟩
  · have := FiniteDimensional.complete ℝ (Matrix (Fin n) (Fin n) 𝕜)
    have d : HasDerivAt (fun t : ℝ => 1 + U (NormedSpace.exp (t • X) - 1)) (U X) 0 := by
      have := (U.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_exp_smul_const X (0 : ℝ)).sub_const 1)).const_add 1
      rwa [zero_smul, NormedSpace.exp_zero, one_mul] at this
    have d2 := (BoundedContinuousFunction.evalCLM ℝ g).hasFDerivAt.comp_hasDerivAt 0
      (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (ds (smooth_iff_orbit_smooth.1 s)) d (by simp))
    rw [lie]
    simp only [e, IsUnit.unit_spec, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact d2.deriv
theorem orb_eq : (orb : AdelicBoundedContinuous k n → _) = SmoothVectorOrbitMap.orb (pE k n) := rfl
theorem der_eq : (der : ArchimedeanMatrix₂ k n → _) = dr (pE k n) := rfl
theorem wd_eq : (wd : List (ArchimedeanMatrix₂ k n) → _) = wr (pE k n) := by unfold wd wr; rw [der_eq]
theorem rightTranslate_archEmbedding (g) : RightTranslationOperator₂ (jE g : G k n) = pE k n g := rfl
theorem fd_eq {φ : AdelicBoundedContinuous k n} (s : IsSmoothVector₃ φ) (g : GL (Fin n) (EE k)) (X) : fderiv ℝ (orb φ) g.val X = pE k n g (dr (pE k n) (g.inv * X) φ) :=
  fd_at (ds (smooth_iff_orbit_smooth.1 s)) g X
theorem cd {φ : AdelicBoundedContinuous k n} (s : IsSmoothVector₃ φ) (L) : ContDiffOn ℝ ∞ (fun y => wd L (orb φ y)) {y | IsUnit y} := by
  rw [wd_eq, orb_eq]
  refine contDiffOn_infty.2 fun r => ?_
  rintro _ ⟨g, rfl⟩
  exact (contDiffAt_wr_orb L (smooth_iff_orbit_smooth.1 s) g r).contDiffWithinAt
theorem int (Y : Type) [MeasurableSpace Y] (μ : Measure Y) (v : Y → AdelicBoundedContinuous k n) (s : ∀ y, IsSmoothVector₃ (v y)) (i : ∀ L, Integrable (fun y => wd L (v y)) μ) :
    IsSmoothVector₃ (∫ y, v y ∂μ) ∧ ∀ L, wd L (∫ y, v y ∂μ) = ∫ y, wd L (v y) ∂μ := by
  rw [wd_eq] at i ⊢
  exact ⟨smooth_iff_orbit_smooth.2 fun r => contDiffAt_orbit_integral translateDifference_auxiliary_condition r (fun y => smooth_iff_orbit_smooth.1 (s y)) i, word_integral translateDifference_auxiliary_condition (fun y => smooth_iff_orbit_smooth.1 (s y)) i⟩
theorem place' (φ : AdelicBoundedContinuous k n) (σ) (s : IsSmoothVector₃ φ) : CayleyRelation.AtS σ fun _ _ _ _ e => SmoothAt (infinitePlaceEmbedding _ e) φ ∧
    ∀ X, lie (infinitePlaceEmbedding _ e) X φ = der (X.map fun x => uS σ (ArchimedeanWhittaker.cc x)) φ := by
    have H := GeneralLinearForms.Main.Top.archimedean_place_coordinates k σ
    have S := GeneralLinearForms.Main.Top.embedding_ring_map_section
    have f : ∀ x : InfiniteAdeleRing k, ((x, 0) : Ad k) = infiniteInclusion (pinf (x, 0)) := fun x =>
      Prod.ext ((InfiniteAdeleRing.ringEquiv_mixedSpace k).symm_apply_apply _).symm rfl
    refine ⟨fun e => Lie.place φ s _ (CayleyLocalIdentity.PlaceSectionLinearMap S σ) fun t => (f _).trans (congrArg infiniteInclusion ((H.1 e t).trans ?_)),
      fun e a b => Lie.place φ s _ (CayleyLocalIdentity.PlaceSectionLinearMap S σ) fun t => (f _).trans (congrArg infiniteInclusion ((H.2 e a b t).trans ?_))⟩
    all_goals exact congrArg (uS σ) (by simp [ArchimedeanWhittaker.cc])
end Lie

open _root_.GeneralLinearForms.Growth.Lie in
theorem s_lie (k : Type) [Field k] [NumberField k] : St_lie k where
  sm n φ s := ⟨fun X => smooth_iff_orbit_smooth.2 (der_eq (k := k) ▸ smooth_lieDeriv (smooth_iff_orbit_smooth.1 s) X), fun g => smooth_iff_orbit_smooth.2 ((smooth_iff_orbit_smooth.1 s).tr g), cd s⟩
  mem n V φ X c h s := by rw [der_eq]; exact Lie.mem (π := pE k n) V c.1 (fun g v a => (c.2 v a).2 g) h (smooth_iff_orbit_smooth.1 s) X
  lin n φ ψ c a b := by rw [der_eq]; exact (Lie.lin c (smooth_iff_orbit_smooth.1 a) (smooth_iff_orbit_smooth.1 b)).imp_left smooth_iff_orbit_smooth.2
  map n T φ X h s := by rw [der_eq]; exact Lie.map (π := pE k n) T h (smooth_iff_orbit_smooth.1 s) X
  rt n φ g X s := by rw [der_eq, rightTranslate_archEmbedding]; exact ⟨dr_translate_eq_conj (ds (smooth_iff_orbit_smooth.1 s)) g X, fd_eq s g X⟩
  br n φ X Y s := by rw [der_eq]; exact Lie.br (smooth_iff_orbit_smooth.1 s) X Y
  int n := Lie.int
  place n := place'

end GeneralLinearForms.Growth
