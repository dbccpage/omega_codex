import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.ChangeOfVariable
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.BlockWeight
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.QuadraticDescent
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.a5_l5
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.MirabolicRankinSelberg LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
  {m : ℕ}

abbrev eF : Fv F Q.v →+* Fv k Q.w := Q.e.f

theorem exists_dec : ∃ δ, ∀ a, ∃ p q, a = eF Q p + δ * eF Q q := by
  letI := (eF Q).toAlgebra
  have h2 : Module.finrank (Fv F Q.v) (Fv k Q.w) = 2 := Q.deg2
  have : FiniteDimensional (Fv F Q.v) (Fv k Q.w) := Module.finite_of_finrank_eq_succ h2
  obtain ⟨δ, hδ⟩ : ∃ δ, δ ∉ (⊥ : Subalgebra (Fv F Q.v) (Fv k Q.w)) := by
    by_contra! c
    have := Subalgebra.bot_eq_top_iff_finrank_eq_one.1 (top_unique fun x _ => c x)
    omega
  have li : LinearIndependent (Fv F Q.v) ![(1 : Fv k Q.w), δ] := by
    refine linearIndependent_fin2.2 ⟨fun z => hδ (by simp at z; simp [z]), fun a e => hδ ?_⟩
    simp at e
    refine Algebra.mem_bot.2 ⟨a⁻¹, ?_⟩
    have a0 : a ≠ 0 := by rintro rfl; simp at e
    rw [map_inv₀]
    exact inv_eq_of_mul_eq_one_right (by simpa [Algebra.smul_def] using e)
  refine ⟨δ, fun a => ?_⟩
  have : a ∈ Submodule.span (Fv F Q.v) (Set.range ![(1 : Fv k Q.w), δ]) := by
    rw [li.span_eq_top_of_card_eq_finrank (by simp [h2])]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
  refine ⟨c 0, c 1, hc.symm.trans ?_⟩
  simp [Fin.sum_univ_two, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]

theorem norm_f (a : Fv F Q.v) : ‖eF Q a‖ = ‖a‖ ^ 2 := by
  by_cases a0 : a = 0
  · simp [a0]
  let L := Fv k Q.w
  letI := (eF Q).toAlgebra
  letI : MeasurableSpace L := borel _
  have : BorelSpace L := ⟨rfl⟩
  have h2 : Module.finrank (Fv F Q.v) L = 2 := Q.deg2
  have : FiniteDimensional (Fv F Q.v) L := Module.finite_of_finrank_eq_succ h2
  have : ContinuousSMul (Fv F Q.v) L :=
    ⟨((Q.e.cont.comp continuous_fst).mul continuous_snd).congr fun x => (Algebra.smul_def x.1 x.2).symm⟩
  let E := (Module.finBasisOfFinrankEq (Fv F Q.v) L h2).equivFun.toContinuousLinearEquiv
  have ha : eF Q a ≠ 0 := (_root_.map_ne_zero _).2 a0
  let M : L ≃ₗ[Fv F Q.v] L := LinearEquiv.smulOfUnit (Units.mk0 a a0)
  let M' : L ≃ₗ[L] L := LinearEquiv.smulOfUnit (Units.mk0 (eF Q a) ha)
  have hM : (M : L → L) = M' := funext fun x => Algebra.smul_def a x
  have d1 : LinearMap.det M.toLinearMap = a ^ 2 := by
    have : M.toLinearMap = a • LinearMap.id := LinearMap.ext fun x => rfl
    rw [this, LinearMap.det_smul, h2, LinearMap.det_id, mul_one]
  have d2 : LinearMap.det M'.toLinearMap = eF Q a := by
    have : M'.toLinearMap = eF Q a • LinearMap.id := LinearMap.ext fun x => rfl
    rw [this, LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]
  have := Q.Dx.haar
  let μ : Measure L := Q.Dx.dx
  let E' : L ≃ₗ[L] Fin 1 → L := (LinearEquiv.funUnique (Fin 1) L L).symm
  have s1 := UnitaryTraceFormula.ParabolicDescentClasses.scale (v := Q.v) E.toLinearEquiv E.continuous E.symm.continuous μ M
  have s2 := UnitaryTraceFormula.ParabolicDescentClasses.scale (v := Q.w) E' (continuous_pi fun _ => continuous_id) (continuous_apply _) μ M'
  rw [d1] at s1
  rw [d2, ← hM, s1] at s2
  have h := congrArg (fun ν : Measure L => ν {b | ‖b‖ ≤ 1}) s2
  simp only [Measure.smul_apply, smul_eq_mul] at h
  have z0 : μ {b | ‖b‖ ≤ 1} ≠ 0 := fun z => by
    have := Q.Dx.self
    rw [show Q.Dx.dx {b | ‖b‖ ≤ 1} = 0 from z, zero_mul] at this
    exact zero_ne_one this
  have zt : μ {b | ‖b‖ ≤ 1} ≠ ⊤ := fun z => by
    have := Q.Dx.self
    rw [show Q.Dx.dx {b | ‖b‖ ≤ 1} = ⊤ from z] at this
    by_cases e : Q.Dx.dx {b | ∀ a, ‖a‖ ≤ 1 → Q.Dx.ψ (a * b) = 1} = 0
    · rw [e, mul_zero] at this; exact zero_ne_one this
    · rw [ENNReal.top_mul e] at this; exact ENNReal.top_ne_one this
  have := (ENNReal.mul_left_inj z0 zt).1 h
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity), _root_.inv_inj, norm_pow] at this
  exact this.symm

theorem norm_det_cpow_half_eq (h : GG m Q.v) (z : ℂ) : ((‖eF Q h.val.det‖ : ℝ) : ℂ) ^ (z / 2) = E2.nd z h := by
  have p : 0 < ‖h.val.det‖ := norm_pos_iff.2 ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit).ne_zero
  rw [norm_f, E2.nd, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (pow_pos p 2).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 p.ne'), ← Complex.ofReal_log (sq_nonneg _),
    ← Complex.ofReal_log p.le, Real.log_pow]
  congr 1; push_cast; ring

theorem kap_t (μ : Fin m → ℤ) : ∃ κ ∈ IntegralGLSubgroup Q.w (Fin m), kap (eF Q) (tμ m Q.v μ) = tμ m Q.w μ * κ := by
  let f' := Units.map (eF Q).toMonoidHom
  have qq : qv Q.w = qv Q.v ^ 2 := by
    have := Q.inert
    show ((Ideal.absNorm Q.w.asIdeal : ℕ) : ℝ) = ((Ideal.absNorm Q.v.asIdeal : ℕ) : ℝ) ^ 2
    exact_mod_cast this
  let u : Fin m → (Fv k Q.w)ˣ := fun i => (unif Q.w ^ μ i)⁻¹ * f' (unif Q.v ^ μ i)
  refine ⟨dg u, LocalLanglandsCorrespondence.psi.dg_mem_integralGL_of_norm_eq_one u fun i => ?_, ?_⟩
  · rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_unif_zpow,
      show ((f' (unif Q.v ^ μ i)).val) = eF Q (unif Q.v ^ μ i).val from rfl, norm_f, norm_unif_zpow, qq,
      ← zpow_natCast (qv Q.v) 2, ← _root_.zpow_mul, ← zpow_natCast (_ ^ _) 2, ← _root_.zpow_mul, mul_comm (-μ i)]
    exact inv_mul_cancel₀ (zpow_ne_zero _ (residueCard_ne_zero₄ _))
  · rw [tμ, tμ, ← diagonalGL_mul₂]
    refine Units.ext ?_
    rw [kap_val, diagonalGL_val, diagonalGL_val, diagonal_map (map_zero _)]
    congr 1; funext i; simp [u, f']

theorem kap_K {g : GG m Q.v} (hg : g ∈ IntegralGLSubgroup Q.v (Fin m)) : kap (eF Q) g ∈ IntegralGLSubgroup Q.w (Fin m) := by
  obtain ⟨a, b⟩ := mem_integralGLSubgroup.1 hg
  refine mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [kap_val, Matrix.map_apply, norm_f]; exact pow_le_one₀ (norm_nonneg _) (a i j)
  · rw [← map_inv, kap_val, Matrix.map_apply, norm_f]; exact pow_le_one₀ (norm_nonneg _) (b i j)

theorem unitriangular_iff_blockTriangular_diag_one {K : Type} [Field K] (u : GL (Fin m) K) :
    UniT u ↔ u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1 := by
  refine ⟨fun h => ⟨fun i j l => by rw [h i j (le_of_lt l), one_apply_ne]; exact ne_of_gt l, fun i => by
    rw [h i i le_rfl, one_apply_eq]⟩, fun h i j l => ?_⟩
  rcases l.lt_or_eq with e | rfl
  · rw [h.1 e, one_apply_ne (ne_of_gt e)]
  · rw [h.2, one_apply_eq]

theorem superdiagonalSum_eq_sum₂ {A : Type} [CommRing A] (u : Matrix (Fin m) (Fin m) A) :
    supA u = ∑ i, ∑ j, if i.val + 1 = j.val then u i j else 0 := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : i ⋖ j ↔ i.val + 1 = j.val := by rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  simp [e]

theorem superdiagonalSum_map₃ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : Matrix (Fin m) (Fin m) A) :
    supA (u.map f) = f (supA u) := by
  simp only [superdiagonalSum_eq_sum₂, map_sum, Matrix.map_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem kap_uni {u : GG m Q.v} (hu : UniT u) : UniT (kap (eF Q) u) := fun i j l => by
  rw [kap_val, Matrix.map_apply, hu i j l]; simp [one_apply, apply_ite (eF Q)]

theorem exists_integral_eq_const_mul_integral (D : LocalCorrespondence.Ms Q.y) : ∃ c : ℂ, ∀ f : Q.y.G m → ℂ, LocalCorrespondence.iwasawaIntegral₂ D f = c * AutomorphicRepresentationsGL.intN f := by
  obtain ⟨c, -, h⟩ := LocalCorrespondence.LocalFunctionalEquation.integral_dk_eq_mul_haarN D m
  refine ⟨c, fun f => ?_⟩
  rw [LocalCorrespondence.iwasawaIntegral₂, AutomorphicRepresentationsGL.intN, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [LocalCorrespondence.LocalFunctionalEquation.term D a f h, LocalCorrespondence.LocalFunctionalEquation.wt, mul_left_comm]

theorem hat_const {c : ℤ} (D : LocalCorrespondence.Ms Q.y) (h : Cond (F := F) (v := Q.v) D.ψ c) : ∃ C : ℂ, ∀ φ : SchwartzBruhatSpace m Q.v,
    LocalCorrespondence.hat D φ.1 = fun b => C * (h.W φ).1 b := by
  have := D.haar
  have : BorelSpace (Fv F Q.v) := ⟨rfl⟩
  let μ : Measure (Fin m → Fv F Q.v) := Measure.pi fun _ => D.dx
  refine ⟨((Measure.addHaarScalarFactor μ (integralVectorHaar m Q.v) : NNReal) : ℂ), fun φ => funext fun b => ?_⟩
  rw [h.W_apply]
  show ∫ a, φ.1 a * (D.ψ (a ⬝ᵥ b) : ℂ) ∂μ = _
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ (integralVectorHaar m Q.v)]
  exact integral_smul_nnreal_measure _ _

end ArtinGaloisProofs.a5_l5
