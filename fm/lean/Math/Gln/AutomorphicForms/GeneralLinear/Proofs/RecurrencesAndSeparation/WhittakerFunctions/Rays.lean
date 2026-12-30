import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.FormsOfClass

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RecurrenceDiagonalRay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem diagonal_mul_blockScalar_comm {R : Type} [CommRing R] (s : Fin n → Rˣ) (t : Rˣ) : dg s * (blockScalarDiagonal 1 t : GL (Fin n) R) = blockScalarDiagonal 1 t * dg s := by
  refine Units.ext ?_
  show Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → WhittakerCoefficientTranslate → ClassAdmissibility.ClassRightTranslate → WhittakerRays.RayIndependentOfCharacter := by
  intro _ hc _ _ _ _ _ hmat co1 _ coc clX k _ _ _ _ v c f α c0
  have C := hc k f.n
  have A1 := co1 k f.n 1
  have Ac := co1 k f.n c
  obtain ⟨d, hd⟩ : ∃ d : G k f.n, d = rat (dc f.n (Units.mk0 c c0)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : G k f.n, x = finitePlaceEmbedding v (gv v d) := ⟨_, rfl⟩
  have gx : gv v x = gv v d := by rw [hx]; exact (C.jF v _).2.1
  obtain ⟨s, hs⟩ : ∃ s, gv v d = dg s := by
    refine ⟨fun i => Units.map (pv v).toMonoidHom (Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 c c0 ^ (f.n - 1 - i.val))), ?_⟩
    rw [hd]
    show GeneralLinearGroup.map (pv v) (GeneralLinearGroup.map (algebraMap k (Ad k)) (dg _)) = _
    rw [((hmat k f.n).map _ _).2.2.1, ((hmat (Ad k) f.n).map _ _).2.2.1]
  have cm : ∀ t, x * finitePlaceEmbedding v (blockScalarDiagonal 1 t) = finitePlaceEmbedding v (blockScalarDiagonal 1 t) * x := fun t => by
    rw [hx, ← map_mul, ← map_mul, hs, diagonal_mul_blockScalar_comm]
  have cc : ∀ (φb : AdelicBoundedContinuous k f.n), IsInvariantRationalUnipotentFromRow f.n ⇑φb → ∀ g, co c 0 ⇑φb g = co 1 0 ⇑φb (d * g) := fun φb hi g => by
    rw [hd]; exact coc k f.n (Units.mk0 c c0) φb hi 0 g
  constructor
  · rintro ⟨hα, φ, hCl, hF, y₀, hy₀, hne⟩
    obtain ⟨φb, rfl⟩ := exists_boundedContinuous_of_class hCl
    have key : ∀ y'' a, x * a = a * x → co 1 0 (fun g => φb (g * x)) (y'' * a) = co c 0 ⇑φb (d⁻¹ * y'' * x * a) := fun y'' a ha => by
      rw [A1.rt, cc φb (cl_inv hCl)]
      congr 1
      rw [mul_assoc y'', ← ha]
      group
    have k1 : ∀ y'', co 1 0 (fun g => φb (g * x)) y'' = co c 0 ⇑φb (d⁻¹ * y'' * x) := fun y'' => by
      have := key y'' 1 (by simp)
      simpa using this
    have vv : ∀ y'', gv v y'' = 1 → gv v (d⁻¹ * y'' * x) = 1 := fun y'' h => by
      rw [map_mul, map_mul, h, gx, map_inv, mul_one, inv_mul_cancel]
    refine ⟨hα, fun g => φb (g * x), clX k f _ x hCl, fun y'' hy'' t j ht => ?_, d * y₀ * x⁻¹, ?_, ?_⟩
    · rw [key y'' _ (cm t), k1]
      exact hF _ (vv y'' hy'') t j ht
    · rw [map_mul, map_mul, hy₀, map_inv, gx, mul_one, mul_inv_cancel]
    · rw [k1]
      convert hne using 2
      group
  · rintro ⟨hα, φ, hCl, hF, y₀, hy₀, hne⟩
    have hCl' := clX k f φ x⁻¹ hCl
    obtain ⟨φb, hb⟩ := exists_boundedContinuous_of_class hCl'
    have cmi : ∀ t, x⁻¹ * finitePlaceEmbedding v (blockScalarDiagonal 1 t) = finitePlaceEmbedding v (blockScalarDiagonal 1 t) * x⁻¹ := fun t => by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, cm, mul_assoc, mul_inv_cancel, mul_one]
    have key : ∀ y a, x⁻¹ * a = a * x⁻¹ → co c 0 (fun g => φ (g * x⁻¹)) (y * a) = co 1 0 φ (d * y * x⁻¹ * a) := fun y a ha => by
      rw [← hb, cc φb (by rw [hb]; exact cl_inv hCl'), hb, A1.rt]
      congr 1
      rw [mul_assoc (d * y), ha]
      group
    have k1 : ∀ y, co c 0 (fun g => φ (g * x⁻¹)) y = co 1 0 φ (d * y * x⁻¹) := fun y => by
      have := key y 1 (by simp)
      simpa using this
    have vv : ∀ y, gv v y = 1 → gv v (d * y * x⁻¹) = 1 := fun y h => by
      rw [map_mul, map_mul, h, map_inv, gx, mul_one, mul_inv_cancel]
    refine ⟨hα, fun g => φ (g * x⁻¹), hCl', fun y hy t j ht => ?_, d⁻¹ * y₀ * x, ?_, ?_⟩
    · rw [key y _ (cmi t), k1]
      exact hF _ (vv y hy) t j ht
    · rw [map_mul, map_mul, hy₀, map_inv, gx, mul_one, inv_mul_cancel]
    · rw [k1]
      convert hne using 2
      group

end GeneralLinearForms.Proofs₂.RecurrenceDiagonalRay
