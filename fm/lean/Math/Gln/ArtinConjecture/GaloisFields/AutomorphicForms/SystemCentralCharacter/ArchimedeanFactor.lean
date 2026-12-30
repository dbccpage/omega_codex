import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.ArchimedeanScalar
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Matrix MeasureTheory
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SystemCentralCharacter
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Cen2

variable {k : Fld} [NumberField k] [IsCMField k]

def evI (w : InfinitePlace k) : RamanujanSelberg.Ad k →+* ℂ :=
  (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).toRingHom.comp
    ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))

theorem archComponent_eq_map_evalInfinite {N : ℕ} (w : InfinitePlace k) (s : RamanujanSelberg.G k N) : cI w s = s.val.map (evI w) := rfl

theorem archComponent_mul₂ {N : ℕ} (w : InfinitePlace k) (x y : RamanujanSelberg.G k N) : cI w (x * y) = cI w x * cI w y := by
  rw [archComponent_eq_map_evalInfinite, archComponent_eq_map_evalInfinite, archComponent_eq_map_evalInfinite, Units.val_mul, Matrix.map_mul]

theorem archComponent_one {N : ℕ} (w : InfinitePlace k) : cI w (1 : RamanujanSelberg.G k N) = 1 := by
  rw [archComponent_eq_map_evalInfinite, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem evalInfinite_conj (g : GlobalChoices k) (w : InfinitePlace k) (a : RamanujanSelberg.Ad k) : evI w (g.c a) = conj (evI w a) :=
  c_inf g a w (IsTotallyComplex.isComplex w)

theorem archComponent_bar_eq_map_conj (g : GlobalChoices k) {N : ℕ} (w : InfinitePlace k) (x : RamanujanSelberg.G k N) : cI w (g.bar x) = (cI w x).map conj := by
  ext i j
  rw [archComponent_eq_map_evalInfinite, archComponent_eq_map_evalInfinite]
  simp only [Matrix.map_apply, GlobalChoices.bar]
  exact evalInfinite_conj g w _

theorem cI_dia_eq_scalar {N : ℕ} (w : InfinitePlace k) (z : (RamanujanSelberg.Ad k)ˣ) :
    cI w (RamanujanSelberg.blockScalarDiagonal N z) = Matrix.scalar (Fin N) (evI w z.val) := by
  rw [archComponent_eq_map_evalInfinite, scalar_val_eq_matrix_scalar, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_map (map_zero _)]

theorem archComponent_act_scalarGL (g : GlobalChoices k) {N : ℕ} (w : InfinitePlace k) (s : RamanujanSelberg.G k N) (z : (RamanujanSelberg.Ad k)ˣ) :
    cI w (g.act s (RamanujanSelberg.blockScalarDiagonal N z)) = ((evI w z.val)⁻¹ * conj (evI w z.val)) • cI w s := by
  unfold GlobalChoices.act
  rw [archComponent_mul₂, archComponent_mul₂, scalarGL_inv, archComponent_bar_eq_map_conj, cI_dia_eq_scalar, cI_dia_eq_scalar, map_units_inv]
  rw [Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_map (map_zero _), ← Matrix.smul_eq_diagonal_mul,
    ← Matrix.smul_eq_mul_diagonal, smul_smul, mul_comm]

theorem archComponent_mul_map_conj_eq_one (g : GlobalChoices k) {N : ℕ} {s : RamanujanSelberg.G k N} (hs : g.InAdelicSymmetricSpace s) (w : InfinitePlace k) :
    cI w s * (cI w s).map conj = 1 := by
  have h := congrArg (cI w) hs
  rw [archComponent_mul₂, archComponent_bar_eq_map_conj, archComponent_one] at h
  exact h

theorem evalInfinite_unit_ne_zero (w : InfinitePlace k) (z : (RamanujanSelberg.Ad k)ˣ) : evI w z.val ≠ 0 :=
  (Units.map (evI w).toMonoidHom z).ne_zero

theorem arch_act (g : GlobalChoices k) {N : ℕ} {l : (k →+* ℂ) → Multiset ℤ} {κ : ℕ} {Φa : RamanujanSelberg.G k N → ℂ} (h : Arch l κ Φa)
    (z : (RamanujanSelberg.Ad k)ˣ) (s : RamanujanSelberg.G k N) (hs : g.InAdelicSymmetricSpace s) :
    Φa (g.act s (RamanujanSelberg.blockScalarDiagonal N z)) = (∏ w : InfinitePlace k, Complex.exp ((Complex.log (evI w z.val) -
      conj (Complex.log (evI w z.val))) * ((l w.embedding).map (fun a : ℤ => (a : ℂ))).sum)) * Φa s := by
  obtain ⟨x0, Φ, v, hΦ, hw⟩ := h
  rw [hΦ, hΦ, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  obtain ⟨⟨m, -, hm, hps⟩, -, -, ⟨μ, -, -, hint⟩, -⟩ := hw w
  have key := arch_scalar (Φ w) (v w) m hps μ hint (cI w s) (archComponent_mul_map_conj_eq_one g hs w) (Complex.log (evI w z.val))
  rw [Complex.exp_log (evalInfinite_unit_ne_zero w z)] at key
  rw [archComponent_act_scalarGL, key]
  congr 2
  rw [← hm, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
  rfl

end ArtinGaloisProofs.SystemCentralCharacter
