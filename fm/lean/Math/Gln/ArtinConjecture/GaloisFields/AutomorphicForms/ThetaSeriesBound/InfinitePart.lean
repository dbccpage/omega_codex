import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSeriesBound.Automorphy
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.ArchimedeanDecay
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.LocalConstancy
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaCentralInvariance
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter
open ArtinGalois.AutomorphicHeckeAnalysis.CuspidalModerateGrowthBound (HasTrivialInfiniteComponents)

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

variable (k) in
def pInf : RamanujanSelberg.Ad k →+* InfiniteAdeleRing k := RingHom.fst _ _
theorem pInf_apply (a : RamanujanSelberg.Ad k) : pInf k a = a.1 := rfl

theorem isFiniteAdelic_iff_map_eq_one (x : RamanujanSelberg.G k N) : HasTrivialInfiniteComponents x ↔ x.val.map (pInf k) = 1 := by
  constructor
  · intro h; ext i j; rw [Matrix.map_apply, Matrix.one_apply]; exact h i j
  · intro h i j
    have := congrFun (congrFun h i) j
    rw [Matrix.map_apply, Matrix.one_apply] at this
    exact this

theorem isFiniteAdelic_mul {x y : RamanujanSelberg.G k N} (hx : HasTrivialInfiniteComponents x) (hy : HasTrivialInfiniteComponents y) : HasTrivialInfiniteComponents (x * y) := by
  refine (isFiniteAdelic_iff_map_eq_one _).2 ?_
  rw [Units.val_mul, Matrix.map_mul, (isFiniteAdelic_iff_map_eq_one _).1 hx, (isFiniteAdelic_iff_map_eq_one _).1 hy, one_mul]

theorem isFiniteAdelic_inv {x : RamanujanSelberg.G k N} (hx : HasTrivialInfiniteComponents x) : HasTrivialInfiniteComponents x⁻¹ := by
  refine (isFiniteAdelic_iff_map_eq_one _).2 ?_
  have h := congrArg (fun m : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k) => m.map (pInf k)) (Units.inv_mul x)
  simp only [Matrix.map_mul, (isFiniteAdelic_iff_map_eq_one _).1 hx, mul_one] at h
  rw [h]; ext i j; simp [Matrix.one_apply]

theorem complexComponent_mul_eq_mul (w : InfinitePlace k) (x y : RamanujanSelberg.G k N) : cI w (x * y) = cI w x * cI w y := by
  let ρ : RamanujanSelberg.Ad k →+* ℂ :=
    (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).toRingHom.comp
    ((Pi.evalRingHom _ w).comp (pInf k))
  have e : ∀ z : RamanujanSelberg.G k N, cI w z = z.val.map ρ := fun z => rfl
  rw [e, e, e, Units.val_mul, Matrix.map_mul]

theorem cI_eq_one_of_Fnt (w : InfinitePlace k) {x : RamanujanSelberg.G k N} (hx : HasTrivialInfiniteComponents x) : cI w x = 1 := by
  ext i j
  simp only [cI, Matrix.map_apply, Matrix.one_apply, hx i j]
  split_ifs
  · exact (congrArg _ (rfl : (1 : InfiniteAdeleRing k) w = 1)).trans (map_one _)
  · exact (congrArg _ (rfl : (0 : InfiniteAdeleRing k) w = 0)).trans (map_zero _)

theorem conj_inf (hstd : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (a : RamanujanSelberg.Ad k) (ha : a.1 = 0) : (g.c a).1 = 0 := by
  funext w
  have h := ArtinGaloisProofs.ArchimedeanLieRegularity.c_inf g.c g.hc.1 g.hc.2 (ArtinGaloisProofs.ArchimedeanLieRegularity.hc0_of hstd g.c g.hc) w a
  rw [ha] at h
  have h0 : ArtinGaloisProofs.ThetaRegularity.arE w ((0 : InfiniteAdeleRing k) w) = 0 := map_zero _
  rw [h0, map_zero] at h
  exact (map_eq_zero_iff _ (ArtinGaloisProofs.ThetaRegularity.arE w).injective).1 h

theorem isFiniteAdelic_bar (hstd : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {x : RamanujanSelberg.G k N} (hx : HasTrivialInfiniteComponents x) : HasTrivialInfiniteComponents (g.bar x) := by
  intro i j
  set d : RamanujanSelberg.Ad k := if i = j then 1 else 0 with hd0
  have hd : g.c d = d := by rw [hd0]; split_ifs <;> simp
  have hd1 : pInf k d = if i = j then 1 else 0 := by rw [hd0]; split_ifs <;> simp
  have h0 : pInf k (x.val i j - d) = 0 := by
    rw [map_sub, pInf_apply, hx i j, hd1, sub_self]
  have h1 := conj_inf hstd g _ h0
  rw [← pInf_apply, map_sub, hd, map_sub, sub_eq_zero, hd1] at h1
  exact h1

end ArtinGaloisProofs.ThetaCentralInvariance
