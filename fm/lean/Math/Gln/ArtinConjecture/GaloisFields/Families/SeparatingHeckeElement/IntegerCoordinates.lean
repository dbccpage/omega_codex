import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.FiniteExtensionIntegers
import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IwasawaCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base}

def zO (c : Coef B) : ℤ_[B.p] →+* c.O :=
  ((algebraMap ℚ_[B.p] (Ql B.p)).comp PadicInt.Coe.ringHom).codRestrict (Oof B c.Ep) fun z => by
    rw [ArtinGaloisProofs.F8R_O.mem_Oof]
    refine ⟨c.Ep.algebraMap_mem _, ?_⟩
    show ‖algebraMap ℚ_[B.p] (Ql B.p) (z : ℚ_[B.p])‖ ≤ 1
    rw [norm_algebraMap']
    exact z.2

theorem inc_padicInt_image {c c' : Coef B} (hc : c.Ep ≤ c'.Ep) (z : ℤ_[B.p]) : Coef.inc hc (zO c z) = zO c' z := rfl

section coords
variable (c : Coef B)

def toE (x : c.O) : c.Ep := ⟨x.1, x.2.1⟩

theorem norm_toE_le_one (x : c.O) : ‖toE c x‖ ≤ 1 := ((ArtinGaloisProofs.F8R_O.mem_Oof).1 x.2).2

def padicBasisCoordinates : c.Ep →ₗ[ℚ_[B.p]] (Fin (Module.finrank ℚ_[B.p] c.Ep) → ℚ_[B.p]) :=
  have := c.fin
  (Module.finBasis ℚ_[B.p] c.Ep).equivFun.toLinearMap

theorem injective_crdE : Function.Injective (padicBasisCoordinates c) := by
  have := c.fin
  exact (Module.finBasis ℚ_[B.p] c.Ep).equivFun.injective

theorem exists_norm_pow_mul_crdE_le_one : ∃ r : ℕ, ∀ x : c.O, ∀ i, ‖(B.p : ℚ_[B.p]) ^ r * padicBasisCoordinates c (toE c x) i‖ ≤ 1 := by
  have := c.fin
  let L : c.Ep →L[ℚ_[B.p]] (Fin (Module.finrank ℚ_[B.p] c.Ep) → ℚ_[B.p]) :=
    ⟨padicBasisCoordinates c, LinearMap.continuous_of_finiteDimensional _⟩
  have hp : ‖(B.p : ℚ_[B.p])‖ < 1 := by
    rw [Padic.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast B.fp.out.one_lt)
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0:ℝ) < ‖L‖ + 1)) hp
  refine ⟨r, fun x i => ?_⟩
  rw [norm_mul, norm_pow]
  have h1 : ‖padicBasisCoordinates c (toE c x) i‖ ≤ ‖L‖ := by
    calc ‖padicBasisCoordinates c (toE c x) i‖ ≤ ‖padicBasisCoordinates c (toE c x)‖ := norm_le_pi_norm _ i
      _ = ‖L (toE c x)‖ := rfl
      _ ≤ ‖L‖ * ‖toE c x‖ := L.le_opNorm _
      _ ≤ ‖L‖ * 1 := by gcongr; exact norm_toE_le_one c x
      _ = ‖L‖ := mul_one _
  have h0 : 0 ≤ ‖L‖ := norm_nonneg _
  calc ‖(B.p : ℚ_[B.p])‖ ^ r * ‖padicBasisCoordinates c (toE c x) i‖ ≤ (‖L‖ + 1)⁻¹ * (‖L‖ + 1) := by
        gcongr
        linarith
    _ = 1 := inv_mul_cancel₀ (by positivity)

theorem coords : ∃ (k : ℕ) (E : Fin k → c.O) (crd : Fin k → (c.O →+ ℤ_[B.p])),
    ∀ x, x = ∑ i, zO c (crd i x) * E i := by
  letI : Algebra ℤ_[B.p] c.O := (zO c).toAlgebra
  obtain ⟨r, hr⟩ := exists_norm_pow_mul_crdE_le_one c
  have hsm : ∀ (z : ℤ_[B.p]) (x : c.O), toE c (z • x) = (z : ℚ_[B.p]) • toE c x := fun z x => by
    apply Subtype.ext
    show ((z • x : c.O) : Ql B.p) = (z : ℚ_[B.p]) • (x : Ql B.p)
    rw [Algebra.smul_def (A := Ql B.p)]
    rfl
  let emb : c.O →ₗ[ℤ_[B.p]] (Fin (Module.finrank ℚ_[B.p] c.Ep) → ℤ_[B.p]) :=
    { toFun := fun x i => ⟨(B.p : ℚ_[B.p]) ^ r * padicBasisCoordinates c (toE c x) i, hr x i⟩
      map_add' := fun x y => by
        funext i; apply PadicInt.ext
        show (B.p : ℚ_[B.p]) ^ r * padicBasisCoordinates c (toE c (x + y)) i =
          (B.p : ℚ_[B.p]) ^ r * padicBasisCoordinates c (toE c x) i + (B.p : ℚ_[B.p]) ^ r * padicBasisCoordinates c (toE c y) i
        rw [show toE c (x + y) = toE c x + toE c y from rfl, map_add, Pi.add_apply, mul_add]
      map_smul' := fun z x => by
        funext i; apply PadicInt.ext
        show (B.p : ℚ_[B.p]) ^ r * padicBasisCoordinates c (toE c (z • x)) i = (z : ℚ_[B.p]) * ((B.p : ℚ_[B.p]) ^ r * padicBasisCoordinates c (toE c x) i)
        rw [hsm, map_smul, Pi.smul_apply, smul_eq_mul]; ring }
  have hinj : Function.Injective emb := by
    intro x y h
    have hp : (B.p : ℚ_[B.p]) ^ r ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 B.fp.out.ne_zero)
    have hc : padicBasisCoordinates c (toE c x) = padicBasisCoordinates c (toE c y) := by
      funext i
      have := congrArg (fun v => ((v i : ℤ_[B.p]) : ℚ_[B.p])) h
      exact mul_left_cancel₀ hp this
    have := injective_crdE c hc
    have h3 : (x : Ql B.p) = y := congrArg (fun e : c.Ep => (e : Ql B.p)) this
    exact Subtype.ext h3
  haveI : Module.Finite ℤ_[B.p] c.O := Module.Finite.of_injective emb hinj
  haveI : Module.IsTorsionFree ℤ_[B.p] c.O := .of_smul_eq_zero fun z x hzx => by
    refine or_iff_not_imp_left.2 fun z0 => ?_
    have h1 : (zO c z) * x = 0 := hzx
    rcases mul_eq_zero.1 h1 with h | h
    · exfalso; apply z0
      have h2 := congrArg Subtype.val h
      have h3 : algebraMap ℚ_[B.p] (Ql B.p) (z : ℚ_[B.p]) = algebraMap ℚ_[B.p] (Ql B.p) 0 := by
        rw [map_zero]; exact h2
      exact PadicInt.ext (by simpa using (algebraMap ℚ_[B.p] (Ql B.p)).injective h3)
    · exact h
  haveI : Module.Free ℤ_[B.p] c.O := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ_[B.p] c.O
  refine ⟨_, fun i => b i, fun i => (b.coord i).toAddMonoidHom, fun x => ?_⟩
  conv_lhs => rw [← b.sum_repr x]
  rfl
end coords

end ArtinGaloisProofs.IwasawaCoefficientChange
