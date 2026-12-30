import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ExponentialChart
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FirstOrderOperators
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.ClosedFormPrimitive₂
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem twc_mul_of_phi {ι : D.K →+* ℂ} (h : Phi D j ι) (x y : RamanujanSelberg.G D.K D.N) :
    twistedInfiniteCoordinate D j ι (x * y) = twistedInfiniteCoordinate D j ι x * twistedInfiniteCoordinate D j ι y := by
  unfold twistedInfiniteCoordinate; rw [if_pos h, if_pos h, if_pos h, map_mul]

def inf : RamanujanSelberg.G D.K D.N →* (xPT D j → GL (Fin D.N) ℂ) where
  toFun x a := twistedInfiniteCoordinate D j a.e x
  map_one' := by funext a; unfold twistedInfiniteCoordinate; split_ifs <;> simp
  map_mul' x y := by funext a; exact twc_mul_of_phi D j (show EmbeddingsInPhi D j from a).2 x y

theorem inf_apply (x : RamanujanSelberg.G D.K D.N) (a : xPT D j) : inf D j x a = twistedInfiniteCoordinate D j a.e x := rfl

theorem eU_val_eq_exp (A : Matrix (Fin D.N) (Fin D.N) ℂ) : ((eU D A : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp A :=
  Classical.epsilon_spec (p := fun u : GL (Fin D.N) ℂ => (u : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp A)
    ⟨(Matrix.isUnit_exp A).unit, rfl⟩

theorem finP_val (h : RamanujanSelberg.G D.K D.N) (a b : Fin D.N) : (adelicFinitePart D h).val a b = (h.val a b).2 := rfl

theorem finP_eq_one_iff {h : RamanujanSelberg.G D.K D.N} : adelicFinitePart D h = 1 ↔ ∀ a b, (h.val a b).2 = if a = b then 1 else 0 := by
  constructor
  · intro e a b; rw [← finP_val, e]; simp [Matrix.one_apply]
  · intro e; ext a b; rw [finP_val, e]; simp [Matrix.one_apply]

end ArtinGaloisProofs.ClosedFormPrimitive₂

namespace ArtinGaloisProofs.ClosedFormPrimitive₂
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (hC : ChartP)
include hC

def sec (f : FiniteAdelicGL₁₁ D) (g : xPT D j → GL (Fin D.N) ℂ) : RamanujanSelberg.G D.K D.N := Classical.choose ((hC D j).2.2.2.1 f g)

theorem sec_fin (f : FiniteAdelicGL₁₁ D) (g : xPT D j → GL (Fin D.N) ℂ) : adelicFinitePart D (sec D j hC f g) = f :=
  (Classical.choose_spec ((hC D j).2.2.2.1 f g)).1

theorem sec_inf (f : FiniteAdelicGL₁₁ D) (g : xPT D j → GL (Fin D.N) ℂ) : inf D j (sec D j hC f g) = g :=
  funext fun a => (Classical.choose_spec ((hC D j).2.2.2.1 f g)).2 a

theorem uniq {x y : RamanujanSelberg.G D.K D.N} (h1 : adelicFinitePart D x = adelicFinitePart D y) (h2 : inf D j x = inf D j y) : x = y :=
  (hC D j).2.2.1 x y h1 fun ι hι => congrFun h2 (show xPT D j from (⟨ι, hι⟩ : EmbeddingsInPhi D j))

theorem decomp (x : RamanujanSelberg.G D.K D.N) : x = sec D j hC (adelicFinitePart D x) 1 * sec D j hC 1 (inf D j x) :=
  uniq D j hC (by rw [map_mul, sec_fin, sec_fin, mul_one]) (by rw [map_mul, sec_inf, sec_inf, one_mul])

theorem sec_mul (g g' : xPT D j → GL (Fin D.N) ℂ) : sec D j hC 1 (g * g') = sec D j hC 1 g * sec D j hC 1 g' :=
  uniq D j hC (by simp only [map_mul, sec_fin, mul_one]) (by simp only [map_mul, sec_inf])

theorem ex_fin (Y : RealLieAlgebraCoordinates D j) : adelicFinitePart D (ex D j Y) = 1 := (finP_eq_one_iff D).2 ((hC D j).2.2.2.2 Y).1

omit hC in
theorem rl_apply_e (Y : RealLieAlgebraCoordinates D j) (a : xPT D j) : rl D j Y a.e = Matrix.of (Y a) := by
  have h : Phi D j a.e := (show EmbeddingsInPhi D j from a).2
  unfold rl; rw [dif_pos h]; rfl

theorem inf_ex (Y : RealLieAlgebraCoordinates D j) : inf D j (ex D j Y) = xExp D j Y := by
  funext a
  apply Units.ext
  rw [inf_apply, ((hC D j).2.2.2.2 Y).2, xExp, eU_val_eq_exp]
  exact congrArg NormedSpace.exp (rl_apply_e D j Y a)

theorem ex_eq (Y : RealLieAlgebraCoordinates D j) : ex D j Y = sec D j hC 1 (xExp D j Y) :=
  uniq D j hC (by rw [ex_fin D j hC, sec_fin]) (by rw [inf_ex D j hC, sec_inf])

end ArtinGaloisProofs.ClosedFormPrimitive₂
