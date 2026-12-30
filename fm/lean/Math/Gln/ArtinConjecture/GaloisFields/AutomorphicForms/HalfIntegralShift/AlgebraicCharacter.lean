import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.HeckeCharacterExists
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AdaptedCharacters.IdeleNormCharacters
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix NumberField.InfinitePlace.Completion Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
variable {K : Type} [Field K] [NumberField K]

def finiteIdeleInclusion : (FiniteAdeleRing (𝓞 K) K)ˣ →* (RamanujanSelberg.Ad K)ˣ :=
  Units.map ({ toFun := fun x => (1, x), map_one' := rfl, map_mul' := fun _ _ => Prod.ext (one_mul _).symm rfl } :
    FiniteAdeleRing (𝓞 K) K →* RamanujanSelberg.Ad K)

def sF : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ where
  toFun u := Units.mk0 ((Real.sqrt (AutomorphicRepresentationsGL.abF u) : ℝ) : ℂ) (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (AutomorphicRepresentationsGL.finiteIdeleNorm_pos₂ _)).ne')
  map_one' := Units.ext (by simp [AutomorphicRepresentationsGL.finiteIdelicNorm_one])
  map_mul' a b := Units.ext (by simp [AutomorphicRepresentationsGL.finiteIdelicNorm_mul, Real.sqrt_mul (AutomorphicRepresentationsGL.finiteIdeleNorm_pos₂ a).le])

def sqrtNormTwistCharacter (ρ : (RamanujanSelberg.Ad K)ˣ →* Circle) : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ :=
  Circle.toUnits.comp (ρ.comp finiteIdeleInclusion) * sF

theorem sqrtNormTwistCharacter_val (ρ : (RamanujanSelberg.Ad K)ˣ →* Circle) (u : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (sqrtNormTwistCharacter ρ u : ℂ) = (ρ (finiteIdeleInclusion u) : ℂ) * (Real.sqrt (AutomorphicRepresentationsGL.abF u) : ℝ) := rfl

variable [IsTotallyComplex K]

theorem infinityTypeCharacter_finiteIdeleInclusion (k : InfinitePlace K → ℤ) (u : (FiniteAdeleRing (𝓞 K) K)ˣ) : infinityTypeCharacter k (finiteIdeleInclusion u) = 1 := by
  rw [infinityTypeCharacter_val]
  refine Finset.prod_eq_one fun w _ => ?_
  have h : eu w (finiteIdeleInclusion u) = 1 := Units.ext (by
    show ringEquivComplexOfIsComplex (cx w) (1 : w.Completion) = 1
    exact map_one _)
  rw [h, map_one, _root_.one_zpow]

theorem sqrtNormTwistCharacter_eq_one_of_congruent {ℓ : ℕ} {k : InfinitePlace K → ℤ} {ρ : (RamanujanSelberg.Ad K)ˣ →* Circle} (hρ : ∀ a ∈ G0 ℓ, ρ a = infinityTypeCharacter k a)
    (u : (FiniteAdeleRing (𝓞 K) K)ˣ) (h : ∀ v, fv v (finiteIdeleInclusion u) ∈ UnitsCongruentOne₂ ℓ v) : sqrtNormTwistCharacter ρ u = 1 := by
  refine Units.ext ?_
  have ha : AutomorphicRepresentationsGL.abF u = 1 := by
    unfold AutomorphicRepresentationsGL.abF
    refine finprod_eq_one_of_forall_eq_one fun v => ?_
    have h1 := (h v).1
    show ‖((fv v (finiteIdeleInclusion u) : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ = 1
    refine le_antisymm (Valued.toNormedField.norm_le_one_iff.2 h1.le) ?_
    rw [Valued.toNormedField.one_le_norm_iff]; exact h1.ge
  rw [sqrtNormTwistCharacter_val, hρ _ (mem_G0.2 h), infinityTypeCharacter_finiteIdeleInclusion, ha]
  simp

theorem sqrtNormTwistCharacter_principal_mul_eq_one {ℓ : ℕ} {k : InfinitePlace K → ℤ} {ρ : (RamanujanSelberg.Ad K)ˣ →* Circle} (hρ : ∀ a ∈ G0 ℓ, ρ a = infinityTypeCharacter k a)
    (hk : ArtinGalois.Fam.F8B_hk2.IsUnitaryHeckeCharacter₆ ρ) (y : Kˣ) :
    (sqrtNormTwistCharacter ρ (Units.map (algebraMap K (FiniteAdeleRing (𝓞 K) K)).toMonoidHom y) : ℂ) *
      ((infinityTypeCharacter k (pr y) : ℂ) * (∏ w : InfinitePlace K, ‖w.embedding (y : K)‖ : ℝ)) = 1 := by
  set u := Units.map (algebraMap K (FiniteAdeleRing (𝓞 K) K)).toMonoidHom y with hu
  set a := pr y * (finiteIdeleInclusion u)⁻¹ with hadef
  have ha : a ∈ G0 ℓ := mem_G0.2 fun v => by
    have : fv v a = 1 := by
      rw [hadef, map_mul, map_inv, mul_inv_eq_one]
      exact Units.ext rfl
    rw [this]; exact one_mem _
  have e := hρ a ha
  rw [hadef, map_mul, map_inv, hk.2, one_mul, map_mul, map_inv, infinityTypeCharacter_finiteIdeleInclusion, inv_one, mul_one] at e
  have n := ArtinGaloisProofs.IdeleNormCharacters₂.ideleNorm_algebraMap_eq_one (F := K) y
  unfold ArtinGaloisProofs.IdeleNormCharacters₂.nA at n
  have p : ∏ w : InfinitePlace K, ‖(pr y : RamanujanSelberg.Ad K).1 w‖ ^ w.mult = (∏ w : InfinitePlace K, ‖w.embedding (y : K)‖) ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [InfinitePlace.norm_embedding_eq, InfinitePlace.mult_isComplex ⟨w, cx w⟩]
    exact congrArg (· ^ 2) (InfinitePlace.Completion.norm_coe w _)
  have f : ArtinGaloisProofs.IdeleNormCharacters₂.fin (pr y) = u := Units.ext rfl
  rw [p, f] at n
  have s : Real.sqrt (AutomorphicRepresentationsGL.abF u) * ∏ w : InfinitePlace K, ‖w.embedding (y : K)‖ = 1 := by
    rw [← Real.sqrt_sq (Finset.prod_nonneg fun w _ => norm_nonneg (w.embedding (y : K))),
      ← Real.sqrt_mul (AutomorphicRepresentationsGL.finiteIdeleNorm_pos₂ _).le, mul_comm, n, Real.sqrt_one]
  rw [sqrtNormTwistCharacter_val, ← e, mul_mul_mul_comm, ← Complex.ofReal_mul, s, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero _)]
  simp

end ArtinGaloisProofs.HalfIntegralShiftReduction
