import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.OneParameterSubgroup
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.Statement
set_option autoImplicit false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceDerivativeRegularity
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicAnalyticInputs DworkFamily.St

theorem localComponent_mul_oneParameterSubgroup {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (w : RamanujanSelberg.Pl k) (b : LieAlgebraBasisIndex k r) (s : ℝ)
    (x : RamanujanSelberg.G k r) : cpt w (x * ec b s) = cpt w x := by
  rw [map_mul]
  suffices h : cpt w (ec b s) = 1 by rw [h, mul_one]
  ext i j
  simp [cpt, coe_ec_eq_one_add_map_exp_sub_one, Matrix.one_apply]
  rfl

theorem absDetAtPlace_mul_oneParameterSubgroup {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (b : LieAlgebraBasisIndex k r) (s : ℝ) (x : RamanujanSelberg.G k r)
    (v : (ArtinGalois.PW.places k).V) : avF (x * ec b s) v = avF x v := by
  unfold avF localAbsDet; simp only [localComponent_mul_oneParameterSubgroup]

theorem der_slice {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (M : ℝ)
    (t : ValuationSlice k) : ∀ (d : List (LieAlgebraBasisIndex k r)) (y : RamanujanSelberg.G k r), der d (slice g N r Φ M t) y =
      if (∀ v, avF y v = RamanujanSelberg.q v.1 ^ (-t v)) then der d (fun a => g.H N r Φ ab a * (ab a : ℂ) ^ (M : ℂ)) y else 0
  | [], y => rfl
  | b :: d, y => by
    rw [der_cons, der_cons]
    have e : (fun s : ℝ => der d (slice g N r Φ M t) (y * ec b s)) = fun s =>
        if (∀ v, avF y v = RamanujanSelberg.q v.1 ^ (-t v)) then
          der d (fun a => g.H N r Φ ab a * (ab a : ℂ) ^ (M : ℂ)) (y * ec b s) else 0 := by
      funext s; rw [der_slice g N r Φ M t d]; simp only [absDetAtPlace_mul_oneParameterSubgroup]
    rw [e]; split_ifs <;> simp


end ArtinGaloisProofs.SliceDerivativeRegularity
