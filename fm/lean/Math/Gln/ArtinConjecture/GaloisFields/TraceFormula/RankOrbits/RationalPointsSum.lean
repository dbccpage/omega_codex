import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.OuterIntegral
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k]

theorem iota_inj {r : ℕ} : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin r) (algebraMap k (RamanujanSelberg.Ad k))) := by
  intro a b h
  refine Units.ext (Matrix.ext fun i j => NumberField.AdeleRing.algebraMap_injective (𝓞 k) k ?_)
  have := congrArg (fun x : RamanujanSelberg.G k r => (x : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j) h
  simpa [GeneralLinearGroup.map_apply] using this

def rationalPointsEquiv (r : ℕ) : GL (Fin r) k ≃ RationalGeneralLinear k r :=
  Equiv.ofBijective (fun a => ⟨Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) a, a, rfl⟩)
    ⟨fun a b h => iota_inj (congrArg Subtype.val h), fun x => by obtain ⟨a, ha⟩ := x.2; exact ⟨a, Subtype.ext ha⟩⟩

theorem map_algebraMap_eq_gQ {r : ℕ} (U : GL (Fin r) k) :
    Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) U = gQ (U : Matrix (Fin r) (Fin r) k) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [val_adelicOfRational (Units.isUnit U), GeneralLinearGroup.map_apply, map_apply]

def RationalPointsSumFunction (g : GlobalChoices k) (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (x₁ : AdelicUpperUnipotent k r) (y : RamanujanSelberg.G k r) : ℂ :=
  if y ∈ AdelicUpperUnipotent k r then (∑' a : GL (Fin r) k, g.H N r Φ ab ((g.bar y)⁻¹ *
    Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) a * (x₁ : RamanujanSelberg.G k r))) *
      (((g.Z r).χ x₁)⁻¹ * ((g.Z r).χ y)⁻¹) else 0

theorem FC_rational_unipotent_mul (g : GlobalChoices k) {N r : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (x₁ : AdelicUpperUnipotent k r) (γ : RamanujanSelberg.G k r) (hγ : γ ∈ RationalGeneralLinear k r)
    (hu : γ ∈ AdelicUpperUnipotent k r) (y : RamanujanSelberg.G k r) : RationalPointsSumFunction g N r Φ x₁ (γ * y) = RationalPointsSumFunction g N r Φ x₁ y := by
  unfold RationalPointsSumFunction
  by_cases hy : y ∈ AdelicUpperUnipotent k r
  · rw [if_pos ((AdelicUpperUnipotent k r).mul_mem hu hy), if_pos hy, unipotentCharacter_mul g hu hy, chi_rat g hγ hu, one_mul]
    congr 1
    obtain ⟨G, hG, rfl⟩ := exists_unitriangular_of_rational_unipotent hγ hu
    have hGu : IsUnit G := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_eq_one_of_isUnitriangularOverRing (R := k) ⟨hG.1, hG.2⟩]; exact isUnit_one)
    set U : GL (Fin r) k := (isUnit_cbar_of_isUnit hGu).unit with hU
    have hbU : g.bar (gQ G) = Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) U := by
      rw [bar_gQ_eq_gQ_cbar g hGu, map_algebraMap_eq_gQ]; rfl
    rw [← (Equiv.mulLeft U).tsum_eq]
    refine tsum_congr fun a => ?_
    congr 1
    rw [bar_mul_g, hbU, Equiv.coe_mulLeft, map_mul]
    group
  · have : γ * y ∉ AdelicUpperUnipotent k r := fun e => hy (by simpa using (AdelicUpperUnipotent k r).mul_mem ((AdelicUpperUnipotent k r).inv_mem hu) e)
    rw [if_neg this, if_neg hy]

theorem x1_step (hCD : ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.ConjugationPreservesUnipotentIntegral) (g : GlobalChoices k) {N r : ℕ} (hcc : ∀ x, g.c (g.c x) = x) (Φ : RamanujanSelberg.G k N → ℂ)
    (x₁ : AdelicUpperUnipotent k r) (hint : IntegrableOn (fun y : AdelicUpperUnipotent k r => HS g N r Φ (x₁, y)) (g.Z r).DU (g.Z r).μU) :
    ∫ y in (g.Z r).DU, HS g N r Φ (x₁, y) ∂(g.Z r).μU =
      (∫ u in (g.Z r).DU, (∑' a : RationalGeneralLinear k r, g.H N r Φ ab ((u : RamanujanSelberg.G k r)⁻¹ * a.1 * ((x₁ : RamanujanSelberg.G k r) * 1))) *
        (g.Z r).χ u ∂(g.Z r).μU) * ((g.Z r).χ x₁)⁻¹ := by
  have hFC : ∀ y : AdelicUpperUnipotent k r, RationalPointsSumFunction g N r Φ x₁ y = HS g N r Φ (x₁, y) := by
    intro y
    unfold RationalPointsSumFunction HS
    rw [if_pos y.2, tsum_mul_right]
  have hintF : IntegrableOn (fun u : AdelicUpperUnipotent k r => RationalPointsSumFunction g N r Φ x₁ u) (g.Z r).DU (g.Z r).μU := by
    simp_rw [hFC]; exact hint
  obtain ⟨-, h⟩ := hCD k g r hcc (RationalPointsSumFunction g N r Φ x₁) (fun γ hγ hu y => FC_rational_unipotent_mul g Φ x₁ γ hγ hu y) hintF
  have h' : ∫ u in (g.Z r).DU, RationalPointsSumFunction g N r Φ x₁ (g.bar (u : RamanujanSelberg.G k r)) ∂(g.Z r).μU =
      ∫ u in (g.Z r).DU, RationalPointsSumFunction g N r Φ x₁ u ∂(g.Z r).μU := h
  calc ∫ y in (g.Z r).DU, HS g N r Φ (x₁, y) ∂(g.Z r).μU
      = ∫ u in (g.Z r).DU, RationalPointsSumFunction g N r Φ x₁ u ∂(g.Z r).μU := by simp_rw [hFC]
    _ = ∫ u in (g.Z r).DU, RationalPointsSumFunction g N r Φ x₁ (g.bar (u : RamanujanSelberg.G k r)) ∂(g.Z r).μU := h'.symm
    _ = ∫ u in (g.Z r).DU, (∑' a : RationalGeneralLinear k r, g.H N r Φ ab ((u : RamanujanSelberg.G k r)⁻¹ * a.1 * ((x₁ : RamanujanSelberg.G k r) * 1))) *
          (g.Z r).χ u * ((g.Z r).χ x₁)⁻¹ ∂(g.Z r).μU := by
        congr 1
        funext u
        unfold RationalPointsSumFunction
        rw [if_pos (bar_mem g u), bar_bar_g g hcc, chi_bar g hcc, inv_inv, mul_one,
          ← (rationalPointsEquiv (k := k) r).tsum_eq (fun a : RationalGeneralLinear k r => g.H N r Φ ab ((u : RamanujanSelberg.G k r)⁻¹ * a.1 * (x₁ : RamanujanSelberg.G k r)))]
        rw [mul_comm ((g.Z r).χ x₁)⁻¹, ← mul_assoc]
        rfl
    _ = _ := integral_mul_const _ _

end ArtinGaloisProofs.RankOrbits
