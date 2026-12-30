import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.OrbitSumInvariant
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k]

theorem unipotentCharacter_mul (g : GlobalChoices k) {N : ℕ} {u v : RamanujanSelberg.G k N} (hu : u ∈ AdelicUpperUnipotent k N) (hv : v ∈ AdelicUpperUnipotent k N) :
    (g.Z N).χ (u * v) = (g.Z N).χ u * (g.Z N).χ v := by
  rw [chi_sd, chi_sd, chi_sd, Units.val_mul, sd_mul (unitriangular_coe_of_mem_UA hu) (unitriangular_coe_of_mem_UA hv), AddChar.map_add_eq_mul, Circle.coe_mul]

theorem chi_rat (g : GlobalChoices k) {N : ℕ} {γ : RamanujanSelberg.G k N} (hγ : γ ∈ RationalGeneralLinear k N) (hu : γ ∈ AdelicUpperUnipotent k N) : (g.Z N).χ γ = 1 := by
  obtain ⟨G, hG, rfl⟩ := exists_unitriangular_of_rational_unipotent hγ hu
  have e : sd ((gQ G : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = algebraMap k (RamanujanSelberg.Ad k) (sd G) := by
    have hGu : IsUnit G := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_eq_one_of_isUnitriangularOverRing (R := k) ⟨hG.1, hG.2⟩]; exact isUnit_one)
    rw [val_adelicOfRational hGu]
    unfold sd
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · exact (map_zero _).symm
  rw [chi_sd, e, ← (g.hψ.1 N), (g.Z N).triv, Circle.coe_one]

theorem integrableOn_partialIntegrand (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (hC : OrbitSumAbsolutelyConverges g Φ) (A : Set (g.RationalSymmetricSpaceModCenter N)) :
    IntegrableOn (fun u : AdelicUpperUnipotent k N => (∑' s : A, Φ (g.act s.1.out.1.1 u.1)) * ((g.Z N).χ u.1)⁻¹) (g.Z N).DU (g.Z N).μU := by
  refine Integrable.mono' hC.2.1 (hC.2.2 A) ?_
  filter_upwards [ae_restrict_mem₀ (g.Z N).fdU.nullMeasurableSet] with u hu
  rw [_root_.norm_mul, norm_inv, chi_norm, inv_one, mul_one]
  set F : g.RationalSymmetricSpaceModCenter N → ℝ := fun s => ‖Φ (g.act s.out.1.1 u.1)‖ with hF
  have h1 : Summable F := hC.1 u hu
  have h2 : ∑' s : A, F s ≤ ∑' s, F s := Summable.tsum_subtype_le (γ := ℝ) F A (fun _ => norm_nonneg _) h1
  exact (norm_tsum_le_tsum_norm (h1.subtype A)).trans h2

theorem rk_inv (g : GlobalChoices k) {N r : ℕ} (hN : 0 < N) (hcc : ∀ x, g.c (g.c x) = x) (Φ : RamanujanSelberg.G k N → ℂ)
    (hZ : ∀ (s : RamanujanSelberg.G k N) (z : kˣ), g.InAdelicSymmetricSpace s → (z : k) * IsCMField.complexConj k z = 1 → Φ (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * s) = Φ s)
    {γ : RamanujanSelberg.G k N} (hγ : γ ∈ RationalGeneralLinear k N) (hu : γ ∈ AdelicUpperUnipotent k N) {u : RamanujanSelberg.G k N} (hu' : u ∈ AdelicUpperUnipotent k N) :
    (∑' s : RkSet g N r, Φ (g.act s.1.out.1.1 (γ * u))) * ((g.Z N).χ (γ * u))⁻¹ =
      (∑' s : RkSet g N r, Φ (g.act s.1.out.1.1 u)) * ((g.Z N).χ u)⁻¹ := by
  rw [orbit_inv g hN hcc Φ hZ hγ hu u, unipotentCharacter_mul g hu hu', chi_rat g hγ hu, one_mul]

theorem countable_rationalUnipotent {N : ℕ} : Countable ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) := by
  have : Countable (Matrix (Fin N) (Fin N) k) := inferInstanceAs (Countable (Fin N → Fin N → k))
  have : Countable (GL (Fin N) k) :=
    Function.Injective.countable (f := fun u : GL (Fin N) k => (u : Matrix (Fin N) (Fin N) k)) Units.val_injective
  have : Countable (RationalGeneralLinear k N) := (Set.countable_range (GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)))).to_subtype
  exact Function.Injective.countable (f := fun x : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N) => (⟨x.1.1, x.2⟩ : RationalGeneralLinear k N))
    (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : RationalGeneralLinear k N => (z : RamanujanSelberg.G k N)) h)))

theorem setInt_fd (g : GlobalChoices k) {N : ℕ} {E : Set (AdelicUpperUnipotent k N)}
    (hE : IsFundamentalDomain ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) E (g.Z N).μU) (f : AdelicUpperUnipotent k N → ℂ)
    (hf : ∀ (γ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) x, f (γ • x) = f x) :
    ∫ x in (g.Z N).DU, f x ∂(g.Z N).μU = ∫ x in E, f x ∂(g.Z N).μU := by
  have := countable_rationalUnipotent (k := k) (N := N)
  have : BorelSpace (AdelicUpperUnipotent k N) := ⟨rfl⟩
  have : (g.Z N).μU.IsMulLeftInvariant := (g.Z N).hU.toIsMulLeftInvariant
  have : MeasurableConstSMul ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) (AdelicUpperUnipotent k N) :=
    ⟨fun c => (continuous_const_mul ((c : AdelicUpperUnipotent k N))).measurable⟩
  have : SMulInvariantMeasure ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) (AdelicUpperUnipotent k N) (g.Z N).μU :=
    ⟨fun c s hs => measure_preimage_mul (g.Z N).μU (c : AdelicUpperUnipotent k N) s⟩
  exact IsFundamentalDomain.setIntegral_eq (g.Z N).fdU hE hf

end ArtinGaloisProofs.RankOrbits
