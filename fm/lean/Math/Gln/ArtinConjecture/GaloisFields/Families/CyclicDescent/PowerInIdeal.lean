import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.Hypotheses
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtensionData
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_l5
open ArtinGalois.ReciprocityTheoremAssembly

theorem etale_tr {R R' A A' : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A'] [Algebra R A]
    [Algebra R' A'] (e : R ≃+* R') (f : A ≃+* A') (hf : ∀ r, f (algebraMap R A r) = algebraMap R' A' (e r))
    (Q : Ideal A) [Q.IsPrime] (h : Algebra.IsEtaleAt R' (Q.comap f.symm.toRingHom)) : Algebra.IsEtaleAt R Q := by
  set Q' := Q.comap f.symm.toRingHom with hQ'
  have hM : Q.primeCompl.map f.toMonoidHom = Q'.primeCompl := by
    ext x
    simp only [Submonoid.mem_map, Ideal.primeCompl, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_compl_iff,
      SetLike.mem_coe, hQ', Ideal.mem_comap]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro hx
      exact ⟨f.symm x, hx, by simp⟩
  let g : Localization.AtPrime Q ≃+* Localization.AtPrime Q' :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime Q) (Localization.AtPrime Q') f hM
  letI iR : Algebra R R' := e.toRingHom.toAlgebra
  letI iL : Algebra R (Localization.AtPrime Q') :=
    ((algebraMap R' (Localization.AtPrime Q')).comp e.toRingHom).toAlgebra
  haveI : IsScalarTower R R' (Localization.AtPrime Q') := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FormallyEtale R R' :=
    Algebra.FormallyEtale.of_equiv (R := R) (A := R) (AlgEquiv.ofRingEquiv (f := e) (fun _ => rfl))
  haveI : Algebra.FormallyEtale R' (Localization.AtPrime Q') := h
  haveI : Algebra.FormallyEtale R (Localization.AtPrime Q') := Algebra.FormallyEtale.comp R R' _
  refine Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f := g.symm) ?_)
  intro r
  apply g.injective
  rw [RingEquiv.apply_symm_apply, IsScalarTower.algebraMap_apply R A (Localization.AtPrime Q),
    IsLocalization.ringEquivOfRingEquiv_eq, hf, ← IsScalarTower.algebraMap_apply]
  rfl

theorem eq_of_comap {p : ℕ} [Fact p.Prime] {D : Setting p} {k : PadicCoefficientRing₂ p} {m : ℕ} (X : Fam D k m) (Q₀ Q : Ideal X.T)
    [Q₀.IsPrime] (hle : Q₀ ≤ Q) (h : Q₀.comap (algebraMap (WeightAlgebra k m) X.T) = Q.comap (algebraMap (WeightAlgebra k m) X.T)) :
    Q₀ = Q := by
  obtain ⟨-, -, -, hfin, -⟩ := X.cover
  haveI : Module.Finite (WeightAlgebra k m) X.T := hfin
  haveI : Algebra.IsIntegral (WeightAlgebra k m) X.T := Algebra.IsIntegral.of_finite _ _
  by_contra hne
  have h2 := CompatibilityTheory.Ideal.IsIntegral.comap_lt_comap (R := WeightAlgebra k m) (lt_of_le_of_ne hle hne)
  rw [h] at h2
  exact lt_irrefl _ h2

theorem pow_mem_span {O σ : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (f : MvPowerSeries σ O)
    (hf : MvPowerSeries.map (residue O) f = 0) (a : O) (ha : a ≠ 0) :
    ∃ N : ℕ, f ^ N ∈ Ideal.span {MvPowerSeries.C a} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hc : ∀ m, ∃ g : O, g * ϖ = MvPowerSeries.coeff m f := by
    intro m
    have h1 : residue O (MvPowerSeries.coeff m f) = 0 := by
      have := congrArg (MvPowerSeries.coeff m) hf
      simpa [MvPowerSeries.coeff_map] using this
    rw [IsLocalRing.residue_eq_zero_iff, hϖ.maximalIdeal_eq] at h1
    exact Ideal.mem_span_singleton'.mp h1
  choose g hg using hc
  let G : MvPowerSeries σ O := fun m => g m
  have hfG : f = MvPowerSeries.C ϖ * G := by
    ext m
    rw [MvPowerSeries.coeff_C_mul, ← hg m, mul_comm]
    rfl
  refine ⟨n, Ideal.mem_span_singleton'.mpr ⟨MvPowerSeries.C (↑u⁻¹ : O) * G ^ n, ?_⟩⟩
  rw [hfG, mul_pow, ← map_pow, hu]
  have hu1 : (↑u⁻¹ : O) * ↑u = 1 := by simp
  calc MvPowerSeries.C (↑u⁻¹ : O) * G ^ n * MvPowerSeries.C (↑u * ϖ ^ n)
      = MvPowerSeries.C ((↑u⁻¹ : O) * ↑u) * (MvPowerSeries.C (ϖ ^ n) * G ^ n) := by
        simp only [map_mul]; ring
    _ = MvPowerSeries.C (ϖ ^ n) * G ^ n := by rw [hu1, map_one, one_mul]

end ArtinGaloisProofs.rk_l5
