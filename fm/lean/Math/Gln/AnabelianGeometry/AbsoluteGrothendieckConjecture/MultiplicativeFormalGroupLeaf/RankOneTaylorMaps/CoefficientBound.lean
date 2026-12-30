import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.RestrictionCompatibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.ExponentialIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.CoefficientMembership
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.HasseDerivatives.CauchyBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.SpectralNormBound

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Cauchy AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

theorem levelTaylorMap_bound (hp3 : 3 ≤ p) (n : ℕ)
    (hE : ∀ c : Cp, hasseMulTaylor (expMulLog c) =
      C (expMulLog c) * map (C : Cp →+* MvPowerSeries (Fin 1) Cp) (expMulLog c))
    (hS : ∀ g : MvPowerSeries (Fin 1) Cp, hasseMulTaylor (scaledLogSubst p n g) =
      subst (fun _ : Fin 1 => map (C : Cp →+* MvPowerSeries (Fin 1) Cp) (C ((p : Cp) ^ n) * logOneAddSeries))
        (map (scaledLogSubst p n) (addTaylor g)))
    (hkey : ∀ y ∈ (rankOneBase P).A n ⊤,
      (rankOneBase P).snorm y ≤ polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (levelRestriction P n y))
    (x : (rankOneBase P).Ainf) (hx : x ∈ (rankOneBase P).A n ⊤) (I : Fin 1 →₀ ℕ) :
    (rankOneBase P).snorm (coeff I (levelTaylorMap P n x)) ≤ (levelRadius p n)⁻¹ ^ (I 0) * (rankOneBase P).snorm x := by
  obtain ⟨m, rfl⟩ : ∃ m, I = Finsupp.single 0 m := ⟨I 0, (oneVarExponent_apply I).symm⟩
  rw [Finsupp.single_eq_same]
  have hr : 0 < levelRadius p n :=
    Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hr1 : levelRadius p n ≤ 1 := (levelRadius_bounds (Fact.out : p.Prime) n).2.le
  have hmem := levelTaylorMap_mem P n x hx (Finsupp.single 0 m)
  have hk : levelRestriction P n (coeff (Finsupp.single 0 m) (levelTaylorMap P n x)) =
      coeff (Finsupp.single 0 m) (hasseMulTaylor (levelRestriction P n x)) := by
    rw [← map_levelRestriction_levelTaylorMap P n hE hS x, coeff_map]
  have hb := (De'_coeff_bound m hr hr1 (levelRestriction_mem P hp3 n x hx)).2
  calc (rankOneBase P).snorm (coeff (Finsupp.single 0 m) (levelTaylorMap P n x))
      ≤ polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n)
          (levelRestriction P n (coeff (Finsupp.single 0 m) (levelTaylorMap P n x))) := hkey _ hmem
    _ = polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n)
          (coeff (Finsupp.single 0 m) (hasseMulTaylor (levelRestriction P n x))) := by rw [hk]
    _ ≤ (levelRadius p n ^ m)⁻¹ * polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (levelRestriction P n x) := hb
    _ ≤ (levelRadius p n ^ m)⁻¹ * (rankOneBase P).snorm x :=
      mul_le_mul_of_nonneg_left (levelRestriction_snorm_le P hp3 n x hx) (by positivity)
    _ = (levelRadius p n)⁻¹ ^ m * (rankOneBase P).snorm x := by rw [inv_pow]

theorem k_tau_of (hT : scaledLogTaylorFormula p Cp) (n : ℕ) (x : (rankOneBase P).Ainf) :
    map (levelRestriction P n) (levelTaylorMap P n x) = hasseMulTaylor (levelRestriction P n x) :=
  map_levelRestriction_levelTaylorMap P n (expMulLog_addition_formula_of_taylor_formula p (hT 0)) (hT n) x

theorem levelTaylorMap_bound_of (hp3 : 3 ≤ p) (hT : scaledLogTaylorFormula p Cp) (n : ℕ)
    (hkey : ∀ y ∈ (rankOneBase P).A n ⊤,
      (rankOneBase P).snorm y ≤ polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (levelRestriction P n y))
    (x : (rankOneBase P).Ainf) (hx : x ∈ (rankOneBase P).A n ⊤) (I : Fin 1 →₀ ℕ) :
    (rankOneBase P).snorm (coeff I (levelTaylorMap P n x)) ≤ (levelRadius p n)⁻¹ ^ (I 0) * (rankOneBase P).snorm x :=
  levelTaylorMap_bound P hp3 n (expMulLog_addition_formula_of_taylor_formula p (hT 0)) (hT n) hkey x hx I

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps
