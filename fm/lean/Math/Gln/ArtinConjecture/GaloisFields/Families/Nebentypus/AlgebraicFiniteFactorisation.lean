import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.NormProduct
import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.CohomologyEmbedding
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.IntegralStability
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowestWeightNebentypus
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGaloisProofs.NebentypusWeightPart

variable {B : Base} {D : Datum B}

def eW (w : RamanujanSelberg.Pl D.K) : ℤ := if Str D w then 1 else -1

def NebentypusAlgebraicPart (χ : Arith D) (w : RamanujanSelberg.Pl D.K) (g : GL (Fin D.N) (w.adicCompletion D.K)) : Ql B.p :=
  ∏ᶠ σ : {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ},
    σ.1 (lowerBlockDet D (D.N - 1) g) ^ ((χ.m (rs D.hFK (σ.1.comp (algebraMap D.K (w.adicCompletion D.K)))) : ℤ) * eW w)

def Psi (χ : Arith D) {w : RamanujanSelberg.Pl D.K} (h : ∃ v : D.P, PlaceLiesAbove w v.1) (g : GL (Fin D.N) (w.adicCompletion D.K)) : Ql B.p :=
  (χ.χ h.choose (yE h g) : Ql B.p)

theorem finprod_zpow_eq {α : Type} [Finite α] (f : α → Ql B.p) (n : ℤ) : (∏ᶠ i, f i) ^ n = ∏ᶠ i, f i ^ n := by
  letI := Fintype.ofFinite α
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, Finset.prod_zpow]

theorem mu_local_eq_psi_pow_mul_inv (χ : Arith D) {w : RamanujanSelberg.Pl D.K} (h : ∃ v : D.P, PlaceLiesAbove w v.1) {cc : ℕ} (hc : 1 ≤ cc)
    {g : GL (Fin D.N) (w.adicCompletion D.K)} (hg : g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) (hgi : g⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) :
    (χ.μ (NebentypusLocalFactor h g) : Ql B.p) = Psi χ h g ^ eW w * (NebentypusAlgebraicPart χ w g)⁻¹ := by
  have hy := eps_spec ArtinGalois.Fam.locNorm_holds h hc hg hgi
  rw [← lowerBlockDet_eq_last_diagonal_entry g] at hy
  haveI := finite_Emb (D := D) h.choose.1
  haveI := finite_continuous_embeddings (D := D) w
  have hN := normProd (D := D) h.choose_spec (fun t => -(χ.m t : ℤ) * eW w) hy
  unfold NebentypusLocalFactor
  rw [map_zpow, Units.val_zpow_eq_zpow_val, χ.eq h.choose (yE h g), mul_zpow, finprod_zpow_eq]
  congr 1
  simp only [eW] at hN
  simp only [← zpow_mul]
  rw [hN, NebentypusAlgebraicPart, ← finprod_inv_distrib]
  refine finprod_congr fun σ => ?_
  simp only [eW]
  rw [← zpow_neg, neg_mul]

theorem In_h {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) : ∃ v : D.P, PlaceLiesAbove w v.1 := by
  obtain ⟨v, hv, hov⟩ := hw; exact ⟨⟨v, hv⟩, hov⟩

def NebentypusFinitePartAt (χ : Arith D) (u : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) : Ql B.p :=
  if h : ∃ v : D.P, PlaceLiesAbove w v.1 then Psi χ h (atW D w u) ^ eW w else 1

theorem J_of_levelSubgroup {cc : ℕ} (hcc : 1 ≤ cc) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D 0 cc) {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) :
    atW D w u ∈ BlockCongruenceSubgroup D w (D.N - 1) cc ∧ (atW D w u)⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := by
  have hset := (ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds B D 0 cc hcc).1
  have hu' : u ∈ LevelSubgroupConditions D 0 cc := by rw [← hset]; exact hu
  have hui : u⁻¹ ∈ LevelSubgroupConditions D 0 cc := by rw [← hset]; exact inv_mem hu
  refine ⟨(hu' w).2.1 hw, ?_⟩
  rw [← map_inv]; exact (hui w).2.1 hw

theorem mu_nebentypus_eq_prod (χ : Arith D) {cc : ℕ} (hcc : 1 ≤ cc) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D 0 cc) :
    (χ.μ (normDetCharacter D u) : Ql B.p) =
      (∏ᶠ (w) (_ : D.LiesAbovePlaceSet₂ D.P w), NebentypusFinitePartAt χ u w) * (∏ᶠ (w) (_ : D.LiesAbovePlaceSet₂ D.P w), NebentypusAlgebraicPart χ w (atW D w u))⁻¹ := by
  rw [normDetCharacter_eq]
  have e1 := MonoidHom.map_finprod_mem (s := {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ D.P w})
    (fun w => if h : ∃ v : D.P, PlaceLiesAbove w v.1 then NebentypusLocalFactor h (atW D w u) else 1) ((Units.coeHom (Ql B.p)).comp χ.μ) finite_In
  simp only [MonoidHom.comp_apply, Units.coeHom_apply] at e1
  have e2 : (∏ᶠ w ∈ {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ D.P w}, NebentypusFinitePartAt χ u w) *
      (∏ᶠ w ∈ {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ D.P w}, NebentypusAlgebraicPart χ w (atW D w u))⁻¹ =
      ∏ᶠ w ∈ {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ D.P w}, NebentypusFinitePartAt χ u w * (NebentypusAlgebraicPart χ w (atW D w u))⁻¹ := by
    rw [← finprod_mem_inv_distrib _ finite_In, ← finprod_mem_mul_distrib finite_In]
  refine e1.trans (Eq.trans ?_ e2.symm)
  refine finprod_mem_congr rfl fun w hw => ?_
  have h := In_h hw
  obtain ⟨hJ, hJi⟩ := J_of_levelSubgroup hcc hu hw
  rw [dif_pos h, mu_local_eq_psi_pow_mul_inv χ h hcc hJ hJi, NebentypusFinitePartAt, dif_pos h]

theorem algebraicPart_eq_finprod_nebentypusAlgebraicPart (χ : Arith D) (u : FiniteAdelicGL₁₁ D) :
    algebraicNebentypusPart χ u = ∏ᶠ (w) (_ : D.LiesAbovePlaceSet₂ D.P w), NebentypusAlgebraicPart χ w (atW D w u) := by
  haveI := ArtinGaloisProofs.LatticeIntegralStability.finite_placesAboveP₂ (D := D)
  letI := Fintype.ofFinite (PlP D)
  letI : ∀ w : PlP D, Fintype {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ} := fun w => by
    haveI := finite_continuous_embeddings (D := D) w.1; exact Fintype.ofFinite _
  unfold algebraicNebentypusPart
  simp only [finprod_eq_if]
  rw [finprod_eq_prod_of_fintype, Fintype.prod_sigma]
  have e2 : ∀ w : PlP D, (∏ σ : {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ},
      if D.LiesAbovePlaceSet₂ D.P w.1 then σ.1 (lowerBlockDet D (D.N - 1) (atW D w.1 u)) ^
        ((χ.m (rs D.hFK (σ.1.comp (algebraMap D.K (w.1.adicCompletion D.K)))) : ℤ) * eW w.1) else 1) =
      if D.LiesAbovePlaceSet₂ D.P w.1 then NebentypusAlgebraicPart χ w.1 (atW D w.1 u) else 1 := by
    intro w
    by_cases hP : D.LiesAbovePlaceSet₂ D.P w.1
    · simp only [if_pos hP]
      rw [NebentypusAlgebraicPart, finprod_eq_prod_of_fintype]
    · simp only [if_neg hP, Finset.prod_const_one]
  refine (Finset.prod_congr rfl (fun w _ => e2 w)).trans ?_
  rw [← finprod_eq_prod_of_fintype,
    finprod_subtype_eq_finprod_cond (f := fun w => if D.LiesAbovePlaceSet₂ D.P w then NebentypusAlgebraicPart χ w (atW D w u) else 1)
      (fun w : RamanujanSelberg.Pl D.K => (B.p : 𝓞 D.K) ∈ w.asIdeal)]
  refine finprod_congr fun w => ?_
  rw [finprod_eq_if]
  by_cases hP : D.LiesAbovePlaceSet₂ D.P w
  · rw [if_pos (p_mem_of_In hP)]
  · rw [if_neg hP]; split_ifs <;> rfl

theorem f0_nebentypusInvUnit {c : Coef B} {χ : Arith D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (hE : EvS χ 0 f0) (hδ : χ.δ = 1) (u : FiniteAdelicGL₁₁ D) :
    f0 (nebentypusInvUnit D c u : LevelWeightDiamondAlgebra D c 0) = (χ.μ (normDetCharacter D u) : Ql B.p)⁻¹ := by
  unfold nebentypusInvUnit
  rw [Units.val_mul, map_mul]
  have e1 : f0 ((Units.map (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0)).toMonoidHom
      ((ArtinSoluble.Iwasawa.of (A := c.O)).toHomUnits (normDetCharacter D u)⁻¹) : (LevelWeightDiamondAlgebra D c 0)ˣ) : LevelWeightDiamondAlgebra D c 0) =
      (χ.μ (normDetCharacter D u)⁻¹ : Ql B.p) := hE.1.2.1 _
  have e2 : f0 (((MonoidHom.toHomUnits (M := LevelWeightDiamondAlgebra D c 0) (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0))) (logLowerBlockDet D 0 u)⁻¹ :
      (LevelWeightDiamondAlgebra D c 0)ˣ) : LevelWeightDiamondAlgebra D c 0) = 1 := by
    have := hE.2 (logLowerBlockDet D 0 u)⁻¹
    rw [hδ] at this
    exact this
  rw [e1, e2, mul_one, map_inv, Units.val_inv_eq_inv_val]

theorem nebentypusInvUnit_eq {c : Coef B} {χ : Arith D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (hE : EvS χ 0 f0) (hδ : χ.δ = 1)
    {cc : ℕ} (hcc : 1 ≤ cc) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D 0 cc) :
    f0 (nebentypusInvUnit D c u : LevelWeightDiamondAlgebra D c 0) = (∏ᶠ (w) (_ : D.LiesAbovePlaceSet₂ D.P w), NebentypusFinitePartAt χ u w)⁻¹ * algebraicNebentypusPart χ u := by
  rw [f0_nebentypusInvUnit hE hδ, mu_nebentypus_eq_prod χ hcc hu, algebraicPart_eq_finprod_nebentypusAlgebraicPart, mul_inv, inv_inv]

end ArtinGaloisProofs.LowestWeightNebentypus
