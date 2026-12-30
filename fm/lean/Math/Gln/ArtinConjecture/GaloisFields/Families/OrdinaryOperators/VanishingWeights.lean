import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.ProductLevelKernel
import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.GlobalConjugation
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.CongruenceSubgroup
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.VanishingOrdinaryWeights
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGaloisProofs.NebentypusWeightPart ArtinGaloisProofs.LowestWeightNebentypus

variable {B : Base} {D : Datum B}

theorem levelSubgroup_anti₂ {n a b : ℕ} (h : a ≤ b) : LevelSubgroup D n b ≤ LevelSubgroup D n a := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (ArtinGaloisProofs.LevelInclusion.levelSubgroup_le₂ n _).trans ih

def xk (w : RamanujanSelberg.Pl D.K) (k : ℕ) : w.adicCompletion D.K := ((1 + B.p ^ k : ℕ) : w.adicCompletion D.K)

theorem xk_ne_at_place (w : RamanujanSelberg.Pl D.K) (k : ℕ) : xk (D := D) w k ≠ 0 := by
  have h : xk (D := D) w k = algebraMap D.K (w.adicCompletion D.K) (((1 + B.p ^ k : ℕ)) : D.K) :=
    (map_natCast _ _).symm
  rw [h, map_ne_zero]
  exact_mod_cast (by omega : (1 + B.p ^ k : ℕ) ≠ 0)

theorem tendsto_xk {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) :
    Tendsto (fun k => xk (D := D) w k) atTop (𝓝 1) := by
  have h1 := ArtinGaloisProofs.NebentypusInvariants.valuation_congruenceModulus_le_exp_neg D hw 1
  have h2 : Valued.v ((B.p : w.adicCompletion D.K)) ≤ WithZero.exp (-1 : ℤ) := by
    simpa [ArtinGaloisProofs.NebentypusInvariants.zp] using h1
  have h3 := (Valued.tendsto_zero_pow_of_le_exp_neg_one h2).const_add (1 : w.adicCompletion D.K)
  rw [add_zero] at h3
  refine h3.congr fun k => ?_
  simp [xk]

def gk (w : RamanujanSelberg.Pl D.K) (k : ℕ) : GL (Fin D.N) (w.adicCompletion D.K) :=
  Units.map (algebraMap (w.adicCompletion D.K) (Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K))).toMonoidHom
    (Units.mk0 (xk w k) (xk_ne_at_place w k))

theorem tendsto_gk {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) :
    Tendsto (fun k => gk (D := D) w k) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k => Units.mk0 (xk (D := D) w k) (xk_ne_at_place w k)) atTop (𝓝 1) := by
    rw [Units.isEmbedding_val₀.isInducing.tendsto_nhds_iff]
    exact tendsto_xk hw
  have h2 : Continuous (algebraMap (w.adicCompletion D.K)
      (Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K))).toMonoidHom := by
    show Continuous fun x : w.adicCompletion D.K => algebraMap _ _ x
    simp only [Matrix.algebraMap_eq_diagonal]
    exact (continuous_pi fun _ => continuous_id').matrix_diagonal
  have h3 := (Continuous.units_map _ h2).tendsto 1
  rw [map_one] at h3
  exact h3.comp h1

theorem secondDeterminant_testElement (w : RamanujanSelberg.Pl D.K) (k : ℕ) : lowerBlockDet D (D.N - 1) (gk w k) = xk (D := D) w k := by
  rw [lowerBlockDet_eq_last_diagonal_entry]
  simp [gk, Matrix.algebraMap_eq_diagonal]

theorem Aw_gk_and_weight_le (χ : Arith D) (w : RamanujanSelberg.Pl D.K) (k : ℕ) :
    ∃ N : ℕ, NebentypusAlgebraicPart χ w (gk w k) = ((1 + B.p ^ k : ℕ) : Ql B.p) ^ ((N : ℤ) * eW w) ∧
      ∀ σ : {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ},
        χ.m (rs D.hFK (σ.1.comp (algebraMap D.K (w.adicCompletion D.K)))) ≤ N := by
  haveI := finite_continuous_embeddings (D := D) w
  letI := Fintype.ofFinite {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ}
  refine ⟨∑ σ : {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ},
    χ.m (rs D.hFK (σ.1.comp (algebraMap D.K (w.adicCompletion D.K)))), ?_,
    fun σ => Finset.single_le_sum (f := fun σ : {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ} =>
      χ.m (rs D.hFK (σ.1.comp (algebraMap D.K (w.adicCompletion D.K))))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ σ)⟩
  rw [NebentypusAlgebraicPart, finprod_eq_prod_of_fintype]
  simp only [secondDeterminant_testElement, xk, map_natCast]
  rw [zpow_mul, zpow_natCast, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun σ _ => by rw [zpow_mul, zpow_natCast]

theorem algebraicWeight_local (χ : Arith D) {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    algebraicNebentypusPart χ (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = NebentypusAlgebraicPart χ w g := by
  rw [algebraicPart_eq_finprod_nebentypusAlgebraicPart, finprod_eq_single _ w fun u hu => ?_]
  · rw [finprod_eq_if, if_pos hw, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]
  · rw [finprod_eq_if]
    split_ifs
    · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu, NebentypusAlgebraicPart]
      refine finprod_eq_one_of_forall_eq_one fun σ => ?_
      rw [ArtinGaloisProofs.NebentypusDeterminant.lowerBlockDet_one, map_one, one_zpow]
    · rfl

theorem eq_zero_of_natCast_zpow_eq_one {a : ℕ} (ha : 1 < a) (z : ℤ) (h : (a : Ql B.p) ^ z = 1) : z = 0 := by
  have h' : (a : Ql B.p) ^ z.natAbs = 1 := by
    rcases Int.natAbs_eq z with e | e <;> rw [e] at h
    · rwa [zpow_natCast] at h
    · rwa [zpow_neg, zpow_natCast, inv_eq_one] at h
  have h2 : a ^ z.natAbs = 1 := by exact_mod_cast h'
  rcases Nat.pow_eq_one.1 h2 with h3 | h3 <;> omega

theorem weight_zero {c : Coef B} {χ : Arith D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (hE : EvS χ 0 f0) (hδ : χ.δ = 1)
    {ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ} {cc : ℕ} {U : Subgroup (FiniteAdelicGL₁₁ D)}
    {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))} {S : Set (RamanujanSelberg.Pl D.K)}
    (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S) (hU : U ≤ LevelSubgroup D 0 cc) (hε : ∀ u ∈ U, ε u = 1)
    (heq : ∀ u ∈ LevelSubgroup D 0 cc, (ε u : Ql B.p) * algebraicNebentypusPart χ u ^ (-1 : ℤ) = f0 (nebentypusInvUnit D c u : LevelWeightDiamondAlgebra D c 0))
    {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) (σ : {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ}) :
    χ.m (rs D.hFK (σ.1.comp (algebraMap D.K (w.adicCompletion D.K)))) = 0 := by
  obtain ⟨M, hM⟩ := exists_isUniformConductorBound χ
  have hc1 : 1 ≤ max M 1 := le_max_right _ _
  have hev := (tendsto_gk hw).eventually ((loc_near χ hM hc1 w).and
    (((hL.2.2.2.1 w).1.mem_nhds (Uw w).one_mem) : ∀ᶠ g in 𝓝 1, g ∈ Uw w))
  obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := hev.exists
  have hin : ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (gk w k) ∈ U := by
    rw [hL.1.1]
    intro u
    refine ⟨atW D u (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (gk w k)), ?_, rfl⟩
    rcases eq_or_ne u w with rfl | hu
    · rwa [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]
    · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu]; exact one_mem _
  have e1 := heq _ (hU hin)
  rw [hε _ hin, nebentypusInvUnit_eq hE hδ hc1 ((ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hc1 w (gk w k)).2 hk1)] at e1
  change ((1 : (Ql B.p)ˣ) : Ql B.p) * _ = (PiF χ _)⁻¹ * _ at e1
  rw [hk2, inv_one, one_mul, Units.val_one, one_mul, algebraicWeight_local χ hw] at e1
  obtain ⟨N, hN, hle⟩ := Aw_gk_and_weight_le χ w k
  rw [hN, ← zpow_mul] at e1
  have hne : ((1 + B.p ^ k : ℕ) : Ql B.p) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero]; omega
  have e2 : ((1 + B.p ^ k : ℕ) : Ql B.p) ^ ((N : ℤ) * eW w * 2) = 1 := by
    rw [mul_two, zpow_add₀ hne]
    nth_rw 1 [← e1]
    rw [← zpow_add₀ hne]
    simp
  have hz := eq_zero_of_natCast_zpow_eq_one (B := B) (by have := pow_pos B.fp.out.pos k; omega) _ e2
  have hN0 : N = 0 := by
    unfold eW at hz
    split_ifs at hz <;> omega
  have := hle σ
  omega

theorem algebraicWeight_eq_one {c : Coef B} {χ : Arith D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (hE : EvS χ 0 f0) (hδ : χ.δ = 1)
    {ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ} {cc : ℕ} {U : Subgroup (FiniteAdelicGL₁₁ D)}
    {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))} {S : Set (RamanujanSelberg.Pl D.K)}
    (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S) (hU : U ≤ LevelSubgroup D 0 cc) (hε : ∀ u ∈ U, ε u = 1)
    (heq : ∀ u ∈ LevelSubgroup D 0 cc, (ε u : Ql B.p) * algebraicNebentypusPart χ u ^ (-1 : ℤ) = f0 (nebentypusInvUnit D c u : LevelWeightDiamondAlgebra D c 0))
    (u : FiniteAdelicGL₁₁ D) : algebraicNebentypusPart χ u = 1 := by
  rw [algebraicPart_eq_finprod_nebentypusAlgebraicPart]
  refine finprod_mem_eq_one_of_forall_eq_one (s := {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ D.P w}) fun w hw => ?_
  refine finprod_eq_one_of_forall_eq_one fun σ => ?_
  rw [weight_zero hE hδ hL hU hε heq hw σ, Nat.cast_zero, zero_mul, zpow_zero]

end ArtinGaloisProofs.VanishingOrdinaryWeights
