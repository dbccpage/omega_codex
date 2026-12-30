import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.CompatibleSystems
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Mathlib.RingTheory.Filtration
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KrullIntersection

theorem fin_Dn {B : Base} (D : Datum B) (n : ℕ) : Finite (DiamondGroupModPow D n) := by
  have : NeZero (B.p ^ n) := ⟨pow_ne_zero _ (Fact.out : B.p.Prime).ne_zero⟩
  infer_instance

theorem isLocalRing_coefficients_and_prime_mem_nonunits {B : Base} (c : Coef B) :
    IsLocalRing c.O ∧ (B.p : c.O) ∈ nonunits c.O := by
  have : FiniteDimensional ℚ_[B.p] c.Ep := c.fin
  obtain ⟨-, -, -, -, hl, -, hm⟩ := LocalLiftingRing.oEx B.p c.Ep this
  have hl' : IsLocalRing c.O := hl
  exact ⟨hl', (IsLocalRing.mem_maximalIdeal _).1 ((hm _).2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one)⟩

theorem noeth_jac {B : Base} (D : Datum B) (c : Coef B) (n : ℕ) :
    IsNoetherianRing (LevelWeightDiamondAlgebra D c n) ∧ (B.p : LevelWeightDiamondAlgebra D c n) ∈ Ring.jacobson (LevelWeightDiamondAlgebra D c n) := by
  obtain ⟨hzp, -⟩ := ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree (D := D)
  obtain ⟨hnoe, -, hpc⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c
  obtain ⟨hloc, hp⟩ := isLocalRing_coefficients_and_prime_mem_nonunits c
  have := fin_Dn D n
  have : IsNoetherianRing (WeightIwasawaAlgebra D c) := ArtinSoluble.Iwasawa.instIsNoetherianRing
  have : IsLocalRing (WeightIwasawaAlgebra D c) := inferInstance
  have hfin : Module.Finite (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) := inferInstance
  have : Module.Finite (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) := hfin
  have : Algebra.IsIntegral (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) := Algebra.IsIntegral.of_finite _ _
  refine ⟨IsNoetherianRing.of_finite (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n), ?_⟩
  have h1 : (B.p : WeightIwasawaAlgebra D c) ∈ IsLocalRing.maximalIdeal (WeightIwasawaAlgebra D c) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro h
    exact hp (by simpa using h.map (ArtinSoluble.Iwasawa.aug c.O (WeightGroup D)))
  rw [← Ideal.jacobson_bot, Ideal.jacobson, Ideal.mem_sInf]
  rintro M ⟨-, hM⟩
  have : M.IsMaximal := hM
  have e := IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := WeightIwasawaAlgebra D c) M)
  rw [← e, Ideal.mem_comap, map_natCast] at h1
  exact h1

theorem iInf_sup_pow {R : Type*} [CommRing R] [IsNoetherianRing R] (a : Ideal R) {x : R}
    (hx : x ∈ Ring.jacobson R) : ⨅ k : ℕ, a ⊔ Ideal.span {x ^ k} = a := by
  refine le_antisymm (fun y hy => ?_) (le_iInf fun k => le_sup_left)
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot] at hx
  have hJ : (Ideal.span {Ideal.Quotient.mk a x}) ≤ Ideal.jacobson ⊥ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_jacobson_bot]
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    simpa using (hx z).map (Ideal.Quotient.mk a)
  have hk : Ideal.Quotient.mk a y ∈
      ⨅ k : ℕ, (Ideal.span {Ideal.Quotient.mk a x}) ^ k • (⊤ : Submodule (R ⧸ a) (R ⧸ a)) := by
    rw [Submodule.mem_iInf]
    intro k
    have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk a) (Ideal.mem_iInf.1 hy k)
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, Set.image_singleton, map_pow] at h
    simpa [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top] using h
  rw [Ideal.iInf_pow_smul_eq_bot_of_le_jacobson _ hJ, Submodule.mem_bot] at hk
  exact Ideal.Quotient.eq_zero_iff_mem.1 hk

end ArtinGaloisProofs.KrullIntersection

theorem ArtinGalois.Fam.limInter_holds : ArtinGalois.Fam.LimInter := by
  unfold ArtinGalois.Fam.LimInter
  intro B D c n j
  obtain ⟨hn, hp⟩ := ArtinGaloisProofs.KrullIntersection.noeth_jac D c n
  exact ArtinGaloisProofs.KrullIntersection.iInf_sup_pow (aFree D c n j) hp
