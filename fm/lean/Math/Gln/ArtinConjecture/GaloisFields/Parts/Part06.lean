import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.LimitStatement
import Gln.ArtinConjecture.GaloisFields.Parts.Part03
import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.OrdinaryPoint
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.GoodPoint
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OldPointSimple
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem origin_fin {χ : Arith D} (h : χ.IsOrigin) : IsOfFinOrder χ.μ := h.1.symm ▸ IsOfFinOrder.one

theorem origin_lev {χ : Arith D} (h : χ.IsOrigin) (n : ℕ) : χ.Lev n := fun x => by rw [h.2]; rfl

theorem simple_of_isConstantSequenceLimitPoint (C : Cx D c H) (h61 : OccurringPointsClosed) (h72 : FiniteOrderPointLemma) (hS : WeightRingProperties) (hC : C.FamilyComplexHypotheses) {χ : Arith D}
    (hχ : χ.IsOrigin) {y : bT D c →+* Ql B.p} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hy : IsOldFormLimitPoint χ y φ) : C.Simple D.β y :=
  ((h72 B D c H C hC χ y hχ.2 (origin_fin hχ) (ArtinGaloisProofs.f2_21xa.overS_of_isOldFormLimitPoint hS hy (origin_fin hχ))
    (ArtinGaloisProofs.F8F_rec.occ_beta_of_limOf C h61 hC χ y (fun _ => φ) (origin_fin hχ) hy.2)).2.2 φ hy.1.1.1
    (ArtinGaloisProofs.F8F_rec.sph_of_form hy.1.1) (ArtinGaloisProofs.f2_21xa.sysF_of_isOldFormLimitPoint hy)).2.2.1

theorem sr_mem (hS : WeightRingProperties) {χ : Arith D} (hχ : χ.IsOrigin) {φ : RamanujanSelberg.G D.K D.N → ℂ} {y : bT D c →+* Ql B.p}
    (h : LimOf χ y fun _ => φ) {g : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hg : EvSr χ g) (a : WeightDiamondIwasawaAlgebra D c) : g a ∈ Oof B c.Ep := by
  obtain ⟨-, ⟨l, lsurj, hls⟩, -⟩ := hS B D c
  obtain ⟨s, rfl⟩ := lsurj a
  rw [← ArtinGaloisProofs.AnchorFamilyExistence.limit_levelwiseAlgebraMap hS (origin_fin hχ) h hg ((hls s _).2 rfl)]
  obtain ⟨f, hf, hl⟩ := h
  refine (ArtinGaloisProofs.OffPSatakeIntegrality.closed_Oof c).mem_of_tendsto (hl (levelwiseAlgebraMap D c s)) ?_
  filter_upwards [hf] with n hn
  exact ArtinGaloisProofs.OffPSatakeIntegrality.scalar_evaluation_mem_integers hχ.1 hχ.2 hn.2.1 (s n)

theorem heckeEigenvalue_mem_integers {φ : RamanujanSelberg.G D.K D.N → ℂ} {w : RamanujanSelberg.Pl D.K} {a : Multiset ℂ} (i : ℕ) (hi : i ≤ D.N)
    (h : (hp B a).coeff i ∈ Oof B c.Ep) : ArtinGaloisProofs.UnramifiedAnchorFamily.vl B w D.N i a ∈ Oof B c.Ep := by
  have hodd : Odd B.p := ⟨B.b, B.hp⟩
  have ev : Even (i * (B.p - i)) := by
    rcases Nat.even_or_odd i with he | he
    · exact he.mul_right _
    · exact (Nat.Odd.sub_odd hodd he).mul_left _
  show B.iC.symm ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (i * (B.p - i)) * a.esymm i) ∈ _
  rw [RamanujanSelberg.q, ArtinGaloisProofs.OffPSatakeIntegrality.sqrt_pow _ _ ev, map_mul, map_pow, map_natCast, ArtinGaloisProofs.OffPSatakeIntegrality.esymm_hp]
  exact mul_mem (pow_mem (natCast_mem _ _) _) (mul_mem (pow_mem (neg_mem (one_mem _)) _) h)

theorem oldform_point_mem_integers [CanP] (hI : AutomorphicInputs) (hS : WeightRingProperties) (C : Cx D c H) (hC : C.FamilyComplexHypotheses) {χ : Arith D} (hχ : χ.IsOrigin)
    {y : bT D c →+* Ql B.p} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hy : IsOldFormLimitPoint χ y φ)
    (hhp : ∀ (w : RamanujanSelberg.Pl D.K) a i, (B.p : 𝓞 D.K) ∉ w.asIdeal → SatAt w φ a → (hp B a).coeff i ∈ Oof B c.Ep)
    (t : bT D c) : y t ∈ Oof B c.Ep := by
  refine ArtinGaloisProofs.f2_21xa.isOldFormLimitPoint_mem hy (ArtinGaloisProofs.UnramifiedAnchorFamily.integers_contain_values_of_occurrence hI hS hC (origin_fin hχ) (origin_lev hχ)
    ⟨hy.1.1.1, ArtinGaloisProofs.F8F_rec.sph_of_form hy.1.1⟩ hy.1 (fun g hg a => sr_mem hS hχ hy.2 hg a) ?_).1 t
  filter_upwards [ArtinGaloisProofs.f2_21xa.s0_finite.compl_mem_cofinite] with w hw a ha i _ hi
  exact (ArtinGaloisProofs.UnramifiedAnchorFamily.mem_Oof_iff_mem_and_norm_le_one.1 (heckeEigenvalue_mem_integers (φ := φ) i hi (hhp w a i (ArtinGaloisProofs.OffPSatakeIntegrality.off_p w hw) ha))).1

end ArtinGaloisProofs.OldPointSimple
