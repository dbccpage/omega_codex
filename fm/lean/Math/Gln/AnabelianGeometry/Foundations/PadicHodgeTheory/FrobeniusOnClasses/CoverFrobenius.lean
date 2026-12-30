import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.VanishingOnMaximalIdeal
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def CoverFrobeniusUnique : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∀ Fq : U.C.toCe.Q →+ U.C.toCe.Q, (∀ ρ' g, g ∈ U.C.toCe.G ρ' → Fq g ∈ U.C.toCe.G ρ') →
    (∀ u u', IsUnit u → IsUnit u' → (∀ j i, U.C.co u' j i = U.C.co u j i ^ l ^ (2 * f)) → Fq (U.C.toCe.cl u) = U.C.toCe.cl u') →
    (∀ c : IntegerSubring₃ k, ‖Y.fl c - U.rd c‖ ≤ ρ) → ∀ z n, ((U.ψ (S.V.π z)).1 n).1 = Fq ((U.ψ z).1 n).1
def TiltAgreesReduction : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∀ c : IntegerSubring₃ k, ‖Y.fl c - U.rd c‖ ≤ ρ

theorem exists_frobenius_on_cover_classes (hN : N1) : ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∃ Fq : U.C.toCe.Q →+ U.C.toCe.Q, (∀ ρ' g, g ∈ U.C.toCe.G ρ' → Fq g ∈ U.C.toCe.G ρ') ∧
    (∀ u u', IsUnit u → IsUnit u' → (∀ j i, U.C.co u' j i = U.C.co u j i ^ l ^ (2 * f)) → Fq (U.C.toCe.cl u) = U.C.toCe.cl u') ∧
    (∀ j y, ‖y‖ < 1 → Fq (U.C.toCe.cl (U.C.pt j y)) = U.C.toCe.cl (U.C.pt j (y ^ l ^ (2 * f)))) := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U
  have : CharP κ l := (U.xt.1 (X.w 0).1).2.1
  have : CharP B l := charP_of_injective_algebraMap (algebraMap κ B).injective l
  have : ExpChar B l := ExpChar.prime (Fact.out : l.Prime)
  set q := l ^ (2 * f) with hqdef
  have hq : 0 < q := pow_pos (Fact.out : l.Prime).pos _
  let φ : B →+* B := iterateFrobenius B l (2 * f)
  have hφ : ∀ c, φ c = c ^ q := fun c => iterateFrobenius_def l (2 * f) c
  have hc : Continuous φ := by
    have : (φ : B → B) = fun c => c ^ q := funext hφ
    rw [this]; exact continuous_pow q
  have hn : ∀ c, ‖φ c‖ = ‖c‖ ^ q := fun c => by rw [hφ, norm_pow]
  have hι : ∀ p j n, φ (U.C.ι (S.D.a p j n)) = U.C.ι (S.D.a p j n) := by
    intro p j n
    set c := S.D.a p j n
    have hck := mem_and_norm_le_one_of_mem_integerSubring₂ c.2
    have hcs := (P.cs ⟨c, hck.1⟩).2.2.2.2.1 hck.2
    have hw : ‖((c ^ q - c : IntegerSubring₃ k) : ℂ_[l])‖ < 1 := by
      have : ((c ^ q - c : IntegerSubring₃ k) : ℂ_[l]) = (c : ℂ_[l]) ^ q - c := by simp
      rw [this]; exact lt_of_le_of_lt hcs.2.2 P.ul.2.2.2.1
    have h0 := ringHom_eq_zero_of_norm_lt_one U.C.ι _ hw
    rw [map_sub, map_pow, sub_eq_zero] at h0
    rw [hφ]; exact h0
  refine ⟨CoefficientwiseClassMap φ q U.C hc hn hq hι, fun ρ' g hg => coefficientwiseClassMap_mem_G φ q U.C hc hn hq hι ρ' hg, ?_, ?_⟩
  · intro u u' hu _ hco
    rw [coefficientwiseClassMap_cl φ q U.C hc hn hq hι hu]
    congr 1
    apply eq_of_coeff_eq₂ U.C
    show U.C.co (CoefficientwiseMap φ U.C u) = _
    rw [coeff_coefficientwiseMap₂ φ q U.C hc hn]
    funext j i; rw [hco, hφ]
  · intro j y hy
    have hU := principalUnit_pt U.C j hy
    obtain ⟨v, -, hv, -⟩ := (hN U.K U.C.toCe).1 _ hU
    have hu : IsUnit (U.C.pt j y) := (Units.mkOfMulEqOne _ _ hv).isUnit
    rw [coefficientwiseClassMap_cl φ q U.C hc hn hq hι hu, coefficientwiseRingHom_pt φ q U.C hc hn, hφ]

theorem tilt_class_frobenius_of (hN : N1) (hW : CoverFrobeniusUnique) (hF : TiltAgreesReduction) : TiltClassFrobenius := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U
  obtain ⟨Fq, hG, hcl, hpt⟩ := exists_frobenius_on_cover_classes hN l f r k ρ R Ω κ F B P b a ε E Y M τ S X U
  exact ⟨Fq, hpt, hW l f r k ρ R Ω κ F B P b a ε E Y M τ S X U Fq hG hcl (hF l f r k ρ R Ω κ F B P b a ε E Y M τ S X U)⟩
end PadicSections.G.LocalCurveModels
