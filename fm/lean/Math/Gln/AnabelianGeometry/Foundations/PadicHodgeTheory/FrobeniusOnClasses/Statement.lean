import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def TiltClassFrobenius : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∃ Fq : U.C.toCe.Q →+ U.C.toCe.Q, (∀ j y, ‖y‖ < 1 → Fq (U.C.toCe.cl (U.C.pt j y)) = U.C.toCe.cl (U.C.pt j (y ^ l ^ (2 * f)))) ∧
    ∀ z n, ((U.ψ (S.V.π z)).1 n).1 = Fq ((U.ψ z).1 n).1
def FrobeniusOnKernel : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∃ c : ℕ, ∀ Fq : U.C.toCe.Q →+ U.C.toCe.Q, (∀ j y, ‖y‖ < 1 → Fq (U.C.toCe.cl (U.C.pt j y)) = U.C.toCe.cl (U.C.pt j (y ^ l ^ (2 * f)))) →
    ∀ g : U.C.toCe.G 1, U.m g = 0 → l ^ c • (Fq g.1 - l ^ (2 * f) • g.1) = 0

theorem smul_succ_eq_of_mem_system {l : ℕ} {N : Type} [AddCommGroup N] (x : ℕ → N) (hx : x ∈ CompatibleDivisionSequences l N) (n : ℕ) : l • x (n + 1) = x n := by
  have h := congrFun (AddMonoidHom.mem_ker.1 hx) n
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, Pi.sub_apply, Pi.smul_apply,
    LinearMap.toAddMonoidHom_coe, LinearMap.funLeft_apply, Pi.zero_apply, sub_eq_zero] at h
  exact h

theorem eq_pow_smul_of_mem_system {l : ℕ} {N : Type} [AddCommGroup N] (x : ℕ → N) (hx : x ∈ CompatibleDivisionSequences l N) (n c : ℕ) : x n = l ^ c • x (n + c) := by
  induction c with
  | zero => simp
  | succ c ih => rw [ih, ← smul_succ_eq_of_mem_system x hx (n + c), smul_smul, ← pow_succ]; rfl

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem y1k_of_parts (hF : TiltClassFrobenius) (hK : FrobeniusOnKernel) : Y1K := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U σ hσ hσq z hz
  obtain ⟨Fq, hFpt, hPsiUnipotentIntegral⟩ := hF l f r k ρ R Ω κ F B P b a ε E Y M τ S X U
  obtain ⟨c, hc⟩ := hK l f r k ρ R Ω κ F B P b a ε E Y M τ S X U
  apply U.xt.2.2.2.2.1
  rw [map_nsmul]
  apply Subtype.ext; funext n; apply Subtype.ext
  have hm : U.m ((U.ψ z).1 (n + c)) = 0 := by
    have := congrFun hz (n + c)
    simpa [TiltedModelCover.mu] using this
  have h1 := congrArg Subtype.val (eq_pow_smul_of_mem_system _ (U.ψ (S.V.π z)).2 n c)
  have h2 := congrArg Subtype.val (eq_pow_smul_of_mem_system _ (U.ψ z).2 n c)
  have h3 := hc Fq hFpt _ hm
  rw [smul_sub, sub_eq_zero] at h3
  rw [AddSubgroup.coe_nsmul] at h1 h2
  rw [AddSubgroup.coe_nsmul, Pi.smul_apply, AddSubgroup.coe_nsmul, h1, h2, hPsiUnipotentIntegral, h3, smul_comm]
end PadicSections.G.LocalCurveModels
