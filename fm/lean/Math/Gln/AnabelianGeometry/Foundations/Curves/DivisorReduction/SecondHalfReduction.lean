import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DiscDegree
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem divisorReductionKernel_of_parts (h1 : KernelReducedFunction) (h2 : KernelFunctionLift) (h3 : KernelGoodDiscDegree) : DivisorReductionKernel := by
  intro l _ Ω κ F _ _ _ _ b M
  obtain ⟨n, hn⟩ := h2 l Ω κ F b M
  obtain ⟨hG, hds, hPf⟩ := h3 l Ω κ F b M
  refine ⟨n, ?_⟩
  intro k τ σ f D hD hphi hRa hGk hFr
  obtain ⟨hpush, hh⟩ := h1 l Ω κ F b M k τ σ f n D hD hphi hRa hGk hFr
  choose h hh0 hhd hhb using hh
  have hnl : n ≤ l ^ n := (Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le
  obtain ⟨y, E, hyE, hEgs, hEds⟩ := hn h hh0 (fun i W hW π hπ =>
    (hhb i W hW π hπ).trans (pow_le_pow_right_of_le_one' hπ.1.le hnl))
  set X := l ^ n • (HDiv.push (τ σ) D - l ^ f • D) with hX
  have hXgs : X ∈ DivisorsOverGoodDiscs M := AddSubgroup.nsmul_mem _ (sub_mem hpush (AddSubgroup.nsmul_mem _ (hG hD) _)) _
  have hD' : X - E ∈ DivisorsOverGoodDiscs M := sub_mem hXgs hEgs
  have h0 : ∀ w : M.SpecialFibrePlace, M.Gd w → DiscDegreeHom M w (X - E) = 0 := by
    intro w hw
    rw [map_sub, hds X hXgs w hw, hEds w hw (fun i => DivisorReductionHom M X i) hhd, sub_self]
  have hmem := hPf _ hD' h0
  have hEp : (QuotientAddGroup.mk E : Pic Ω F) = 0 := (QuotientAddGroup.eq_zero_iff E).2 ⟨y, hyE.1, hyE.2⟩
  have e1 : Pic.push (τ σ) (QuotientAddGroup.mk D : Pic Ω F) = QuotientAddGroup.mk (HDiv.push (τ σ) D) := rfl
  have e2 : l ^ n • (Pic.push (τ σ) (QuotientAddGroup.mk D : Pic Ω F) - l ^ f • (QuotientAddGroup.mk D : Pic Ω F)) =
      (QuotientAddGroup.mk (X - E) : Pic Ω F) := by
    rw [QuotientAddGroup.mk_sub, hEp, sub_zero, hX, e1, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub,
      QuotientAddGroup.mk_nsmul]
  rw [e2]
  exact hmem
end PadicSections.G.LocalCurveModels
