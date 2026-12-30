import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.PowerAutomorphism

noncomputable section

open Classical

namespace PadicSections.G.KummerPrimaryClasses

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B

def UnS : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (C₂ C' : Cv k Ω) (j : C₂.F →ₐ[Ω] C'.F), C₂.IsCurveModel → C'.IsCurveModel → CommutesWithGaloisLifts k C₂ C' j → Function.Surjective (und j)

theorem i1_zsmul {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {C : Cv K Ω} {T : ThetaVarietyData K Ω} {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (h : I1 k C T π) (ε : ℤ)
    (hε : ε ≠ 0) : I1 k C T (ε • π) := by
  intro n hn
  obtain ⟨h1, h2⟩ := h (n * ε) (mul_ne_zero hn hε)
  refine ⟨fun P V hP hPV => h1 P V hP ?_, fun t ht => h2 t fun V => ?_⟩
  · simpa only [Pi.smul_apply, smul_smul] using hPV
  · obtain ⟨V', hV'⟩ := ht V
    exact ⟨V', by simpa only [Pi.smul_apply, smul_smul] using hV'⟩

theorem kummerClass_mem_primaryComponent {K k X G : Type} [Field K] [Field k] [Algebra K k] [Field X] [Algebra k X] [Group G]
    {l : ℕ} [Fact l.Prime] {ρ : G →* RingAut X} {N : Subgroup G} {χ : N →* kˣ} {x : B.Pic k (fx k ρ N)}
    (h : IsKummerClass₂ l ρ N χ x) : x ∈ AddCommGroup.primaryComponent (B.Pic k (fx k ρ N)) l := by
  obtain ⟨n, y, f, D, -, hf, hD, rfl, -⟩ := h
  have h0 : l ^ n • (QuotientAddGroup.mk D : B.Pic k (fx k ρ N)) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨f, hf, hD⟩
  exact ⟨n, h0⟩

end PadicSections.G.KummerPrimaryClasses
