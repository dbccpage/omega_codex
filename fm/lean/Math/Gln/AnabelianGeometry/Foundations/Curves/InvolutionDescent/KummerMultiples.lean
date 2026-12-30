import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DivisorOfProduct

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace KummerClassPrimary

variable {K k X G : Type} [Field K] [Field k] [Algebra K k] [Field X] [Algebra k X] [Group G]

theorem isDivOf_zpow {F : Type} [Field F] [Algebra k F] {f : F} {E : B.HDiv k F} (h : B.IsDivOf k F f E) (a : ℤ) :
    B.IsDivOf k F (f ^ a) (a • E) := by
  rcases a with m | m
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul]
    exact B.CutNOPushA_pow h m
  · rw [zpow_negSucc, negSucc_zsmul]
    exact B.CutNOPushA_inv (B.CutNOPushA_pow h (m + 1))

theorem isKummerClass_mem_primaryComponent (l : ℕ) (ρ : G →* RingAut X) (N : Subgroup G) (χ : N →* kˣ) (x : B.Pic k (fx k ρ N))
    (h : IsKummerClass₂ l ρ N χ x) : x ∈ AddCommGroup.primaryComponent (B.Pic k (fx k ρ N)) l := by
  obtain ⟨n, y, f, D, -, hf0, hd, rfl, -⟩ := h
  refine AddCommGroup.mem_primaryComponent.2 ⟨n, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  exact ⟨f, hf0, hd⟩

theorem isKummerClass_zsmul (l : ℕ) (ρ : G →* RingAut X) (N : Subgroup G) (χ : N →* kˣ) (x : B.Pic k (fx k ρ N))
    (h : IsKummerClass₂ l ρ N χ x) (a : ℤ) : IsKummerClass₂ l ρ N (χ ^ a) (a • x) := by
  obtain ⟨n, y, f, D, hyf, hf0, hd, rfl, he⟩ := h
  refine ⟨n, y ^ a, f ^ a, a • D, ?_, zpow_ne_zero _ hf0, ?_, (QuotientAddGroup.mk_zsmul _ _ _).symm, ?_⟩
  · have hc : ((f ^ a : fx k ρ N) : X) = (f : X) ^ a := map_zpow₀ (fx k ρ N).val f a
    rw [hc, ← hyf, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · rw [smul_comm]
    exact isDivOf_zpow hd a
  · intro g
    rw [map_zpow₀, he g, MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val, Algebra.smul_def, Algebra.smul_def,
      mul_zpow, map_zpow₀]

end KummerClassPrimary

end PadicSections.G.Mv


