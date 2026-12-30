import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.RamanujanSum
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.CartierIterates
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.CurveAutomorphisms

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

def RamanujanPartCartierDecomposition : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ (l : ℕ) [Fact l.Prime], l ≠ p →
  ∀ C Cm : Cv k Ω, C.IsCurveModel → Cm.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (G : Type) [Group G] [Fintype G],
    ¬ p ∣ Fintype.card G → ∀ (j : C.F →ₐ[Ω] Cm.F) (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)), Cov C Cm j ρ →
  ∀ Δm : CoordinateDerivation₂ Cm, Δm.t₀ = j Δ.t₀ → ∀ (χ : G →* Ωˣ) (s : ℕ), 1 ≤ s → orderOf χ = l ^ s →
  ∀ h ∈ Δm.FormsWithBoundedPoles 0, Δm.CartierOperator p (Δm.eh ρ (rm l s χ) h) = 0 →
    ∃ u : ℕ → Cm.F, Δm.eh ρ (rm l s χ) h = ∑ a ∈ (Finset.range (l ^ s)).filter (fun a => ¬ l ∣ a), u a ∧
      ∀ a, ¬ l ∣ a → u a ∈ Δm.FormsWithBoundedPoles 0 ∧ IsCharacterEigenvector ρ (χ ^ a) (u a) ∧ Δm.CartierOperator p (u a) = 0

theorem exists_orderOf_apply_eq_orderOf {Ω G : Type} [Field Ω] [Group G] [Fintype G] (χ : G →* Ωˣ) :
    ∃ g₀ : G, orderOf (χ g₀) = orderOf χ := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := χ.range)
  obtain ⟨g₀, hg₀⟩ := u.2
  refine ⟨g₀, ?_⟩
  have h1 : orderOf (χ g₀) = orderOf u := by rw [hg₀, Subgroup.orderOf_coe]
  rw [h1]
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one]
    apply Subtype.ext
    obtain ⟨y, hy⟩ := u
    obtain ⟨g, rfl⟩ := hy
    simp only [SubgroupClass.coe_pow, OneMemClass.coe_one]
    rw [← MonoidHom.pow_apply, pow_orderOf_eq_one]
    rfl
  · rw [orderOf_dvd_iff_pow_eq_one]
    refine MonoidHom.ext fun g => ?_
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr (hu ⟨χ g, g, rfl⟩)
    have hm' : χ g₀ ^ m = χ g := by
      have := congrArg Subtype.val hm
      simpa [hg₀] using this
    rw [MonoidHom.pow_apply, MonoidHom.one_apply, ← hm', ← pow_mul, mul_comm, pow_mul, ← h1,
      pow_orderOf_eq_one, one_pow]

end PadicSections.G.Mv
