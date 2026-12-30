import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.FiniteQuotientData
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.ComposedMorphism

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem ramanujanPartNonzero_of (h1 : OrdinaryDifferentialExists) (h2 : CombinationComponentNonconstant) (h3 : FixedElementOfNonconstant) : RamanujanPartNonzero := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ hU1 hU2 N hLv hDp 𝓕 h𝓕 ρY ρZ hPa Δ' χ hχN hχ1 hOr
    Q _ _ q hq hker ρQ hρQ χQ hχQ s hs hord
  have hJ := h𝓕.2.1
  let ρYQ : Q →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F) :=
    q.liftOfRightInverse (Function.surjInv hq) (Function.rightInverse_surjInv hq)
      ⟨ρY, fun g hg => MonoidHom.mem_ker.mpr (hPa.1 g ((hker g).mp (MonoidHom.mem_ker.mp hg)))⟩
  have hρYQ : ∀ g, ρYQ (q g) = ρY g := fun g => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g
  have hQd : IsFiniteQuotientData 𝓕 ρY ρZ χ q ρQ ρYQ χQ s := ⟨hq, hker, hρQ, hρYQ, hχQ, hs, hord⟩
  let u : Q → ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T₀ := fun x => JacobianPushHom hJ (ka (ρYQ x))
  have hu : ∀ (x : Q) (X X₁ : 𝓕.T₀.M), (𝓕.i X₁ : 𝓕.M.C.Dv) = B.HDiv.push (ka (ρYQ x)) (𝓕.i X : 𝓕.M.C.Dv) →
      u x (ZarhinThetaJacobians.cl 𝓕.T₀ X) = ZarhinThetaJacobians.cl 𝓕.T₀ X₁ := fun x X X₁ h => by
    simp only [u, jacobianPushHom_cl]
    rw [degreeZeroDivisorPushHom_eq _ _ X X₁ h]
  obtain ⟨Δ, hOd⟩ := h1 p l K k hlp hfg 𝒯 hOK Ω hU1 hU2 N hLv hDp 𝓕 h𝓕 ρY ρZ hPa Δ' χ hχN hχ1 hOr
    Q q ρQ ρYQ χQ s hQd
  obtain ⟨t, V, V', hne⟩ := h2 p l K k hlp hfg 𝒯 hOK Ω hU1 hU2 N hLv hDp 𝓕 h𝓕 ρY ρZ hPa Δ' χ hχN hχ1 hOr
    Q q ρQ ρYQ χQ s hQd u hu
  exact h3 p l K k hlp hfg 𝒯 hOK Ω hU1 hU2 N hLv hDp 𝓕 h𝓕 ρY ρZ hPa Δ' χ hχN hχ1 hOr
    Q q ρQ ρYQ χQ s hQd u hu Δ hOd t V V' hne

end PadicSections.G.Mv
