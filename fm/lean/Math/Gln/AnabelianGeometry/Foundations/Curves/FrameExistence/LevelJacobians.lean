import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.LevelJacobianStatements
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.KummerClassPrimary
import Gln.AnabelianGeometry.Foundations.Curves.Models.GenusStatements
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.DiagonalPair
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.Statement

noncomputable section

open Classical

namespace PadicSections.G.LevelJacobians

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B

theorem mJ (hMdE : MdE) (hJac : ThetaVarieties.Jac) (hLv0 : TowerLevelProperty) (hPh : TowerPairFirstStep) (hGE : NonHyperellipticDiagonalPair.GenEx)
    (hGU : NonHyperellipticDiagonalPair.HGenUp) (hGC : GenusBoundOfPicardInjection) : PadicSections.G.LevelJacobianStatements.LevelJacobianModelsExist := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 N hN hNn
  have hp : p.Prime := Fact.out
  haveI : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  haveI : CharP k p := charP_of_injective_algebraMap (algebraMap K k).injective p
  obtain ⟨J', hJ'⟩ := hN
  obtain ⟨⟨J, hJ⟩, -⟩ := hLv0 p l K k hl hK 𝒯 h𝒯 N ⟨J', hJ'⟩
  have hFE' : B.IsFunField k (fx k 𝒯.ρ' N) := by rw [hJ']; exact (h𝒯.2.1.2 J').1
  have hFE : B.IsFunField k (fx k 𝒯.ρ N) := by rw [hJ]; exact (h𝒯.1.2 J).1
  obtain ⟨g₀, hg₀2, hg₀⟩ := h𝒯.2.2.2.1
  have hFB : B.IsFunField k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅)) := by
    have h0 := (h𝒯.2.1.2 ∅).1
    rwa [Finset.coe_empty] at h0
  have hle : fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅) ≤ fx k 𝒯.ρ' N := by
    apply IntermediateField.adjoin.mono
    intro x hx g hg
    apply hx
    rw [hJ'] at hg
    simp only [Sab, Subgroup.mem_inf, Subgroup.mem_iInf] at hg ⊢
    exact ⟨hg.1, fun y hy => absurd hy (by simp)⟩
  obtain ⟨g', hg'⟩ := hGE k (fx k 𝒯.ρ' N) inferInstance hFE'
  have hg'2 : (2 : ℤ) ≤ (g' : ℤ) := hGU k _ _ inferInstance hFB hFE' (IntermediateField.inclusion hle)
    (g₀ : ℤ) (g' : ℤ) hg₀ hg' (by exact_mod_cast hg₀2)
  obtain ⟨g, hg⟩ := hGE k (fx k 𝒯.ρ N) inferInstance hFE
  obtain ⟨φ, hφi, hφ⟩ := hPh p l K k hl hK 𝒯 h𝒯 N ⟨J', hJ'⟩
  have hgg : g' ≤ g := hGC p l k inferInstance hl (fx k 𝒯.ρ' N) (fx k 𝒯.ρ N) hFE' hFE
    (B.Pic k (fx k 𝒯.ρ N)) φ (AddMonoidHom.id _) hφi (fun x => by
      obtain ⟨χ, -, hKu⟩ := (hφ x (φ x)).2 rfl
      exact ⟨φ x, PadicSections.G.KummerPrimaryClasses.kummerClass_mem_primaryComponent (K := K) hKu, rfl⟩) g' g hg' hg
  have mk : ∀ (F : Type) [Field F] [Algebra k F], B.IsFunField k F → ∀ g : ℕ, B.IsGenus k F g → 1 ≤ g →
      ∃ (M : CurveModelData k Ω F) (T : ThetaVarietyData k Ω) (Φ : M.C.Frm) (d : M.C.Dv → Ω)
        (η : ↥(B.DegreeZeroDivisors Ω M.C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)),
        M.ok ∧ M.C.IsJacobianData (k0 k k Ω) T Φ d η i ∧ T.IsThetaVariety p k M.C.g := by
    intro F _ _ hF g hg hg1
    obtain ⟨M, hM⟩ := hMdE p k Ω hp hU2 F hF g hg hg1
    obtain ⟨T, ⟨Φ, d, η, i, hJd⟩, hT⟩ := hJac p k k Ω hp hU2 M.C hM.2.1
    exact ⟨M, T, Φ, d, η, i, hM, hJd, hT⟩
  have h1 : 1 ≤ g' := by omega
  exact ⟨mk _ hFE g hg (by omega), mk _ hFE' g' hg' h1⟩

end PadicSections.G.LevelJacobians
