import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.ClassTwist
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Part01
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.AgreementModuloFiltration
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem mem_Sy_of_nsmul_succ_sub_eq_zero {l : ℕ} {G : Type} [AddCommGroup G] (w : ℕ → G) (h : ∀ n, l • w (n + 1) - w n = 0) :
    w ∈ CompatibleDivisionSequences l G :=
  AddMonoidHom.mem_ker.mpr (funext fun n => by simpa [LinearMap.funLeft] using h n)

theorem coverPointGaloisEquivariant_of (hN1 : N1) (hN2 : N2) : CoverPointGaloisEquivariant := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X hS σ y z hσ hIn
  have hsy : ∀ n, l • y (n + 1) - y n = 0 := fun n => by
    obtain ⟨h1, e1⟩ := hIn (n + 1)
    obtain ⟨h0, e0⟩ := hIn n
    have hq := smul_system_succ S.C.toCe z n
    have : X.io (l • ⟨y (n + 1), h1⟩ - ⟨y n, h0⟩) = X.io 0 := by
      rw [map_sub, map_nsmul, map_zero]
      show l • X.io ⟨y (n + 1), h1⟩ - X.io ⟨y n, h0⟩ = 0
      rw [← e1, ← e0]
      exact sub_eq_zero.2 hq
    exact congrArg Subtype.val (X.cls.1 this)
  have hPf : ∀ n, Pic.push (τ σ) (y n) ∈ M.SameDiscClasses := fun n =>
    (exists_unit_io_push_eq_cl_coeffTwist hN1 X σ hσ (y n) (hIn n).1).choose_spec.2.2.2.1
  have hsy' : (Pic.push (τ σ) ∘ y) ∈ CompatibleDivisionSequences l (Pic Ω F) := mem_Sy_of_nsmul_succ_sub_eq_zero _ fun n => by
    simp only [Function.comp]
    rw [← map_nsmul, ← map_sub, hsy n, map_zero]
  obtain ⟨z', hz', -⟩ := systemUniqueCoverPoint_holds l f r k ρ R Ω κ F B P b a ε E Y M τ S X hS _ hsy' hPf
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) P.ul.2.2.1
  have heq : S.V.g σ z = z' := by
    refine system_eq_of_sub_mem_filtration hN2 Fact.out S.C.toCe (norm_prime_cover_lt_one S.C) _ _ ρ hρ1 fun n => ?_
    obtain ⟨u, hu, -, he, hp, hq⟩ := exists_unit_io_push_eq_cl_coeffTwist hN1 X σ hσ (y n) (hIn n).1
    obtain ⟨h0, e0⟩ := hIn n
    obtain ⟨h2, e2⟩ := hz' n
    have hL := (S.V.md.2.2.2.2 σ hσ) z n u (CoeffTwist S.C.toLr σ u) hu (e0.trans he)
      (fun j i => by rw [co_coeffTwist S.C.toLr σ hσ.1]; simp [hρ0])
    have e3 : S.C.toCe.at z' n = S.C.toCe.cl (CoeffTwist S.C.toLr σ u) := e2.trans hq
    rw [e3]
    exact hL
  rw [heq]
  exact hz'
end PadicSections.G.LocalCurveModels
