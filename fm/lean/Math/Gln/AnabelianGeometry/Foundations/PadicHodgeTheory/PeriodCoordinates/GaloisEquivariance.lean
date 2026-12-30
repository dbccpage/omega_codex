import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Equivariance
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section Q
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r f : ℕ} {ρ : ℝ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem exists_picardSequenceMapsTo_of_sameDiscClasses (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (y : ℕ → Pic Ω F) (hy : y ∈ CompatibleDivisionSequences l (Pic Ω F)) (hP : ∀ n, y n ∈ M.SameDiscClasses) :
    ∃ z, X.PicardSequenceMapsTo y z := by
  have hy' : ∀ n, l • y (n + 1) - y n = 0 := fun n => by
    have h0 := congrFun (AddMonoidHom.mem_ker.mp hy) n
    simpa using h0
  have key : ∀ n, l • X.io ⟨y (n + 1), hP (n + 1)⟩ - X.io ⟨y n, hP n⟩ = 0 := fun n => by
    rw [← map_nsmul, ← map_sub]
    have h1 : (l • (⟨y (n + 1), hP (n + 1)⟩ : M.SameDiscClasses) - ⟨y n, hP n⟩) = 0 := Subtype.ext (by simpa using hy' n)
    rw [h1, map_zero]
  let w : ℕ → S.C.toCe.G 1 := fun n => ⟨X.io ⟨y n, hP n⟩, cover_inclusion_mem_filtration_one X _⟩
  have hw : w ∈ CompatibleDivisionSequences l (S.C.toCe.G 1) := by
    refine AddMonoidHom.mem_ker.mpr (funext fun n => Subtype.ext ?_)
    simpa [w] using key n
  exact ⟨⟨w, hw⟩, fun n => ⟨hP n, rfl⟩⟩

theorem In_push_comp (hN1 : N1) (hN2 : N2) (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (σ : Au l) (hσ : IsIsometryFixingField k σ) (y : ℕ → Pic Ω F)
    (z : S.Z) (hIn : X.PicardSequenceMapsTo y z) : X.PicardSequenceMapsTo (Pic.push (τ σ) ∘ y) (S.V.g σ z) := by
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
  obtain ⟨z', hz'⟩ := exists_picardSequenceMapsTo_of_sameDiscClasses S X _ hsy' hPf
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hρ0 : 0 ≤ ρ := le_trans (inv_nonneg.2 (Nat.cast_nonneg _)) P.ul.2.2.1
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
end Q
end PadicSections.G.LocalCurveModels
