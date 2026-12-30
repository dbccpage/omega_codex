import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.ApproximateEquivariance
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Equivariance
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.DensityStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem splitting_at_eq_pow_nsmul_at_add {l : ℕ} {K : Type} [NormedCommRing K] (C : Ce K) (x : C.Z l) (i n : ℕ) :
    C.at x n = l ^ i • C.at x (n + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ih, pow_succ, mul_smul, ← add_assoc, smul_system_succ C x (n + i)]

theorem nsmul_succ_sub_eq_zero_of_mem_Sy {l : ℕ} {G : Type} [AddCommGroup G] (y : ℕ → G) (hy : y ∈ CompatibleDivisionSequences l G) (i : ℕ) :
    l • y (i + 1) - y i = 0 := by
  have h0 := congrFun (AddMonoidHom.mem_ker.mp hy) i
  simpa using h0

section G
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r f : ℕ} {ρ : ℝ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem at_secondDifference_sub_mem_G (hN1 : N1) (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (σ σ' : Au l) (hσ : IsIsometryFixingField k σ) (hσ' : IsIsometryFixingField k σ')
    (z z'' : S.Z) (N : ℕ) (x : Pic Ω F) (hx : x ∈ M.SameDiscClasses) (hρ : 0 < ρ) (hzx : S.at z N - X.io ⟨x, hx⟩ ∈ S.C.toCe.G ρ)
    (hz'' : ∃ h, S.at z'' N = X.io ⟨Pic.push (τ σ) (Pic.push (τ σ') x - x) - (Pic.push (τ σ') x - x), h⟩) :
    S.at (S.V.g σ (S.V.g σ' z - z) - (S.V.g σ' z - z) - z'') N ∈ S.C.toCe.G ρ := by
  obtain ⟨h1, e1⟩ := at_galois_sub_io_push_mem_G_max hN1 S.V X σ' hσ' z N x hx ρ hρ.le hzx
  rw [max_self] at e1
  have hx1 : Pic.push (τ σ') x - x ∈ M.SameDiscClasses := M.SameDiscClasses.sub_mem h1 hx
  have e2 : S.at (S.V.g σ' z - z) N - X.io ⟨_, hx1⟩ ∈ S.C.toCe.G ρ := by
    rw [show (⟨Pic.push (τ σ') x - x, hx1⟩ : M.SameDiscClasses) = ⟨_, h1⟩ - ⟨x, hx⟩ from rfl, map_sub]
    have := (S.C.toCe.G ρ).sub_mem e1 hzx
    convert this using 1
    show S.at (S.V.g σ' z) N - S.at z N - _ = _
    abel
  obtain ⟨h3, e3⟩ := at_galois_sub_io_push_mem_G_max hN1 S.V X σ hσ _ N _ hx1 ρ hρ.le e2
  rw [max_self] at e3
  obtain ⟨h0, e0⟩ := hz''
  have e4 : S.at z'' N = X.io ⟨_, h3⟩ - X.io ⟨_, hx1⟩ := by
    rw [e0, ← map_sub]
    rfl
  have := (S.C.toCe.G ρ).sub_mem e3 e2
  convert this using 1
  show S.at (S.V.g σ (S.V.g σ' z - z)) N - S.at (S.V.g σ' z - z) N - S.at z'' N = _
  rw [e4]
  abel

theorem equivariantMap_eq_zero_of_push_fixed (hC2 : C2) (hN1 : N1) (hN2 : N2) {a : κ} {ε : ℤˣ} {B : Type} [NormedField B] [Algebra κ B]
    (S : Sv P r) (E : El P b a ε) (Yx : TiltedEllipticCover E B) (X : ModelInDiscsAtInfinity M τ S.C) (hSr : M.ActsWithinComponentClasses k τ) (j : CoverHom E S)
    (hT : ∀ z, S.at z 0 = 0 → j z = 0) (hjg : ∀ σ, IsIsometryFixingField k σ → ∀ v, j (S.V.g σ v) = E.V.g σ (j v))
    (Ys : ℕ → Pic Ω F) (z'' : S.Z) (hz'' : X.PicardSequenceMapsTo Ys z'') (k'' : FinitePadicSubfield l)
    (hk'' : ∀ h, IsIsometryFixingField k'' h → IsIsometryFixingField k h ∧ Pic.push (τ h) (Ys 0) = Ys 0) : j z'' = 0 := by
  apply (hC2 l f 0 k ρ R E.toSv.K P E.toSv.D E.toSv.C E.toSv.V (j z'')).1
  refine ⟨k'', fun h hh _ => ?_⟩
  obtain ⟨hGh, hfix⟩ := hk'' h hh
  have ha := coverPointGaloisEquivariant_of hN1 hN2 l f r k ρ R Ω κ F B P b a ε E Yx M τ S X hSr h _ z'' hGh hz''
  obtain ⟨h1, e1⟩ := ha 0
  obtain ⟨h0, e0⟩ := hz'' 0
  have hTz : S.at (S.V.g h z'' - z'') 0 = 0 := by
    show S.at (S.V.g h z'') 0 - S.at z'' 0 = 0
    rw [e1, e0, sub_eq_zero]
    congr 1
    exact Subtype.ext hfix
  have := hT _ hTz
  rw [j.map_sub, hjg h hGh] at this
  exact sub_eq_zero.1 this
end G
end PadicSections.G.LocalCurveModels
