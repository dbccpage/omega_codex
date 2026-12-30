import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CommutatorSubmodule.RestrictedRepresentation
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CommutatorSubmodule.FractionFieldKernel
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CommutatorSubmodule.GroupAlgebraMatrices
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GroupAlgebraProjector.Main

noncomputable section

open Matrix

namespace PadicSections
namespace G
namespace Hzk

section
variable {W : Type} [CommRing W] [IsDomain W] [IsPrincipalIdealRing W] {r : ℕ}
  (N : Submodule W (Fin r → W))

theorem matrix_ext_coordEmbedding (M M' : Matrix (Fin (SubmodulePidRank N)) (Fin (SubmodulePidRank N)) W)
    (h : ∀ v, SubmoduleCoordEmbedding N (M.mulVec v) = SubmoduleCoordEmbedding N (M'.mulVec v)) : M = M' := by
  ext i j
  have := congrFun (submoduleCoordEmbedding_inj N (h (Pi.single j 1))) i
  simpa [Matrix.mulVec_single_one] using this

theorem fractionVector_add {n : ℕ} (a b : Fin n → W) :
    FractionVector (a + b) = FractionVector a + FractionVector b := by
  funext i; simp [FractionVector]

theorem fractionVector_zero {n : ℕ} : FractionVector (0 : Fin n → W) = 0 := by
  funext i; simp [FractionVector]

end

theorem restrictedRep_stable_submodule_fin_one {W : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CharZero W]
    [Finite (IsLocalRing.ResidueField W)] [IsAdicComplete (IsLocalRing.maximalIdeal W) W]
    (ϖ : W) (hϖ : Irreducible ϖ)
    {Mo : Type} [Monoid Mo] {HH : Type} [Group HH] (ia : HH →* Mo) {r : ℕ}
    (Rt : Mo →* Matrix (Fin r) (Fin r) W)
    {G : Type} [Group G] [Fintype G] (ρ : Representation W G (Fin r → W))
    (hρN : ∀ g, ∀ x ∈ N0M Rt, ρ g x ∈ N0M Rt) (S T : Set HH)
    (hcomm : ∀ k ∈ T, ∀ g x, ρ g ((Rt (ia k)).mulVec x) = (Rt (ia k)).mulVec (ρ g x))
    (hLev : ∀ E' : Submodule W (Fin 1 → Fin r → W), (∀ m ∈ E', ∀ c, m c ∈ N0M Rt) →
      (∀ h ∈ S, ∀ m ∈ E', (fun c => (Rt (ia h)).mulVec (m c)) ∈ E') →
      ∃ I : ℕ → Set (G → Fin 1 → W),
        (∀ κ, ∀ i ∈ I κ, ∀ x ∈ N0M Rt, ∃ e ∈ E', ∃ z : Fin 1 → Fin r → W,
          repSumAction ρ i x = e + ϖ ^ κ • z) ∧
        ∀ κ κ₁, κ₁ ≤ κ → ∀ ph : Matrix (Fin 1) (Fin 1) (MonoidAlgebra W G),
          (∀ i ∈ I κ, ∀ c, ∃ z : MonoidAlgebra W G, ph.mulVec (monoidAlgebraVector i) c = ϖ ^ κ₁ • z) →
          ∀ m ∈ E', ∃ z : Fin 1 → Fin r → W, monoidAlgebraMatrixAction ρ ph m = ϖ ^ κ₁ • z) :
    ∀ Z : Submodule (FractionRing W) (Fin (SubmodulePidRank (N0M Rt)) → FractionRing W),
      StableBy (RestrictedGroupRep Rt ia) S Z →
      ∃ Z' : Submodule (FractionRing W) (Fin (SubmodulePidRank (N0M Rt)) → FractionRing W),
        IsCompl Z Z' ∧ StableBy (RestrictedGroupRep Rt ia) T Z' := by
  intro Z hZ
  set β := SubmoduleCoordEmbedding (N0M Rt) with hβ
  let E' : Submodule W (Fin 1 → Fin r → W) :=
    { carrier := {m | ∃ v, FractionVector v ∈ Z ∧ m = fun _ => β v}
      add_mem' := by
        rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
        exact ⟨v + w, by rw [fractionVector_add]; exact Z.add_mem hv hw, by funext; simp [map_add]⟩
      zero_mem' := ⟨0, by rw [fractionVector_zero]; exact Z.zero_mem, by funext; simp⟩
      smul_mem' := by
        rintro a _ ⟨v, hv, rfl⟩
        exact ⟨a • v, by rw [fractionVector_smul]; exact Z.smul_mem _ hv, by funext; simp [map_smul]⟩ }
  have hE'N : ∀ m ∈ E', ∀ c, m c ∈ (N0M Rt) := by
    rintro _ ⟨v, _, rfl⟩ c
    exact submoduleCoordEmbedding_mem (N0M Rt) v
  have hE'S : ∀ h ∈ S, ∀ m ∈ E', (fun c => (Rt (ia h)).mulVec (m c)) ∈ E' := by
    rintro h hh _ ⟨v, hv, rfl⟩
    refine ⟨(RestrictedMonoidRep Rt (ia h)).mulVec v, ?_, ?_⟩
    · rw [← map_mulVec_fractionVector]
      exact hZ h hh _ hv
    · funext c
      exact (coordEmbedding_restrictedRep_mulVec Rt (ia h) v).symm
  obtain ⟨I, h1, h2⟩ := hLev E' hE'N hE'S
  obtain ⟨A, m0, r0, hA, hA1, hA2⟩ := K8_holds W ϖ hϖ G (Fin r → W) ρ (N0M Rt) hρN 1 E' hE'N I h1 h2
  set T1 : Module.End W (Fin r → W) := ρ.asAlgebraHom (A 0 0) with hT1
  have hph : ∀ (y : Fin 1 → Fin r → W) c, monoidAlgebraMatrixAction ρ A y c = T1 (y 0) := by
    intro y c
    fin_cases c
    simp [monoidAlgebraMatrixAction, hT1]
  have hT1N : ∀ x ∈ (N0M Rt), T1 x ∈ (N0M Rt) := asAlgebraHom_apply_mem_of_invariant ρ (N0M Rt) hρN _
  set P := RestrictedEndMatrix (N0M Rt) T1 hT1N with hP
  have hPs : ∀ v, β (P.mulVec v) = T1 (β v) := restrictedEndMatrix_spec (N0M Rt) T1 hT1N
  have hTT : ∀ x, T1 (T1 x) = ϖ ^ m0 • T1 x := by
    intro x
    have := congrFun (congrArg (fun M => monoidAlgebraMatrixAction ρ M (fun _ => x)) hA) 0
    simp only [monoidAlgebraMatrixAction_mul, groupAlgebraAct_smul_matrix] at this
    rw [hph, hph, Pi.smul_apply, hph] at this
    exact this
  have hPP : P * P = ϖ ^ m0 • P := by
    apply matrix_ext_coordEmbedding (N0M Rt)
    intro v
    rw [← Matrix.mulVec_mulVec, hPs, hPs, hTT, Matrix.smul_mulVec, map_smul, hPs]
  have hne : ∀ k : ℕ, ϖ ^ k ≠ 0 := fun k => pow_ne_zero _ hϖ.ne_zero
  have H1 : ∀ u, ∃ e : W, e ≠ 0 ∧ FractionVector (e • P.mulVec u) ∈ Z := by
    intro u
    obtain ⟨v, hv, hv'⟩ := hA2 (fun _ => β u) (fun _ => submoduleCoordEmbedding_mem (N0M Rt) u)
    have e0 := congrFun hv' 0
    simp only [Pi.smul_apply, hph] at e0
    have : ϖ ^ r0 • P.mulVec u = v := by
      apply submoduleCoordEmbedding_inj (N0M Rt)
      rw [map_smul, hPs]; exact e0
    exact ⟨ϖ ^ r0, hne r0, by rw [this]; exact hv⟩
  have H2 : ∀ u, FractionVector u ∈ Z → ∃ e : W, e ≠ 0 ∧ ∃ w, e • u = P.mulVec w := by
    intro u hu
    obtain ⟨y, hy, hy'⟩ := hA1 (fun _ => β u) ⟨u, hu, rfl⟩
    obtain ⟨w, hw⟩ := submoduleCoordEmbedding_surj (N0M Rt) (y 0) (hy 0)
    have e0 := congrFun hy' 0
    simp only [Pi.smul_apply, hph, ← hw] at e0
    refine ⟨ϖ ^ r0, hne r0, w, ?_⟩
    apply submoduleCoordEmbedding_inj (N0M Rt)
    rw [map_smul, hPs]; exact e0
  refine ⟨LinearMap.ker (Matrix.toLin' (P.map (algebraMap W (FractionRing W)))),
    isCompl_ker_toLin_map_fractionRing P (ϖ ^ m0) (hne m0) hPP Z H1 H2, ?_⟩
  intro k hk z hz
  have hc : RestrictedMonoidRep Rt (ia k) * P = P * RestrictedMonoidRep Rt (ia k) := by
    apply matrix_ext_coordEmbedding (N0M Rt)
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, coordEmbedding_restrictedRep_mulVec, hPs, hPs, coordEmbedding_restrictedRep_mulVec]
    have := asAlgebraHom_apply_comm_of_equivariant ρ (Matrix.toLin' (Rt (ia k)))
      (fun g x => by simpa using hcomm k hk g x) (A 0 0) (β v)
    simpa using this.symm
  exact mulVec_mem_ker_toLin_map_fractionRing P (RestrictedMonoidRep Rt (ia k)) hc z hz

end Hzk
end G
end PadicSections
