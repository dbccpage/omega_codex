import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CommutatorSubmodule.RestrictedRepresentation
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CommutatorSubmodule.FractionFieldKernel
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CommutatorSubmodule.GroupAlgebraMatrices
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GroupAlgebraProjector.Main

noncomputable section

open Matrix

namespace PadicSections
namespace G
namespace Hzk

theorem matrix_ext_mulVec {R : Type} [CommRing R] {n : ℕ} (M M' : Matrix (Fin n) (Fin n) R)
    (h : ∀ v, M.mulVec v = M'.mulVec v) : M = M' := by
  ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (h (Pi.single j 1)) i

theorem exists_matrix_map_eq_smul_fractionRing {W : Type} [CommRing W] [IsDomain W] {n : ℕ}
    (c : Matrix (Fin n) (Fin n) (FractionRing W)) :
    ∃ d : W, d ≠ 0 ∧ ∃ C : Matrix (Fin n) (Fin n) W,
      C.map (algebraMap W (FractionRing W)) = algebraMap W (FractionRing W) d • c := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors W)
    (Finset.univ : Finset (Fin n × Fin n)) (fun ij => c ij.1 ij.2)
  choose C hC using fun i j => hb (i, j) (Finset.mem_univ _)
  refine ⟨b, nonZeroDivisors.ne_zero b.2, Matrix.of C, ?_⟩
  ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply]
  rw [hC i j]
  simp [Algebra.smul_def]

theorem restrictedRep_stable_submodule_fin_two {W : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CharZero W]
    [Finite (IsLocalRing.ResidueField W)] [IsAdicComplete (IsLocalRing.maximalIdeal W) W]
    (ϖ : W) (hϖ : Irreducible ϖ)
    {Mo : Type} [Monoid Mo] {HH : Type} [Group HH] (ia : HH →* Mo) {r : ℕ}
    (Rt : Mo →* Matrix (Fin r) (Fin r) W)
    {G : Type} [Group G] [Fintype G] (ρ : Representation W G (Fin r → W))
    (hρN : ∀ g, ∀ x ∈ N0M Rt, ρ g x ∈ N0M Rt) (S T : Set HH)
    (hcomm : ∀ k ∈ T, ∀ g x, ρ g ((Rt (ia k)).mulVec x) = (Rt (ia k)).mulVec (ρ g x))
    (hLev : ∀ E' : Submodule W (Fin 2 → Fin r → W), (∀ m ∈ E', ∀ c, m c ∈ N0M Rt) →
      (∀ h ∈ S, ∀ m ∈ E', (fun c => (Rt (ia h)).mulVec (m c)) ∈ E') →
      ∃ I : ℕ → Set (G → Fin 2 → W),
        (∀ κ, ∀ i ∈ I κ, ∀ x ∈ N0M Rt, ∃ e ∈ E', ∃ z : Fin 2 → Fin r → W,
          repSumAction ρ i x = e + ϖ ^ κ • z) ∧
        ∀ κ κ₁, κ₁ ≤ κ → ∀ ph : Matrix (Fin 2) (Fin 2) (MonoidAlgebra W G),
          (∀ i ∈ I κ, ∀ c, ∃ z : MonoidAlgebra W G, ph.mulVec (monoidAlgebraVector i) c = ϖ ^ κ₁ • z) →
          ∀ m ∈ E', ∃ z : Fin 2 → Fin r → W, monoidAlgebraMatrixAction ρ ph m = ϖ ^ κ₁ • z) :
    ∀ c : Matrix (Fin (SubmodulePidRank (N0M Rt))) (Fin (SubmodulePidRank (N0M Rt))) (FractionRing W),
      (∀ k ∈ S, c * fracMat (RestrictedGroupRep Rt ia k) = fracMat (RestrictedGroupRep Rt ia k) * c) →
      ∀ g ∈ T, c * fracMat (RestrictedGroupRep Rt ia g) = fracMat (RestrictedGroupRep Rt ia g) * c := by
  intro c hcS k hk
  set β := SubmoduleCoordEmbedding (N0M Rt) with hβ
  have hinj : Function.Injective (fun M : Matrix (Fin (SubmodulePidRank (N0M Rt))) (Fin (SubmodulePidRank (N0M Rt))) W =>
      M.map (algebraMap W (FractionRing W))) := Matrix.map_injective algebraMap_fractionRing_injective
  have hfr : ∀ h, fracMat (RestrictedGroupRep Rt ia h) = (RestrictedMonoidRep Rt (ia h)).map (algebraMap W (FractionRing W)) := fun h => rfl
  obtain ⟨d, hd, C, hC⟩ := exists_matrix_map_eq_smul_fractionRing c
  have hd' : (algebraMap W (FractionRing W)) d ≠ 0 := algebraMap_fractionRing_ne_zero d hd
  have hCS : ∀ h ∈ S, C * RestrictedMonoidRep Rt (ia h) = RestrictedMonoidRep Rt (ia h) * C := by
    intro h hh
    apply hinj
    simp only [Matrix.map_mul, hC, ← hfr, Matrix.smul_mul, Matrix.mul_smul, hcS h hh]
  let E' : Submodule W (Fin 2 → Fin r → W) :=
    { carrier := {m | ∃ v, m 0 = β (d • v) ∧ m 1 = β (C.mulVec v)}
      add_mem' := by
        rintro a b ⟨v, hv0, hv1⟩ ⟨w, hw0, hw1⟩
        refine ⟨v + w, ?_, ?_⟩
        · simp [hv0, hw0, smul_add, map_add]
        · simp [hv1, hw1, Matrix.mulVec_add, map_add]
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := by
        rintro a m ⟨v, hv0, hv1⟩
        refine ⟨a • v, ?_, ?_⟩
        · simp [hv0, smul_comm d a v, map_smul]
        · simp [hv1, Matrix.mulVec_smul, map_smul] }
  have hmem : ∀ (m : Fin 2 → Fin r → W), m ∈ E' ↔ ∃ v, m 0 = β (d • v) ∧ m 1 = β (C.mulVec v) :=
    fun m => Iff.rfl
  have hE'N : ∀ m ∈ E', ∀ c, m c ∈ (N0M Rt) := by
    rintro m ⟨v, hv0, hv1⟩ c
    fin_cases c
    · simp only [Fin.zero_eta]; rw [hv0]; exact submoduleCoordEmbedding_mem (N0M Rt) _
    · simp only [Fin.mk_one]; rw [hv1]; exact submoduleCoordEmbedding_mem (N0M Rt) _
  have hE'S : ∀ h ∈ S, ∀ m ∈ E', (fun c => (Rt (ia h)).mulVec (m c)) ∈ E' := by
    rintro h hh m ⟨v, hv0, hv1⟩
    refine ⟨(RestrictedMonoidRep Rt (ia h)).mulVec v, ?_, ?_⟩
    · show (Rt (ia h)).mulVec (m 0) = _
      rw [hv0, ← coordEmbedding_restrictedRep_mulVec, Matrix.mulVec_smul]
    · show (Rt (ia h)).mulVec (m 1) = _
      rw [hv1, ← coordEmbedding_restrictedRep_mulVec, Matrix.mulVec_mulVec, ← hCS h hh, ← Matrix.mulVec_mulVec]
  obtain ⟨I, h1, h2⟩ := hLev E' hE'N hE'S
  obtain ⟨A, m0, r0, -, hA1, hA2⟩ := K8_holds W ϖ hϖ G (Fin r → W) ρ (N0M Rt) hρN 2 E' hE'N I h1 h2
  set L : Module.End W (Fin r → W) := Matrix.toLin' (Rt (ia k)) with hL
  have hLρ : ∀ g x, ρ g (L x) = L (ρ g x) := fun g x => by simpa [hL] using hcomm k hk g x
  have hLN : ∀ x ∈ (N0M Rt), L x ∈ (N0M Rt) := fun x hx => by simpa [hL] using mulVec_mem_commutator_submodule Rt (ia k) x hx
  set e := ϖ ^ r0 * ϖ ^ r0 with he
  have hne : e ≠ 0 := mul_ne_zero (pow_ne_zero _ hϖ.ne_zero) (pow_ne_zero _ hϖ.ne_zero)
  have hL' : ∀ u, L (β u) = β ((RestrictedMonoidRep Rt (ia k)).mulVec u) := fun u => by
    rw [hL, Matrix.toLin'_apply, coordEmbedding_restrictedRep_mulVec]
  have key : ∀ v, (RestrictedMonoidRep Rt (ia k)).mulVec (C.mulVec v) =
      C.mulVec ((RestrictedMonoidRep Rt (ia k)).mulVec v) := by
    intro v
    set m : Fin 2 → Fin r → W := ![β (d • v), β (C.mulVec v)] with hmdef
    have hm : m ∈ E' := ⟨v, rfl, rfl⟩
    obtain ⟨y, hy, hy'⟩ := hA1 _ hm
    have hy2 : ∀ c, L (y c) ∈ (N0M Rt) := fun c => hLN _ (hy c)
    have hcomp : ∀ c, (ϖ ^ r0 • monoidAlgebraMatrixAction ρ A (fun c => L (y c))) c = e • L (m c) := by
      intro c
      rw [monoidAlgebraMatrixAction_comm ρ L hLρ, ← hy']
      simp only [Pi.smul_apply, map_smul, smul_smul, he]
    obtain ⟨w, hw0, hw1⟩ := hA2 (fun c => L (y c)) hy2
    rw [hcomp] at hw0 hw1
    have hm0 : m 0 = β (d • v) := rfl
    have hm1 : m 1 = β (C.mulVec v) := rfl
    rw [hm0, hL', ← map_smul, Matrix.mulVec_smul, smul_smul] at hw0
    rw [hm1, hL', ← map_smul] at hw1
    have hw : e • (RestrictedMonoidRep Rt (ia k)).mulVec v = w := by
      have := submoduleCoordEmbedding_inj (N0M Rt) hw0
      rw [mul_comm, ← smul_smul] at this
      exact smul_right_injective _ hd this
    have := submoduleCoordEmbedding_inj (N0M Rt) hw1
    rw [← hw, Matrix.mulVec_smul] at this
    exact smul_right_injective _ hne this
  have hkC : RestrictedMonoidRep Rt (ia k) * C = C * RestrictedMonoidRep Rt (ia k) := by
    apply matrix_ext_mulVec
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, key]
  have hm2 := congrArg (fun M => M.map (algebraMap W (FractionRing W))) hkC
  simp only [Matrix.map_mul, hC, ← hfr, Matrix.smul_mul, Matrix.mul_smul] at hm2
  exact (smul_right_injective _ hd' hm2).symm

end Hzk
end G
end PadicSections
