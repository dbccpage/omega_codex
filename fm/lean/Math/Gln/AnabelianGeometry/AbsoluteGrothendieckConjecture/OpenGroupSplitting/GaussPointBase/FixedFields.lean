import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.RamifiedBase.RamifiedExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.Base

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def inertiaFixingSubgroup (K : IntermediateField (completedMaxUnramified p) ℂ_[p]) : Subgroup (padicInertiaSubgroup p) :=
  fixingSubgroup (padicInertiaSubgroup p) (K : Set ℂ_[p])

theorem mem_fixH (K : IntermediateField (completedMaxUnramified p) ℂ_[p]) (τ : padicInertiaSubgroup p) :
    τ ∈ inertiaFixingSubgroup K ↔ ∀ x ∈ K, τ • x = x :=
  mem_fixingSubgroup_iff (padicInertiaSubgroup p)

theorem isClosed_finite_intermediateField₂ (K : IntermediateField (completedMaxUnramified p) ℂ_[p]) [FiniteDimensional (completedMaxUnramified p) K] :
    IsClosed (K : Set ℂ_[p]) :=
  AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms.isClosed_finite_intermediateField p (completedMaxUnramified p) (completedMaxUnramified_closed p) K

theorem mem_intermediateField_of_mem_completedMaxUnramified (K : IntermediateField (completedMaxUnramified p) ℂ_[p]) {x : ℂ_[p]} (hx : x ∈ completedMaxUnramified p) :
    x ∈ K :=
  K.algebraMap_mem ⟨x, hx⟩

theorem isOpen_inertia_stabilizer_algebraic (a : PadicAlgCl p) :
    IsOpen {τ : padicInertiaSubgroup p | τ • (a : ℂ_[p]) = a} := by
  have h1 : {τ : padicInertiaSubgroup p | τ • (a : ℂ_[p]) = a} =
      Subtype.val ⁻¹' (MulAction.stabilizer (padicAbsGaloisGroup p) a : Set (padicAbsGaloisGroup p)) := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
      AlgEquiv.smul_def]
    rw [padicAbsGalois_subgroup_smul_def, padicAbsGalois_smul_coe]
    exact ⟨fun h => AbsoluteGrothendieck.PadicGaloisTowers.Gal.padicAlgCl_coe_injective h, fun h => congrArg (fun z : PadicAlgCl p => (z : ℂ_[p])) h⟩
  rw [h1]
  exact (stabilizer_isOpen_of_isIntegral _).preimage continuous_subtype_val

theorem inertia_smul_eq_of_mem_adjoin (S : Set ℂ_[p]) (τ : padicInertiaSubgroup p) (hτ : ∀ x ∈ S, τ • x = x) :
    ∀ x ∈ IntermediateField.adjoin (completedMaxUnramified p) S, τ • x = x := by
  intro x hx
  have hle : IntermediateField.adjoin (completedMaxUnramified p) S ≤ padicComplexFixedField τ :=
    IntermediateField.adjoin_le_iff.2 (fun y hy => by
      show galoisExtendCompletion (τ : padicAbsGaloisGroup p) y = y
      rw [← padicAbsGalois_smul_def, ← padicAbsGalois_subgroup_smul_def]
      exact hτ y hy)
  have h3 : galoisExtendCompletion (τ : padicAbsGaloisGroup p) x = x := hle hx
  rw [padicAbsGalois_subgroup_smul_def, padicAbsGalois_smul_def]
  exact h3

structure finiteExtOpenFixer {h : ℕ} (act : OpenInertiaAction p h) (m : ℕ) where
  K : IntermediateField (completedMaxUnramified p) ℂ_[p]
  fd : FiniteDimensional (completedMaxUnramified p) K
  fix_open : IsOpen (inertiaFixingSubgroup K : Set (padicInertiaSubgroup p))
  fix_le : inertiaFixingSubgroup K ≤ act.G
  pi_mem : rootOfPPadicComplex p m ∈ K

instance finiteExtOpenFixer.inst {h : ℕ} {act : OpenInertiaAction p h} {m : ℕ} (Q : finiteExtOpenFixer act m) :
    FiniteDimensional (completedMaxUnramified p) Q.K := Q.fd

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.Base
