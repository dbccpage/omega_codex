import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.ArithmeticForms.ExtensionDerivations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.Setting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.ExtensionDerivations

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

open AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] {iK : K →+* ℂ_[p]} {d : ℕ}

variable (B : ho_Dat p CC K iK d) [CharZero K]
  (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]

def ho_D : Fin (ho_S B HH).g → CC → CC := Classical.choose (logDerivationsExist_thm p CC (ho_S B HH))

theorem ho_D_spec : isLogDerivations (ho_S B HH) (ho_D B HH) :=
  Classical.choose_spec (logDerivationsExist_thm p CC (ho_S B HH))

theorem ho_frame (U : Subgroup (padicInertiaSubgroup p)) (hU : IsOpen (U : Set (padicInertiaSubgroup p)))
    (hK : ∀ z : ℂ_[p], z ∈ fixSet U ↔ ∃ c : K, iK c = z)
    (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (hD' : ∀ k f, D' k (algebraMap (GaussCompletion K d) HH f) =
      algebraMap (GaussCompletion K d) HH (gaussCompletionPderiv K d k f)) :
    IsFrame iK d D' (ho_A B HH U hU hK) B.hg (ho_D B HH) (ho_j B HH) := by
  refine ⟨ho_D_spec B HH, fun f => ?_, fun c => ?_, fun a => ?_, fun z => ?_, fun k a => ?_⟩
  · rw [ho_j_alg, B.ι_norm]
  · show ho_j B HH (algebraMap (GaussCompletion K d) HH (gaussCompletionConst K d c)) = B.io (iK c)
    rw [ho_j_alg, B.ι_κ]
  · show ho_j B HH (algebraMap (GaussCompletion K d) HH (gaussCompletionVar K d a)) = B.S0.y (Fin.cast B.hg.symm a)
    rw [ho_j_alg, B.ι_θ]
  · exact ho_range B HH z
  · exact extension_embedding_derivation B HH (ho_D B HH) (ho_D_spec B HH) D' hD' k a

theorem arithmetic_form_exists : ArithmeticFormExists := by
  intro p _ U hU K _ _ _ _ iK hK d HH _ _ _ D' hD'
  obtain ⟨CC, _, _, _, _, _, S0, io, hg, hx0, hio, hioC⟩ := exists_gaussFieldSetting p (d + 1)
  obtain ⟨ι, hιn, hικ, hιθ⟩ := exists_isometry_gaussCompletion_setting (S := S0) d hg (io.comp iK)
    (fun c => (hio _).trans (hK.1 c)) (fun c => (hioC _).2 ⟨_, rfl⟩)
  let B : ho_Dat p CC K iK d :=
    { S0 := S0, hx0 := by rw [hx0]; exact zero_mem _, io := io, io_norm := hio, gaussEmbeddingRange := hioC,
      hg := hg, ι := ι, ι_norm := hιn, ι_κ := hικ, ι_θ := hιθ }
  exact ⟨CC, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ho_S B HH, ho_A B HH U hU hK.2, B.hg, ho_D B HH, ho_j B HH, rfl,
    ho_frame B HH U hU hK.2 D' hD'⟩

end AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

end
