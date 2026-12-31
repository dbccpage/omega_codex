import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernel.KrasnerField
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycle
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EisensteinDifferentials
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.GammaKernelAssembly
open ArtinAllFields.EF.Op
open ArtinSoluble.L.Loc (Curve Model)
open ArtinSoluble.L.Op (Quad Good Witt)
open ArtinSoluble.C.Rec (Pole)

variable {p : ℕ} [Fact p.Prime]

abbrev OneStage {𝔈 : Curve p} {K : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] K] {k : Type} [Field k] [NumberField k]
    (Q : Quad p k 𝔈) (L : IntermediateField ℚ ArtinSoluble.Qb) [NumberField L] [Algebra k L] (F : Model 𝔈 K) : Type :=
  Stage Q L (fun _ : Unit => F)

def OneVariableSeparation {𝔈 : Curve p} {K : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] K] {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
    {L : IntermediateField ℚ ArtinSoluble.Qb} [NumberField L] [Algebra k L] {F : Model 𝔈 K} (𝔰 : OneStage Q L F) : Prop :=
  ∀ (t : Pole p Unit →₀ Witt p) α, IsUnit (t α) →
    ∃ φ : k → ℤ, Good 𝔰.cut (∅ : Set (Submodule k k)) φ ∧ ‖t.sum fun α c => (c : ℂ_[p]) * 𝔰.μ φ α‖ = 1

theorem exists_one_stage {𝔈 : Curve p} {K : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool)
    {k : Type} [Field k] [NumberField k] (Q : Quad p k 𝔈) :
    ∃ (L : IntermediateField ℚ ArtinSoluble.Qb) (_ : NumberField L) (_ : Algebra k L) (𝔰 : OneStage Q L F) (g : L →+* K),
      𝔰.s = s ∧ OneVariableSeparation 𝔰 ∧ (∀ x : k, ((g (algebraMap k L x) : K) : PadicAlgCl p) = Q.j (Q.σ x)) ∧
      ∀ x : L, 𝔰.X.π () (algebraMap L _ x) = g x := by
  obtain ⟨L, nf, alg, g, base, bij⟩ := exists_field Q K F.le
  obtain ⟨X, hX⟩ := ArtinSoluble.L.Op.exists_frame (Q := Q) (𝒦 := fun _ : Unit => K) (fun _ => g) (fun _ => base) bij
  obtain ⟨𝔭, μ, j, h, eis, hj, sep⟩ := exists_separate Q s
  have ne : j ≠ p := fun e => h (e ▸ dvd_rfl)
  obtain ⟨𝔰, -, hXe, hj', hs, hμ⟩ := exists_stage (fun _ : Unit => F) 𝔭 X eis hj ne
  refine ⟨L, nf, alg, 𝔰, g, hs, ?_, base, fun x => hXe ▸ hX () x⟩
  subst hj' hμ
  exact sep

end ArtinAllFieldsProofs.GammaKernelAssembly
