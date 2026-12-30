import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Cover
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.HondaModule.WeilPairing
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TowerExistence
namespace ArtinSoluble.L.Loc
variable {p : ℕ} [Fact p.Prime]

theorem exists_curve (odd : p ≠ 2) (z : P.Roots p) : ∃ 𝔈 : Curve p, 𝔈.toRoots = z := Std.exists_curve odd z
theorem nonempty_model (𝔈 : Curve p) (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K] : Nonempty (Model 𝔈 K) := 
  LocalModelProperties.nonempty 𝔈 (unramifiedQuadratic_le_iff_hasQuad.2 ‹_›)

theorem exists_legs {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (U : C.Rec.Unif p K) :
    ∃ Λ : Legs F, Λ.U = U := by
  obtain ⟨T⟩ := C.Rec.exists_tower U (N := F.m + F.a) (by rw [F.finrank_eq, Model.a]; ring) (Nat.succ_pos _)
  exact (T.exists_iso (j := F.m) (by simp [Model.a]) F.isInd).elim (F.exists_legs_of_iso T)

end ArtinSoluble.L.Loc
