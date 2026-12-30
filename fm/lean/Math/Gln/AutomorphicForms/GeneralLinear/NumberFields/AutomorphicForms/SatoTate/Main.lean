import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.NumberFieldStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.AllFieldsStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Exponents
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.LarsenAlternative
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.TraceZeroMatrices
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.FourthMoments
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.HaarEquidistribution
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Semicircle
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.DegreeTwoCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.RankTwo
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.UpperHalfPlane

namespace GeneralLinearForms.Link.ST

theorem steps (K : Type) [Field K] [NumberField K] : RankTwo K ∧ St_all K ∧ St_exp K := by
  obtain ⟨L, _, _, ⟨Θ⟩, h⟩ := FiniteCoverTheory.Main.setting.world
  obtain ⟨Z, N, a⟩ := FiniteCoverTheory.Main.setting.closure Θ
  obtain ⟨ι, i⟩ := FiniteCoverTheory.Main.setting.infinite N h
  obtain ⟨Λ⟩ := (FiniteCoverTheory.Main.setting.labels h a i K).1
  have inf := st_inf Λ ι h a i
  have core := core_of Λ ι (st_law Λ) (st_norm Λ) inf fun _ _ n => ⟨mixedFourthMoments_holds n K, st_larsen n (st_proj n), st_haar n K⟩
  exact ⟨rankTwo_of Λ ι h a i core (st_chars _) fun J _ => st_circles J K, all_of Λ h a core (satoTateMoments_holds Λ), exp_of Λ ι h a i inf⟩

theorem joinTwo : JoinTwo := ⟨halfPlane (steps ℚ).1, fun K _ _ => (steps K).1⟩

theorem allRanks (K : Type) [Field K] [NumberField K] (forward : ModelCorollaries.Statement.Forward K) : AllRanks K := (steps K).2.1 forward

theorem joinLaw_of (A : JoinAll) (I : JoinInf) : JoinLaw := fun hI Q F hK hC hB K _ _ i b =>
  have f := ((A hI Q F hK hC hB K).1 i b).1
  ⟨allRanks K f, (steps K).2.2 f fun _ _ _ _ _ _ _ h a j Λ => (((I hI Q F hK hC hB K).1 i b).1 h a j Λ).1⟩

theorem bestLaw_of (B : BestEnd) : BestLaw := fun t Q F hK hC K _ _ =>
  have e := (B t Q F hK hC).2.2.2 K
  ⟨allRanks K e.1.1, (steps K).2.2 e.1.1 fun _ _ _ _ _ _ _ h a j Λ => (e.2.1.1 h a j Λ).1⟩

end GeneralLinearForms.Link.ST
