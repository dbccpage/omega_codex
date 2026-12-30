import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Statement

open NumberField

namespace GeneralLinearForms.MainStatements₂

def Reached (K : Type) [Field K] [NumberField K] : Prop := ∀ 𝒯 : FieldClass, 𝒯 ℚ →
  (∀ (k E : Type) [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E] [IsGalois k E], Group.IsSolvable Gal(E/k) → 𝒯 k → 𝒯 E) → 𝒯 K

structure GoodFieldComplements : Prop where
  towers (F : Type) [Field F] [NumberField F] : Reached F → Good F
  free : UnconditionalComplements
  fields (F : Type) [Field F] [NumberField F] : Good F → ComplementsOverField Good F
  group : ∃ L : Langlands, LanglandsGroupComplements L ∧ ∀ (F : Type) [Field F] [NumberField F], Good F → L.GoodLaws F ∧ LanglandsGroupLawsOverField Good L F

end GeneralLinearForms.MainStatements₂
