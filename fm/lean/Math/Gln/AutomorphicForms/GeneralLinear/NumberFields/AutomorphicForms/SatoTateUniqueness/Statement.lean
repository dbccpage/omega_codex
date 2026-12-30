import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.UniquenessStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.SatoTate.Statement

open NumberField Filter Topology RamanujanSelberg Matrix

set_option linter.dupNamespace false
noncomputable section
namespace GeneralLinearForms.MainStatements₂.Unique3
open Shape LanglandsGroupUniqueness
variable {L : Langlands} (s : Splitting L) {K : Type} [Field K] [NumberField K] (ε : K →+* Qbar)

abbrev Fix : Subgroup (Qbar ≃ₐ[ℚ] Qbar) := ⨅ a, MulAction.stabilizer (Qbar ≃ₐ[ℚ] Qbar) (ε a)
abbrev Part : Subgroup s.G := pre (into s) (L.sub ε)
def toGaloisGroupOfExtension : Part s ε →ₜ* Fix ε :=
  ⟨((gal s).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun x => x.2, ((gal s).continuous.comp continuous_subtype_val).subtype_mk _⟩
def FrK (v : Pl K) (x : Part s ε) : Prop := Fr s ε v x

structure OnGood (K : Type) [Field K] [NumberField K] : Prop where
  same (L L' : Langlands) (s : Splitting L) (s' : Splitting L') (ε : K →+* Qbar) : IsModel K L → IsModel K L' → Same (FrK s ε) (FrK s' ε) (toGaloisGroupOfExtension s ε) (toGaloisGroupOfExtension s' ε)
  images (L L' : Langlands) (s : Splitting L) (s' : Splitting L') (ε : K →+* Qbar) : IsModel K L → IsModel K L' → Canonical (FrK s ε) (FrK s' ε) (toGaloisGroupOfExtension s ε) (toGaloisGroupOfExtension s' ε)
  cuspidal (L L' : Langlands) (ε ε' : K →+* Qbar) (π : CuspidalRep K) (ρ : UnitaryRep (L.sub ε) π.n) (ρ' : UnitaryRep (L'.sub ε') π.n) : IsModel K L → IsModel K L' →
    L.IsParameter ε {π} ρ → L'.IsParameter ε' {π} ρ' → LowRank π.n ∨ ¬ Sato2.Lacunary π.roots → ∃ B : ComplexUnitaryGroup₂ π.n, (Set.range fun z => B * ρ z * B⁻¹) = Set.range ρ'

end GeneralLinearForms.MainStatements₂.Unique3
