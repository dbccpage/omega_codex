import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.UnitFiltration.FinitePowerClasses
namespace AbsoluteGrothendieck.LocalSteinbergForms.FiltrationPartA
open AbsoluteGrothendieck.LocalSteinbergForms.SteinbergSymbolBasics
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem filtrationPartAOfPartB_holds : FiltrationPartAOfPartB p := by
  intro K _ _ ρ e ζ B F
  exact ⟨residue_frobenius_surjective_of_isCompact B.odd B.normp B.cpt, powerClass_mem_unitFiltration_one B, fun a ha hae hpa => unitFiltration_le_succ_of_dvd B a ha hae hpa, finite_powerClasses_of_filtrationPartB B F⟩

theorem existsFiltration_of_filtrationPartBOfBase (hB : FiltrationPartBOfBase p) : ExistsFiltration p := by
  intro h2 E _ ζ hζ
  obtain ⟨ρ, e, B⟩ := unitFiltration_base p h2 E ζ hζ
  have F := hB E ρ e ζ B
  exact ⟨ρ, e, { toBase := B, toFiltrationPartA := filtrationPartAOfPartB_holds p E ρ e ζ B F, toFilB := F }⟩

end
end AbsoluteGrothendieck.LocalSteinbergForms.FiltrationPartA
