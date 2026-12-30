import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.Jacobian
import Gln.AnabelianGeometry.Foundations.Curves.Models.GenusStatements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem large_order_classes_one_model (hoD : LargeOrderClassesJacobianData) (hMdE : MdE) (hDe : DerivationStatement) (hJac : Jac) : LargeOrderClassesOneModel := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg Ω _ _ _ _ hU hU' Fk _ _ hF hg hMo
  have hp : p.Prime := Fact.out
  obtain ⟨g', hg'2, hg'⟩ := hg
  have hgn : B.IsGenus k Fk ((g'.toNat : ℕ) : ℤ) := by rwa [Int.toNat_of_nonneg (by omega)]
  obtain ⟨M, hM⟩ := hMdE p k Ω hp hU' Fk hF g'.toNat hgn (by omega)
  obtain ⟨Δ⟩ := hDe p k k Ω hp hU' M.C hM.2.1.1
  obtain ⟨T, ⟨Φ, d, η, iJ, hJd⟩, hTok⟩ := hJac p k k Ω hp hU' M.C hM.2.1
  exact ⟨M, Δ, hM, hoD p l k Ω hp hlp hU' Fk M hM Δ T Φ d η iJ hJd hTok⟩

end PadicSections.G.Mv
