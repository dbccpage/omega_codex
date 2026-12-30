import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.SurfaceWordStatements
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeDigitSymbols

namespace PadicSections
namespace B

def pSurfLin {p w : ℕ} (Λ : PadicSections.MagnusFiltration.WordLinearData p w) : WeightedWordData p w where
  E := Λ.E
  fin := Λ.fin
  dec := Λ.dec
  wt := Λ.wt
  x := Λ.x
  x_inj := Λ.x_inj
  x_wt := Λ.x_wt
  wt_ge := Λ.wt_ge
  P := Λ.P
  P_deg := Λ.P_deg
  P_wt := Λ.P_wt
  P_sat := Λ.P_sat
  P_T := Λ.P_T
  P_nil := Λ.P_nil
  B1a := Λ.B1a
  B1 := Λ.B1
  B3i := Λ.B3i
  LinearMapCondition := Λ.LinearMapCondition

def pSurfFilt {p w r : ℕ} {Λ : PadicSections.MagnusFiltration.WordLinearData p w} {F : Type} [Group F]
    (Φ : PadicSections.MagnusFiltration.M3Filt Λ r F) : WordSymbolFiltration (pSurfLin Λ) r F where
  S := Φ.S
  anti := Φ.anti
  top := Φ.top
  comm := Φ.comm
  sg := Φ.sg
  symbol_mem_P := Φ.symbol_mem_P
  auxElement_mem := Φ.auxElement_mem
  symbolMul := Φ.symbolMul₂
  auxiliary_compat := Φ.auxiliary_compat
  succ_relation := Φ.succ_relation
  pow := Φ.pow

theorem magnus_surfaceGroupWordData_of_rankThreeSurfaceWords : PadicSections.MagnusFiltration.RankThreeSurfaceWords → SurfaceGroupWordData := by
  intro h p _ hp g hg F _ _ x hx ab hab hm hx1 e he w r hr
  obtain ⟨Λ, Φ, κ, gen, mulN, der, hs⟩ := h p hp g hg F x hx ab hab hm hx1 e he w r hr
  exact ⟨pSurfLin Λ, pSurfFilt Φ, κ, gen, mulN, der, hs⟩

end B
end PadicSections
