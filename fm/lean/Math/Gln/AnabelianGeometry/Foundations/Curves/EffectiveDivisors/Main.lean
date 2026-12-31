import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.Part01
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.Part02
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.Part03
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.Part04
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.NonspecialTranslate
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.Part05

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem y1_of (hFi : InfiniteFibreProperty) (hPp : MultiplicationByIntegerProperty) (hDe : DerivationStatement) : Y1 := by
  have hTk := DegreeZeroDivisorField.tk hPp
  have hWd := NonspecialTranslate.wd hDe
  have hCo := GenericPointUniqueness.co hWd
  have hI := FixedIntegerMultiples.y1I hCo hTk
  have hO := GaloisActionAdditivity.y1O hCo hTk hWd
  have hF := EffectiveDivisorDifferenceMap.y1F hFi hI
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C hC T₀ Φ d η i hJ hT₀ ι hι n₀ hn₀ π hπ hg
  exact ⟨hI p K k Ω hp hU h T hT C hC T₀ Φ d η i hJ hT₀ ι hι n₀ hn₀ π hπ hg,
    fun hN => ⟨hO p K k Ω hp hU h T hT C hC T₀ Φ d η i hJ hT₀ ι hι n₀ hn₀ π hπ hg hN,
      hF p K k Ω hp hU h T hT C hC T₀ Φ d η i hJ hT₀ ι hι n₀ hn₀ π hπ hg hN⟩⟩

end PadicSections.G.Mv
