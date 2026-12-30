import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.OrderStatement

noncomputable section

namespace PadicSections
namespace G

theorem partnerCharacters_of_parts (hPL : PartnerOfProLHasLPowerOrder) (hR : InducedCharactersAsKummerSums) (hE : KummerExponentExists) (hW : KummerRootsExist) (hZ : KummerValuesInConstantUnits) :
    FrobeniusCorrespondenceProLClause := by
  intro hR1 hR2 p l _ hl hpl ka K _ _ _ _ _ hK D hRD io ch hKo m t ht htc e1 he1 MD
  intro m' b hm hb g hg hgl hgbar x hxs x' hx's hx hx' M _ hMo ψ hψ
  obtain ⟨P₀, Bp, hmon, hco, hsep, hBne, om, c, hreal⟩ :=
    hR p l hl hpl ka K hK D hRD io ch hKo m t ht htc e1 he1 m' b hm hb x hx M hMo ψ hψ
  obtain ⟨N, hN, Th, hTh, hThv⟩ :=
    hR2 p l hl hpl ka K hK D hRD io ch hKo m t ht htc e1 he1 m' b hm hb P₀ Bp hmon hco hsep hBne om
  obtain ⟨e, he⟩ := hE p l hl hpl ka K hK D hRD io ch hKo m t ht htc e1 he1 b hb P₀.natDegree
  obtain ⟨w, hw⟩ := hW p l hl hpl ka K hK D hRD io ch hKo m t ht htc e1 he1 m' b hm hb P₀ Bp
  obtain ⟨zf, hzf⟩ := hZ p l hl hpl ka K hK D hRD io ch hKo m t ht htc e1 he1 m' b hm hb P₀ Bp
    hco hBne x hx e w hw
  obtain ⟨zf', hzf'⟩ := hZ p l hl hpl ka K hK D hRD io ch hKo m t ht htc e1 he1 m' b hm hb P₀ Bp
    hco hBne x' hx' e w hw
  have h1 := hThv g x hxs e he w hw zf hzf
  have h2 := hThv g x' hx's e he w hw zf' hzf'
  obtain ⟨a, ha⟩ := hPL hR1 p l hl hpl ka K hK D hRD io ch hKo m t ht htc e1 he1 m' b hm g hg hgl
    x hxs hx M hMo
  obtain ⟨a', ha'⟩ := hPL hR1 p l hl hpl ka K hK D hRD io ch hKo m t ht htc e1 he1 m' b hm g hg hgl
    x' hx's hx' M hMo
  rw [hreal x hx ⟨a, ha⟩ e he w hw zf hzf, hreal x' hx' ⟨a', ha'⟩ e he w hw zf' hzf', ← h1, ← h2]

end G
end PadicSections

end
