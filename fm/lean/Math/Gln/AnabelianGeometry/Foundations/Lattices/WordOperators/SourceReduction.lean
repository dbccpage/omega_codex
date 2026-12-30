import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.SourceStatements

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet

theorem sourceMatrixBound_of_idempotent_conjugate_bound_swap (hM : MinimalRankIdempotent) (hC : ConjugateIdempotentWords) (hU : PatternValuationBound) (hS : TracePowerSwap) : SourceMatrixBound := by
  intro p _ K _ X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK
  obtain ⟨rh, c0, e, ep, ev, exponentialPolynomialValue, hMD, hBd, hWep⟩ := hM p K X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK
  obtain ⟨c, ej, ejv, hCD, hWj⟩ := hC p K X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK
  obtain ⟨C, hCc, hCB⟩ := hBd (c + X.J * c0)
  refine ⟨C, rh, c0, fun m hm => ⟨m + c + X.J * c0 + 1, fun ka hka => ?_⟩⟩
  obtain ⟨wep, w0, w1, w2, w3⟩ := hWep ka
  obtain ⟨wj, v0, v1, v2, v3, v4, v5⟩ := hWj ka
  refine ⟨wep, wj, w0, v0, w1, v1, v2, w2, v3, v4, ?_⟩
  intro f1 ga0 t1 t2 t3 t4 t5 n₀ hn₀ N i d ta cc hN hpat
  obtain ⟨kk, kv, g, g', gv, g'v, hcut, hg'F, hg, hgv, hmu⟩ := hU p K X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK c0 e ep ev exponentialPolynomialValue hMD
    c ej ejv hCD m ka (by omega) (by omega) (by omega) wep wj w0 v0 ⟨w1, w2, w3⟩
    ⟨v1, v2, v3, v4, v5⟩ f1 ga0 t1 t2 t3 t4 t5 n₀ hn₀ N i d ta cc hN hpat
  obtain ⟨n', B, hB1, hBr, hBc, hBt⟩ := hCB g g' gv g'v hg'F hg hgv ka (by omega) hmu
  refine ⟨n', rh, B, le_rfl, hB1, hBr, hBc, fun m' hm' u hu hst => ?_⟩
  obtain ⟨tt, htt, hle⟩ := hBt ka (by omega) m' hm'
  refine ⟨tt, ?_, hle⟩
  rw [hS p K X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK c0 e ep ev exponentialPolynomialValue hMD c ej ejv hCD ka wep wj ⟨w1, w2, w3⟩
    ⟨v1, v2, v3, v4, v5⟩ _ kk kv g gv hcut u hu m' hm' hst]
  exact htt

end WordOperatorStatements
end G
end PadicSections
