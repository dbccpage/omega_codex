import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.ThetaNonzeroToPoints
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusExpansions.CoefficientFormula

noncomputable section

namespace PadicSections
namespace G
namespace TwistMatrixCoefficients
open PadicSections.B PadicSections.O PadicSections.G.TwistSeriesSums PadicSections.G.SeriesFrobeniusShift PadicSections.G.TwistValuationPowers PadicSections.G.TwistCoefficients PadicSections.G.TwistSeriesIdentity

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem kf (p : ℕ) [hp : Fact p.Prime] [CharP k p] [CharP F p] [IsAlgClosed k]
    {V : HPlace k F} {t : F} {c d : k} (hd : d ^ p = c) (hT : IsUnif V (t - algebraMap k F c))
    (gr : F) (ur : Fin p → F) (hg : IsPBasisExpansion p t gr ur) (ar : ℕ → k)
    (ha : IsSer V (t - algebraMap k F c) ((t - algebraMap k F c) ^ p * gr) ar)
    (ahr : Fin (p - 1) → ℕ → k)
    (hah : ∀ s, IsSer V (t - algebraMap k F c) ((t - algebraMap k F c) * ur (FinPredSucc s)) (ahr s))
    (s : Fin (p - 1)) (M0 : ℕ) :
    ar (p * M0 + ((s : ℕ) + 1)) =
      (∑ s' : Fin (p - 1), gam d ((s' : ℕ) + 1) ((s : ℕ) + 1) * ahr s' M0) ^ p := by
  let u' : ℕ → F := fun s => if h : s < p then ur ⟨s, h⟩ else 0
  have hg' : gr = ∑ s ∈ Finset.range p, u' s ^ p * t ^ s := by
    unfold IsPBasisExpansion at hg
    rw [hg, ← Fin.sum_univ_eq_sum_range (fun s => u' s ^ p * t ^ s) p]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u', dif_pos i.2]
  let ah' : ℕ → ℕ → k := fun s m => if h : s < p - 1 then ahr ⟨s, h⟩ m else 0
  have hah' : ∀ s < p - 1, IsSer V (t - algebraMap k F c)
      ((t - algebraMap k F c) * u' (s + 1)) (ah' s) := by
    intro s hs
    have h1 : s + 1 < p := by omega
    simp only [u', ah', dif_pos h1, dif_pos hs]
    exact hah ⟨s, hs⟩
  rw [key p hd hT u' ar (by rw [← hg']; exact ha) ah' hah' s s.2 M0]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => gam d (i + 1) ((s : ℕ) + 1) * ah' i M0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ah', dif_pos i.2]

theorem hc (g pp : ℕ) (j : Fin g) (s : ℕ) (a : ℕ → k) (mon : Fin g →₀ ℕ) :
    MvPowerSeries.coeff mon (HPsEnt pp j s a) =
      if mon = Finsupp.single j (mon j) then a (pp * mon j + s) else 0 := rfl

end TwistMatrixCoefficients
end G
end PadicSections
