import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Marking.Levels
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Marking.Conclusion
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev}

theorem nonempty_mark {A : D.Cls} (lev : D.IsLevel A.set S) : Nonempty (Mark D S) := by
  classical
  obtain ⟨V, hV, w, hstd, hup, hwild⟩ := MarkingLevels.exists_wild D
  have hu : ∀ i, ∃ u : Fin ((w i).locDeg D.k) → 𝔾 p, IsUnits D.k (w i) u := fun i =>
    MarkingLevels.exists_units D (hwild.mem i)
  choose u hu using hu
  obtain ⟨Q, hQ, q, τ, φ, htame, htau, hfrob, hpair, ⟨lev', hst, hls⟩, hpairs⟩ := MarkingLevels.exists_tame D lev
  exact ⟨{
    V := V
    Q := Q
    finV := hV
    finQ := hQ
    stable := lev.stable
    w := w
    std := hstd
    up := hup
    wild := hwild
    u := u
    units := hu
    q := q
    tame := htame
    τ := τ
    φ := φ
    isTau := htau
    isFrob := hfrob
    pair := hpair
    lev := lev'
    stages := hst
    lev_set := hls
    pairs := hpairs }⟩

end ArtinAllFields.EF.MC.ParallelDensity
