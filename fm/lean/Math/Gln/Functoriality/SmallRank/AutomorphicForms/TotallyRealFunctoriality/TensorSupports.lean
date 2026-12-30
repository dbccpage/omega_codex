import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.BiquadraticBaseChange
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.FactorsAtCentre
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Compositum
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace T3
variable {F : Fld} [NumberField F]
theorem dec_le (Q : QuadraticTowerSquare F) {B : Finset (AutomorphicTensorProduct.Pl F)} (hQ : Q.Spl B) {v : AutomorphicTensorProduct.Pl F} (hv : v ∈ B) {P : Ideal Zb} (hP : P.IsMaximal)
    (e : P.under (𝓞 F) = v.asIdeal) : Dec P ⊓ Gal F ≤ Gal Q.k := by
  obtain ⟨h1, h2, -⟩ := hQ v hv
  have g1 := (BaseChangeAndInduction.Q.splitIn_iff Q.C₁.le v).1 h1 P hP e
  have := hP
  have : (P.under (𝓞 Q.E)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  let w : AutomorphicTensorProduct.Pl Q.E := ⟨P.under (𝓞 Q.E), inferInstance, CharactersWithLocalConditions.under_ne_bot Q.E P⟩
  have hw : und Q.C₁.le w = v := BaseChangeAndInduction.CompositumBaseChange.placeUnder_eq_of_under_eq₂ Q.C₁.le (P := P) rfl e
  have g2 := (BaseChangeAndInduction.Q.splitIn_iff Q.C₂.le w).1 (h2 w hw) P hP rfl
  exact fun g hg => g2 ⟨hg.1, g1 hg⟩
end T3
open T3
theorem t3f (I : In) (hv : V4) (hb : BCN) (h3 : LocalLanglandsCorrespondence.T3) (he : LocalLanglandsCorrespondence.ExT) (hs : LocalLanglandsCorrespondence.RecS) (S : SupercuspidalCorrespondenceExists) : T3F := by
  intro x X Z B hT uX uZ W
  have fin := AutomorphicTensorProduct.sph_ev I (X + Z + B)
  obtain ⟨Q, hQ, -⟩ := hv x.k (insert x.v fin.toFinset) hT
  have sph : ∀ v ∉ insert x.v fin.toFinset, SphI (X + Z + B) v := fun v m => by
    by_contra c
    exact m (Finset.mem_insert_of_mem (fin.mem_toFinset.2 c))
  obtain ⟨X', wX, eX, uX', -⟩ := hb x.k Q _ X hT hQ fun v m π h => sph v m π (by simp [h])
  obtain ⟨Z', wZ, eZ, uZ', -⟩ := hb x.k Q _ Z hT hQ fun v m π h => sph v m π (by simp [h])
  obtain ⟨B', wB, eB, -, -⟩ := hb x.k Q _ B hT hQ fun v m π h => sph v m π (by simp [h])
  have W' := wten_of_weak_base_change Q.le W wX wZ wB
  let y : Pt := PolarisedDeformation.pt Q.k x.P x.max
  have l : x.IsLocalExtension y := ⟨Q.le, rfl⟩
  have eD : x.D = y.D := le_antisymm
    (fun g hg => ⟨hg.1, dec_le Q hQ (Finset.mem_insert_self _ _) x.max x.ov hg⟩)
    fun g hg => ⟨hg.1, Gal_anti Q.le hg.2⟩
  have t := (@h3 y Q.ck X' Z' B' Q.base (uX' uX) (uZ' uZ) W').1
  rw [he x y l X X' eD eX, he x y l Z Z' eD eZ, he x y l B B' eD eB] at t
  refine ⟨t, ?_⟩
  have r := (hs S x).2 (LocalLanglandsCorrespondence.parI x X) (LocalLanglandsCorrespondence.parI x Z)
  have r' := (hs S x).2 (LocalLanglandsCorrespondence.parI x B) (SymmetricPowerDeduction.Loc.tenP (LocalLanglandsCorrespondence.parI x X) (LocalLanglandsCorrespondence.parI x Z))
  exact r'.1.1 (t.trans r.2.1.symm)
end TotallyRealFunctoriality
