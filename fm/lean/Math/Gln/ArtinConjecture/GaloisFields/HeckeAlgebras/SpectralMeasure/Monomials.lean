import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.CoordinateMap
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section mom
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) [Z.μ.IsMulRightInvariant]

theorem sphericalL2_heckeWord {l : LocalElementWord k r} (hl : ∀ p ∈ l, p.1 ∉ Sg) {f : RamanujanSelberg.G k r → ℂ} (hf : Z.L2 Sg f) : Z.L2 Sg (hkW l f) := by
  induction l with
  | nil => exact hf
  | cons p l ih => exact sphericalL2_hecke Z (hl p List.mem_cons_self) p.2 (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

def mon (l : LocalElementWord k r) : (PlaceCartanIndex Sg r → ℂ) → ℂ :=
  (l.map fun p => if h : p.1 ∈ Sg then (1 : (PlaceCartanIndex Sg r → ℂ) → ℂ) else boundedCoordinate (CartanHeckeOperator Z Sg) (ix Sg h p.2)).prod

theorem boundedMeasurable_monomial (l : LocalElementWord k r) : IsBoundedMeasurable₃ (mon Z Sg l) := by
  induction l with
  | nil => exact boundedMeasurable_one₂
  | cons p l ih =>
    simp only [mon, List.map_cons, List.prod_cons]
    refine boundedMeasurable_mul₅ ?_ ih
    split_ifs
    · exact boundedMeasurable_one₂
    · exact BM_crd_apply _

theorem mon_cons {p : Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k)} (hp : p.1 ∉ Sg) (l : LocalElementWord k r) :
    mon Z Sg (p :: l) = boundedCoordinate (CartanHeckeOperator Z Sg) (ix Sg hp p.2) * mon Z Sg l := by
  simp only [mon, List.map_cons, List.prod_cons, dif_neg hp]

variable {Φ : ((PlaceCartanIndex Sg r → ℂ) → ℂ) → HS Z Sg →L[ℂ] HS Z Sg} {μ : HS Z Sg → Measure (PlaceCartanIndex Sg r → ℂ)}

theorem Φ_mon (hS : SpecOut (CartanHeckeOperator Z Sg) Φ μ) {l : LocalElementWord k r} (hl : ∀ p ∈ l, p.1 ∉ Sg) (f : SphericalL2Submodule₂ Z Sg) :
    Φ (mon Z Sg l) (toH Z Sg f) = toH Z Sg ⟨hkW l f.1, sphericalL2_heckeWord Z Sg hl (show Z.L2 Sg f.1 from f.2)⟩ := by
  induction l with
  | nil => simp only [mon, List.map_nil, List.prod_nil, hS.1]; rfl
  | cons p l ih =>
    have hp : p.1 ∉ Sg := hl p List.mem_cons_self
    have hl' : ∀ q ∈ l, q.1 ∉ Sg := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [mon_cons Z Sg hp, Φ_mul hS (BM_crd_apply _) (boundedMeasurable_monomial Z Sg l), apply_crd_eq_operator hS, ← heckeOperator_eq_cartanHeckeOperator, ContinuousLinearMap.mul_apply,
      ih hl', Top_eq]
    rfl

variable [NeZero r]

theorem evalHeckeWord_coordinateMap_eq_monomial {x : PlaceCartanIndex Sg r → ℂ} (hx : Good Z Sg x) (hb : x ∈ box (CartanHeckeOperator Z Sg)) {l : LocalElementWord k r}
    (hl : ∀ p ∈ l, p.1 ∉ Sg) : evW l (piD Sg x) = mon Z Sg l x := by
  induction l with
  | nil => simp [evW, mon]
  | cons p l ih =>
    have hp : p.1 ∉ Sg := hl p List.mem_cons_self
    have hl' : ∀ q ∈ l, q.1 ∉ Sg := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨t, -, -, hev⟩ := exists_parameters_coordinateMap Z Sg hx hp
    have e1 : evW (p :: l) (piD Sg x) = evX (piD Sg x) p.1 p.2⁻¹ * evW l (piD Sg x) := by simp [evW]
    have e2 : mon Z Sg (p :: l) x = boundedCoordinate (CartanHeckeOperator Z Sg) (ix Sg hp p.2) x * mon Z Sg l x := by
      rw [mon_cons Z Sg hp]; rfl
    rw [e1, e2, hev, ih hl']
    simp [boundedCoordinate, bI, hb]

end mom
end ArtinGaloisProofs.HeckeSpectralMeasurePair
