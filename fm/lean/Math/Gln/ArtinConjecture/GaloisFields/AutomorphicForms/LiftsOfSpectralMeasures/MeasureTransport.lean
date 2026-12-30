import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LiftsOfSpectralMeasures.StatementKey
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LuoRudnickSarnak.RankinSelbergWeights
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralLiftPlaceIndependence
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis (zeroCoordsAtPlaces)

variable {k : Fld} [NumberField k] [IsCMField k]

theorem isX_zeroCoordsAtPlaces {Sg Sg₂ : Finset (RamanujanSelberg.Pl k)} (h : Sg ⊆ Sg₂) {r : ℕ} {S : RamanujanSelberg.RealIsobaricSum k} {x : Dat k}
    (hx : IsDatumOfIsobaricSum Sg r S x) : IsDatumOfIsobaricSum Sg₂ r S (zeroCoordsAtPlaces Sg₂ x) := by
  refine ⟨hx.1, hx.2.1, fun v hv => by simp [zeroCoordsAtPlaces, hv], fun v hv => ?_⟩
  have hv' : v ∉ Sg := fun h' => hv (h h')
  simpa [zeroCoordsAtPlaces, hv] using hx.2.2.2 v hv'

theorem evX_zeroCoordsAtPlaces_of_notMem {Sg₂ : Finset (RamanujanSelberg.Pl k)} {r : ℕ} (x : Dat k) {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg₂)
    (g : GL (Fin r) (v.adicCompletion k)) : evX (zeroCoordsAtPlaces Sg₂ x) v g = evX x v g := by
  simp [evX, zeroCoordsAtPlaces, hv]

theorem measurable_zeroCoordsAtPlaces (Sg₂ : Finset (RamanujanSelberg.Pl k)) : Measurable (zeroCoordsAtPlaces Sg₂ : Dat k → Dat k) := by
  refine measurable_pi_iff.2 fun v => ?_
  by_cases hv : v ∈ Sg₂
  · have : (fun x : Dat k => zeroCoordsAtPlaces Sg₂ x v) = fun _ => 0 := by funext x; simp [zeroCoordsAtPlaces, hv]
    rw [this]; exact measurable_const
  · have : (fun x : Dat k => zeroCoordsAtPlaces Sg₂ x v) = fun x => x v := by funext x; simp [zeroCoordsAtPlaces, hv]
    rw [this]; exact measurable_pi_apply v

theorem unr_mono {r : ℕ} (Z : Fix k r) {Sg Sg₂ : Finset (RamanujanSelberg.Pl k)} (h : Sg ⊆ Sg₂) (hu : Z.Unr Sg) : Z.Unr Sg₂ :=
  fun v hv => hu v fun h' => hv (h h')

theorem inH_mono {r : ℕ} (Z : Fix k r) {Sg Sg₂ : Finset (RamanujanSelberg.Pl k)} (h : Sg ⊆ Sg₂) {w : RamanujanSelberg.G k r → ℂ}
    (hw : Z.InPoincareClosure Sg w) : Z.InPoincareClosure Sg₂ w := by
  refine ⟨hw.1, hw.2.1, fun v hv => hw.2.2.1 v fun h' => hv (h h'), hw.2.2.2.1, fun e he => ?_⟩
  obtain ⟨g, h1, h2, h3, h4⟩ := hw.2.2.2.2 e he
  exact ⟨g, h1, h2, fun v hv => h3 v fun h' => hv (h h'), h4⟩

theorem push_isWhittakerSpectralMeasure {r : ℕ} (Z : Fix k r) {Sg Sg₂ : Finset (RamanujanSelberg.Pl k)} (h : Sg ⊆ Sg₂) {w : RamanujanSelberg.G k r → ℂ}
    {ν : Measure (Dat k)} {d : Dat k → ℂ} (hX : MeasurableSet {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x})
    (hinj : Set.InjOn (zeroCoordsAtPlaces Sg₂) {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x}) (hs : Z.IsWhittakerSpectralMeasure Sg w ν d) :
    ∃ (ν₁ : Measure (Dat k)) (d₁ : Dat k → ℂ), Z.IsWhittakerSpectralMeasure Sg₂ w ν₁ d₁ ∧
      ∀ G : Dat k → ℂ, ∫ y, G y * d₁ y ∂ν₁ = ∫ x, G (zeroCoordsAtPlaces Sg₂ x) * d x ∂ν := by
  haveI : Countable (RamanujanSelberg.Pl k) := ArtinGaloisProofs.LuoRudnickSarnakBound₂.countable_finitePlaces₃ k
  set X : Set (Dat k) := {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x} with hXdef
  haveI : StandardBorelSpace X := hX.standardBorel
  obtain ⟨hfin, hdm, hd1, hae, hH⟩ := hs
  let e : X → Dat k := fun x => zeroCoordsAtPlaces Sg₂ x.1
  have hem : Measurable e := (measurable_zeroCoordsAtPlaces Sg₂).comp measurable_subtype_coe
  have hei : Function.Injective e := fun a b hab => Subtype.ext (hinj a.2 b.2 hab)
  have he : MeasurableEmbedding e := hem.measurableEmbedding hei
  have hv : MeasurableEmbedding (Subtype.val : X → Dat k) := MeasurableEmbedding.subtype_coe hX
  set μX : Measure X := ν.comap Subtype.val with hμX
  have hνX : μX.map Subtype.val = ν := by
    rw [hμX, hv.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem hae
  have hint : ∀ f : Dat k → ℂ, ∫ x, f x ∂ν = ∫ x, f x.1 ∂μX := fun f => by
    conv_lhs => rw [← hνX]
    exact hv.integral_map f
  let d₁ : Dat k → ℂ := Function.extend e (fun x => d x.1) 0
  have hd₁ : ∀ x, d₁ (e x) = d x.1 := fun x => hei.extend_apply _ _ x
  have key : ∀ G : Dat k → ℂ, ∫ y, G y * d₁ y ∂(μX.map e) = ∫ x, G (zeroCoordsAtPlaces Sg₂ x) * d x ∂ν := fun G => by
    rw [he.integral_map, hint]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hd₁]; rfl)
  haveI : IsFiniteMeasure μX := by
    refine ⟨?_⟩
    have : μX Set.univ = (μX.map Subtype.val) Set.univ := by
      rw [hv.map_apply]; rfl
    rw [this, hνX]; exact measure_lt_top ν _
  refine ⟨μX.map e, d₁, ⟨inferInstance, he.measurable_extend (hdm.comp measurable_subtype_coe) measurable_const,
    fun y => ?_, ?_, fun l hl => ?_⟩, key⟩
  · by_cases hy : ∃ a, e a = y
    · obtain ⟨a, rfl⟩ := hy; rw [hd₁]; exact hd1 _
    · simp [d₁, Function.extend_apply' _ _ _ hy]
  · rw [he.ae_map_iff]
    exact Eventually.of_forall fun x => by
      obtain ⟨S, hS⟩ := x.2
      exact ⟨S, isX_zeroCoordsAtPlaces h hS⟩
  · have hl' : ∀ p ∈ l, p.1 ∉ Sg := fun p hp h' => hl p hp (h h')
    obtain ⟨hi, hI⟩ := hH l hl'
    have hHz : ∀ x : Dat k, (l.map fun p => evX (zeroCoordsAtPlaces Sg₂ x) p.1 p.2⁻¹).prod =
        (l.map fun p => evX x p.1 p.2⁻¹).prod := fun x => by
      congr 1
      exact List.map_congr_left fun p hp => evX_zeroCoordsAtPlaces_of_notMem x (hl p hp) _
    refine ⟨?_, ?_⟩
    · rw [he.integrable_map_iff]
      have : (fun y : Dat k => (l.map fun p => evX y p.1 p.2⁻¹).prod) ∘ e =
          (fun y : Dat k => (l.map fun p => evX y p.1 p.2⁻¹).prod) ∘ Subtype.val := by
        funext x; exact hHz x.1
      rw [this, ← hv.integrable_map_iff, hνX]; exact hi
    · rw [key]
      simp only [hHz]
      exact hI

end ArtinGaloisProofs.SpectralLiftPlaceIndependence
