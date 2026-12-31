import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.TotalVariation.StrongMultiplicityOne
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.TotalVariation.MeasureTransport
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureTransport
open DworkFamily.St ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Fld} [NumberField k] {r : ℕ}

theorem unr_mono (Z : Fix k r) {Sg T : Finset (RamanujanSelberg.Pl k)} (hs : Sg ⊆ T) (h : Z.Unr Sg) : Z.Unr T :=
  fun v hv => h v fun e => hv (hs e)

theorem mem_hilbertSpace_mono (Z : Fix k r) {Sg T : Finset (RamanujanSelberg.Pl k)} (hs : Sg ⊆ T) {w : RamanujanSelberg.G k r → ℂ} (h : Z.InPoincareClosure Sg w) :
    Z.InPoincareClosure T w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, fun v hv => h3 v fun e => hv (hs e), h4, fun e he => ?_⟩
  obtain ⟨g, a, b, c, d⟩ := h5 e he
  exact ⟨g, a, b, fun v hv => c v fun e => hv (hs e), d⟩

def zr (T : Finset (RamanujanSelberg.Pl k)) (x : ArtinGalois.Pair.Dat k) : ArtinGalois.Pair.Dat k := fun v => if v ∈ T then 0 else x v

theorem zeroOn_apply_of_notMem {T : Finset (RamanujanSelberg.Pl k)} {v : RamanujanSelberg.Pl k} (hv : v ∉ T) (x : ArtinGalois.Pair.Dat k) : zr T x v = x v := by
  simp [zr, hv]

theorem measurable_zeroOn (T : Finset (RamanujanSelberg.Pl k)) : Measurable (zr T) := by
  refine CompatibilityTheory.measurable_pi_lambda _ fun v => ?_
  by_cases hv : v ∈ T
  · simp only [zr, hv, if_true]; exact measurable_const
  · simp only [zr, hv, if_false]; exact measurable_pi_apply v

theorem isDatumOfSum_zeroOn {Sg T : Finset (RamanujanSelberg.Pl k)} (hs : Sg ⊆ T) {S : RamanujanSelberg.RealIsobaricSum k} {x : ArtinGalois.Pair.Dat k} (h : IsDatumOfIsobaricSum Sg r S x) :
    IsDatumOfIsobaricSum T r S (zr T x) := by
  refine ⟨h.1, h.2.1, fun v hv => by simp [zr, hv], fun v hv => ?_⟩
  obtain ⟨a, ha, hx⟩ := h.2.2.2 v fun e => hv (hs e)
  exact ⟨a, ha, fun m => by rw [zeroOn_apply_of_notMem hv, hx]⟩

theorem evalDatum_congr {x y : ArtinGalois.Pair.Dat k} {v : RamanujanSelberg.Pl k} (h : x v = y v) (g : GL (Fin r) (v.adicCompletion k)) :
    evX x v g = evX y v g := by
  unfold evX
  rw [h]

theorem transport [IsCMField k] (Z : Fix k r) (hXM : IsobaricDataBorel) {Sg T : Finset (RamanujanSelberg.Pl k)} (hs : Sg ⊆ T)
    {w : RamanujanSelberg.G k r → ℂ} {ν : Measure (ArtinGalois.Pair.Dat k)} {d : ArtinGalois.Pair.Dat k → ℂ} (h : Z.IsWhittakerSpectralMeasure Sg w ν d) :
    ∃ ν₁ d₁, Z.IsWhittakerSpectralMeasure T w ν₁ d₁ ∧ ∫⁻ x, ‖d₁ x‖ₑ ∂ν₁ = ∫⁻ x, ‖d x‖ₑ ∂ν := by
  obtain ⟨hfin, hd, hd1, hae, hint⟩ := h
  have hp := measurable_zeroOn (k := k) T
  have hA := (hXM k r Sg).1
  have hinj : Set.InjOn (zr T) {x : ArtinGalois.Pair.Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x} := by
    rintro x ⟨S, hx⟩ x' ⟨S', hx'⟩ hxx
    refine datum_eq_of_eq_off_finset (T := T) hx hx' fun v hv => ?_
    have := congrFun hxx v
    rwa [zeroOn_apply_of_notMem hv, zeroOn_apply_of_notMem hv] at this
  obtain ⟨q, hq, hqp⟩ := exists_inv hA hp hinj
  have hqa : ∀ᵐ x ∂ν, q (zr T x) = x := hae.mono fun x hx => hqp x hx
  refine ⟨ν.map (zr T), d ∘ q, ⟨inferInstance, hd.comp hq, fun y => hd1 _, ?_, fun l hl => ?_⟩, ?_⟩
  · rw [ae_map_iff hp.aemeasurable (hXM k r T).1]
    filter_upwards [hae] with x ⟨S, hS⟩
    exact ⟨S, isDatumOfSum_zeroOn hs hS⟩
  · have hl' : ∀ pr ∈ l, pr.1 ∉ Sg := fun pr hpr e => hl pr hpr (hs e)
    obtain ⟨hI, hE⟩ := hint l hl'
    set G : ArtinGalois.Pair.Dat k → ℂ := fun y => (l.map fun pr => evX y pr.1 pr.2⁻¹).prod with hGdef
    have hG : G ∘ zr T = G := by
      funext x
      simp only [Function.comp, hGdef]
      congr 1
      exact List.map_congr_left fun pr hpr => evalDatum_congr (zeroOn_apply_of_notMem (hl pr hpr) x) _
    have hGm : AEStronglyMeasurable (G ∘ zr T) ν := by rw [hG]; exact hI.aestronglyMeasurable
    refine ⟨(integrable_map' hp hq hqa hGm).2 (by rw [hG]; exact hI), ?_⟩
    have hfe : (fun y => G y * (d ∘ q) y) ∘ zr T =ᵐ[ν] fun x => G x * d x := by
      filter_upwards [hqa] with x hx
      simp only [Function.comp]
      rw [hx]
      exact congrArg (· * d x) (congrFun hG x)
    have hfm : AEStronglyMeasurable ((fun y => G y * (d ∘ q) y) ∘ zr T) ν :=
      (hI.aestronglyMeasurable.mul hd.aestronglyMeasurable).congr hfe.symm
    rw [← hE]
    exact (integral_map' hp hq hqa hfm).trans (integral_congr_ae hfe)
  · rw [lintegral_map (hd.comp hq).enorm hp]
    refine lintegral_congr_ae ?_
    filter_upwards [hqa] with x hx
    simp only [Function.comp]
    rw [hx]

end ArtinGaloisProofs.SpectralMeasureTransport
