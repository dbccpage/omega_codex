import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.ArchimedeanEpsilonNonzero
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open Complex ArtinGalois.Par NumberField
open scoped Classical

lemma reduce {ι : Type} [DecidableEq ι] (S T : Finset ι) (hTS : T ⊆ S) (X Y : ι → ℂ → ℂ) (Xi Yi : ℂ → ℂ)
    (hgood : ∀ u ∈ S, u ∉ T → ∀ s, X u s = Y u s) (hent : ∀ u ∈ S, u ∉ T → Ent (X u))
    (hdX : ∀ u ∈ T, Differentiable ℂ (X u)) (hdY : ∀ u ∈ T, Differentiable ℂ (Y u))
    (hXi : Differentiable ℂ Xi) (hYi : Differentiable ℂ Yi)
    (h : ∀ s, (∏ u ∈ S, X u s) * Xi s = (∏ u ∈ S, Y u s) * Yi s) :
    ∀ s, (∏ u ∈ T, X u s) * Xi s = (∏ u ∈ T, Y u s) * Yi s := by
  have hG : Ent (fun s => ∏ u ∈ S \ T, X u s) :=
    ent_prod _ _ fun u hu => hent u (Finset.mem_sdiff.1 hu).1 (Finset.mem_sdiff.1 hu).2
  have hGY : ∀ s, ∏ u ∈ S \ T, Y u s = ∏ u ∈ S \ T, X u s := fun s =>
    Finset.prod_congr rfl fun u hu => (hgood u (Finset.mem_sdiff.1 hu).1 (Finset.mem_sdiff.1 hu).2 s).symm
  have hdT : ∀ (Z : ι → ℂ → ℂ), (∀ u ∈ T, Differentiable ℂ (Z u)) → Differentiable ℂ (fun s => ∏ u ∈ T, Z u s) :=
    fun Z hZ => by
      have := Differentiable.finsetProd (u := T) (f := Z) hZ
      have e : (fun s => ∏ u ∈ T, Z u s) = ∏ i ∈ T, Z i := funext fun s => (Finset.prod_apply s T Z).symm
      rw [e]; exact this
  refine cancel_ent ((hdT X hdX).mul hXi) ((hdT Y hdY).mul hYi) hG fun s => ?_
  have h1 := h s
  rw [← Finset.prod_sdiff hTS, ← Finset.prod_sdiff (f := fun u => Y u s) hTS, hGY s] at h1
  calc (∏ u ∈ T, X u s) * Xi s * ∏ u ∈ S \ T, X u s = (∏ u ∈ S \ T, X u s) * (∏ u ∈ T, X u s) * Xi s := by ring
    _ = (∏ u ∈ S \ T, X u s) * (∏ u ∈ T, Y u s) * Yi s := h1
    _ = _ := by ring

variable {F : Type} [Field F] [NumberField F]

lemma invLFactorInfinite_ent (φ : Fam F) : Ent (invLFactorInfinite φ) := by
  have := ent_prod Finset.univ (fun w s => if h : w.IsReal then invLFactorReal (φ.re w h) s
    else invLFactorComplex (φ.co w (InfinitePlace.not_isReal_iff_isComplex.1 h)) s) fun w _ => by
      by_cases h : w.IsReal
      · convert invLFactorReal_ent (φ.re w h) using 1; funext s; simp [h]
      · convert invLFactorComplex_ent (φ.co w (InfinitePlace.not_isReal_iff_isComplex.1 h)) using 1; funext s; simp [h]
  convert this using 1
  funext z
  rfl

lemma infiniteEpsilon_ne_zero (φ : Fam F) : epsilonInfinite φ ≠ 0 := by
  rw [epsilonInfinite, Finset.prod_ne_zero_iff]
  intro w _
  by_cases h : w.IsReal
  · simpa [h] using realEpsilon_ne_zero (φ.re w h)
  · simpa [h] using complexEpsilon_ne_zero (φ.co w (InfinitePlace.not_isReal_iff_isComplex.1 h))

lemma num_mul_den_eq_prod_local (ε : LocalCorrespondence.EpsilonFactorFunction) (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (LocalCorrespondence.lf v)) (Φ : ∀ v : RamanujanSelberg.Pl F, (LocalCorrespondence.lf v).W)
    (S : Finset (RamanujanSelberg.Pl F)) (φ ψ' : Fam F) (s : ℂ) :
    num ε D Φ S φ s * den Φ S ψ' s = (∏ u ∈ S, (φ.fin u).eps ε (Φ u) (D u).ψ s * (φ.fin u).WeilDeligneLFactorInv (Φ u) s *
      (ψ'.fin u).WeilDeligneLFactorInv (Φ u) (1 - s)) * (epsilonInfinite φ * invLFactorInfinite φ s * invLFactorInfinite ψ' (1 - s)) := by
  simp only [num, den, Finset.prod_mul_distrib]
  ring

end ArtinGaloisProofs.LocalFactorComparisonTwist
