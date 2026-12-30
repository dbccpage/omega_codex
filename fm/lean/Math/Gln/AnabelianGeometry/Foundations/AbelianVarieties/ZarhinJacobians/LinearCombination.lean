import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.IntegralMatrices
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.GaloisCommutation
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.PadicApproximation

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties Matrix

theorem zKOfLin_of (hTlE : ExistsTorsionBasisWithWeilPairing) (hMx1 : TorsionMapsHaveIntegralMatrices) (hZT : TateCommutantStatement) (hRk : HomFinitelyGeneratedIntegral) : GaloisTorsionMapsFromHom := by
  intro p l _ K₂ k Ω _ _ _ _ _ _ _ hp hUm hfg hlp h h' T T' hT hT' hGc hGc' ψ hψ n
  obtain ⟨ζ, hζ⟩ := exists_isCompatibleRootsOfUnity₂ p l K₂ k Ω hp hUm hlp
  obtain ⟨⟨ι, Ψ, hTl⟩, -⟩ := hTlE p K₂ k Ω hp hUm h h' T T' hT hT' l ζ hlp hζ
  obtain ⟨⟨ι', Ψ', hTl'⟩, -⟩ := hTlE p K₂ k Ω hp hUm h' h T' T hT' hT l ζ hlp hζ
  obtain ⟨r, Ef, z, hGcT⟩ := hGc
  obtain ⟨r', Ef', z', hGcT'⟩ := hGc'
  have hle : ι.range ≤ AddCommGroup.primaryComponent (ThetaQuotientGroup T) l := fun y hy => (hTl.2.1 y).1 hy
  let φ0 : ι.range →+ ThetaQuotientGroup T' :=
    (AddCommGroup.primaryComponent (ThetaQuotientGroup T') l).subtype.comp (ψ.comp (AddSubgroup.inclusion hle))
  obtain ⟨⟨a, ha, -⟩, hint⟩ := hMx1 (ThetaQuotientGroup T) (ThetaQuotientGroup T') l (Fin (2 * h)) (Fin (2 * h')) ι ι' φ0 hTl.1 hTl'.1 hTl'.2.1
  have haI := hint a ha
  have ha' : ∀ x (hx : ι x ∈ AddCommGroup.primaryComponent (ThetaQuotientGroup T) l), (ψ ⟨ι x, hx⟩ : ThetaQuotientGroup T') = ι' (a *ᵥ x) :=
    fun x _ => ha x
  have hcomm := torsionMatrix_comm hMx1 ι ι' hTl.1 hTl'.1 hTl.2.1 hTl'.2.1 ψ hψ a ha'
  have haE := hZT p K₂ k Ω hp hUm h h' T T' hT hT' hfg l ζ (Fin (2 * h)) (Fin (2 * h')) ι ι' Ψ Ψ' r r' Ef z
    Ef' z' hlp hζ hGcT hGcT' hTl hTl' a hcomm
  obtain ⟨-, -, hspan, -⟩ := hRk p K₂ k Ω hp hUm h h' T T' hT hT' l ζ (Fin (2 * h)) (Fin (2 * h')) ι ι' Ψ Ψ' r Ef z
    hlp hGcT hTl hTl'
  have hEs : MatricesOfMapsWithAdjoint k ι ι' ⊆ {b | ∃ u ∈ Hom k T T', Mx ι ι' u b} := by
    rintro b ⟨u, ⟨u', hAd⟩, hb⟩
    exact ⟨u, hAd.1, hb⟩
  have ha2 : a ∈ (Submodule.span ℤ_[l] {b | ∃ u ∈ H₀ k T T' Ef z, Mx ι ι' u b} :
      Set (Matrix (Fin (2 * h')) (Fin (2 * h)) ℚ_[l])) := by
    rw [hspan]
    exact ⟨Submodule.span_mono hEs haE, haI⟩
  obtain ⟨N, f, gg, hsum⟩ := Submodule.mem_span_set'.1 ha2
  choose u hu using fun i => (gg i).2
  refine ⟨N, u, fun i => ((PadicInt.appr (f i) n : ℕ) : ℤ), fun i => (hu i).1.1, ?_⟩
  intro y hy
  obtain ⟨x, hx⟩ := (hTl.2.1 (y : ThetaQuotientGroup T)).2 y.2
  have hψy : (ψ y : ThetaQuotientGroup T') = ι' (a *ᵥ x) := by
    have e : y = ⟨ι x, hle ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
    rw [e]
    exact ha x
  have hAi : ∀ i a' b, ‖(gg i : Matrix (Fin (2 * h')) (Fin (2 * h)) ℚ_[l]) a' b‖ ≤ 1 := fun i =>
    (hMx1 (ThetaQuotientGroup T) (ThetaQuotientGroup T') l _ _ ι ι' ((u i).comp ι.range.subtype) hTl.1 hTl'.1 hTl'.2.1).2 _
      (fun x => (hu i).2 x)
  have hxm : ι (l ^ n • x) = 0 := by
    rw [map_nsmul, hx]
    have e := congrArg Subtype.val hy
    simpa using e
  rw [hψy, ← hsum, map_sum_smul_mulVec_eq_sum_appr_smul ι ι' hTl.1 hTl'.1 f (fun i => (gg i : Matrix (Fin (2 * h')) (Fin (2 * h)) ℚ_[l]))
    hAi n x hxm, ← hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hu i).2 x]


end PadicSections.G.ZarhinThetaJacobians
