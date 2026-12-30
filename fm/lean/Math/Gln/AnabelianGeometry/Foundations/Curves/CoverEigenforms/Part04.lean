import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.PullbackMultiples
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.EigenspaceCorrespondence
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.Part02
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.ZerosAndPoles
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.Part01

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem coverEigenforms_lemma3 {C Cm : Cv k Ω} {G : Type} [Group G] (j : C.F →ₐ[Ω] Cm.F)
    (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)) (hCov : Cov C Cm j ρ) (hCm : B.IsFunField Ω Cm.F) {f : C.F}
    (hf : f ≠ 0) {E : C.Dv} (hE : B.IsDivOf Ω C.F f E) :
    ∃ E' : Cm.Dv, B.IsDivOf Ω Cm.F (j f) E' ∧ ZarhinThetaJacobians.IsDivisorPullback₂ j E E' := by
  have hjf : j f ≠ 0 := (map_ne_zero j).2 hf
  obtain ⟨E', hE'⟩ := PadicSections.G.CapCntZ.div_exists hCm hjf
  refine ⟨E', hE', fun W V t u hWV ht hu => ?_⟩
  have ht0 : t ≠ 0 := fun h0 => B.Voc_unif_ne_zero V ht (by rw [h0, map_zero])
  have hg0 : t ^ E V ≠ 0 := zpow_ne_zero _ ht0
  have h1 : V.1.valuation f = V.1.valuation (t ^ E V) := by rw [hE V t ht, map_zpow₀]
  have e1 := (ValuationComparison₂.le_iff (j : C.F →+* Cm.F) V.1 W.1 hWV f (t ^ E V) hg0).1 (le_of_eq h1)
  have e2 := (ValuationComparison₂.le_iff (j : C.F →+* Cm.F) V.1 W.1 hWV (t ^ E V) f hf).1 (le_of_eq h1.symm)
  have key : W.1.valuation (j f) = W.1.valuation (j (t ^ E V)) := le_antisymm e1 e2
  rw [← hE' W u hu, key]
  simp [map_zpow₀]

theorem coverEigenforms_lemma2 {C Cm : Cv k Ω} {G : Type} [Group G] (j : C.F →ₐ[Ω] Cm.F)
    (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)) (hCov : Cov C Cm j ρ) (hCm : B.IsFunField Ω Cm.F) {χ : G →* Ωˣ}
    {D : C.Dv} (hK : Kx j ρ χ D) {f : C.F} (hf : f ≠ 0) {E : C.Dv} (hE : B.IsDivOf Ω C.F f E) :
    Kx j ρ χ (D + E) := by
  obtain ⟨y, Dy, hy, hEg, hdiv, hpu⟩ := hK
  obtain ⟨E', hE', hpuE⟩ := coverEigenforms_lemma3 j ρ hCov hCm hf hE
  have hjf : j f ≠ 0 := (map_ne_zero j).2 hf
  refine ⟨y * j f, Dy + E', mul_ne_zero hy hjf, fun g => ?_, fun W u hu => ?_, fun W V t u hWV ht hu => ?_⟩
  · rw [map_mul, hEg g, (hCov.2.2.2.2 (j f)).1 ⟨f, rfl⟩ g, smul_mul_assoc]
  · have hu0 := B.Voc_unif_ne_zero W hu
    rw [map_mul, hdiv W u hu, hE' W u hu, Finsupp.add_apply, zpow_add₀ hu0]
  · have ht0 : t ≠ 0 := fun h0 => B.Voc_unif_ne_zero V ht (by rw [h0, map_zero])
    have hjt : W.1.valuation (j t) ≠ 0 := by simpa using (map_ne_zero j).2 ht0
    have hu0 := B.Voc_unif_ne_zero W hu
    rw [Finsupp.add_apply, Finsupp.add_apply, zpow_add₀ hjt, zpow_add₀ hu0, hpu W V t u hWV ht hu,
      hpuE W V t u hWV ht hu]

theorem coverEigenforms_lemma1 {C Cm : Cv k Ω} {G : Type} [CommGroup G] {j : C.F →ₐ[Ω] Cm.F}
    {ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)} {χ : G →* Ωˣ} {D : C.Dv} (hK : Kx j ρ χ D) (a : ℕ) :
    Kx j ρ (χ ^ a) (a • D) := by
  obtain ⟨y, Dy, hy, hEg, hdiv, hpu⟩ := hK
  refine ⟨y ^ (a : ℤ), (a : ℤ) • Dy, zpow_ne_zero _ hy, ?_, isDivOf_zpow₃ hdiv a, ?_⟩
  · have := eg_zpow hEg (a : ℤ)
    rwa [zpow_natCast] at this
  · have := pu_zsmul_of_pu hpu (a : ℤ)
    rwa [natCast_zsmul] at this

end PadicSections.G.Mv
