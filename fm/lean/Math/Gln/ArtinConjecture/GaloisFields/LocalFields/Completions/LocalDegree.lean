import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.UnramifiedComparison
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.DedekindDomain.CompletionBaseChange
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_deg
open LocalCorrespondence (lf)

theorem eq_on {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F} {M : Type} [TopologicalSpace M] [T2Space M]
    {f g : v.adicCompletion F → M} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a : F, f (algebraMap F _ a) = g (algebraMap F _ a)) : f = g := by
  have hd : DenseRange (algebraMap F (v.adicCompletion F)) := by
    exact HeightOneSpectrum.denseRange_algebraMap F v
  exact hd.equalizer hf hg (funext h)

theorem deg_eq {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (w : RamanujanSelberg.Pl K)
    (e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w)) (he : e.Over) :
    e.deg = w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) ∧
      (lf w).q = (lf (w.under (𝓞 F))).q ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  let v := w.under (𝓞 F)
  let u : v.Extension (𝓞 K) := ⟨w, rfl⟩
  have hl : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have := v.isMaximal
  have := w.isMaximal
  refine ⟨?_, (Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal).symm⟩
  have hc : Continuous (Extension.adicCompletionSemialgHom F K u) :=
    Extension.adicCompletionSemialgHom_continuous F K u
  have hf : (e.f : v.adicCompletion F → w.adicCompletion K) = Extension.adicCompletionSemialgHom F K u :=
    eq_on e.cont hc fun a => by
      rw [he a]
      exact ((Extension.adicCompletionSemialgHom F K u).commutes a).symm
  have key := adicCompletion.ramificationIdx_mul_inertiaDeg_eq_finrank F K u
  rw [Ideal.inertiaDeg'_eq_inertiaDeg v.asIdeal w.asIdeal,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at key
  rw [key]
  show (letI := e.f.toAlgebra; Module.finrank (v.adicCompletion F) (w.adicCompletion K)) = _
  have hr : e.f = (Extension.adicCompletionSemialgHom F K u).toRingHom := RingHom.ext (congrFun hf)
  rw [hr]

end ArtinGaloisProofs.e_deg

theorem ArtinGalois.AbelianUnramifiedComparison.nDeg_holds : ArtinGalois.AbelianUnramifiedComparison.DegreeOfLocalLanglands := by
  intro hL F K _ _ _ _ _ w
  exact ⟨hL.2.1.2.2 F K w, fun e he => ArtinGaloisProofs.e_deg.deg_eq w e he⟩
