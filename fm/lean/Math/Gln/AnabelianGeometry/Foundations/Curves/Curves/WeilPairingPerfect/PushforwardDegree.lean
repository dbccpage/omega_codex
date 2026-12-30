import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.NormValue
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.ProjectionFormula
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.ConjugateValue
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.NormInBase

namespace PadicSections
namespace K

open B V

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] {l : ℕ} {f : F}

theorem ClPerfGenA_deg (c : ClPerf_Cov k F F' l f) (h1 : ∀ V : HPlace k F, V.deg = 1)
    (h1' : ∀ V : HPlace k F', V.deg = 1) (E : HDiv k F') : HDiv.deg (c.push E) = HDiv.deg E := by
  unfold HDiv.deg
  simp only [ClPerf_Cov.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp only [h1, h1']

theorem deg_single_sub_single_eq_zero₂ (A B : HPlace k F') (h1' : ∀ V : HPlace k F', V.deg = 1) :
    HDiv.deg (Finsupp.single A (1 : ℤ) - Finsupp.single B 1) = 0 := by
  have := (degHom k F').map_sub (Finsupp.single A 1) (Finsupp.single B 1)
  change HDiv.deg _ = HDiv.deg _ - HDiv.deg _ at this
  rw [this]
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), h1', h1']
  simp

theorem ClPerfGenA_res (c : ClPerf_Cov k F F' l f) (τ : F' ≃ₐ[F] F') (Q : HPlace k F') :
    c.res (HPlace.push (ConstantPreservingAut₄ (k := k) τ) Q) = c.res Q := by
  apply ClPerfFib_res
  intro a
  rw [ClPerfFib_mem, AlgEquiv.commutes, ClPerfRes_mem]

theorem pushforward_single_conjugate_sub_single (c : ClPerf_Cov k F F' l f) (τ : F' ≃ₐ[F] F') (Q : HPlace k F') :
    c.push (Finsupp.single (HPlace.push (ConstantPreservingAut₄ (k := k) τ) Q) (1 : ℤ) - Finsupp.single Q 1) = 0 := by
  simp only [map_sub, ClPerf_Cov.push, Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.mapDomain_single, ClPerfGenA_res, sub_self]

theorem ClPerfGenA_uniq {K E : Type} [Field K] [Field E] [Algebra K E]
    (hU : ∀ V : HPlace K E, ∃ t : E, IsUnif V t) (g : E) (X Y : HDiv K E) (hX : IsDivOf K E g X)
    (hY : IsDivOf K E g Y) : X = Y := by
  ext V
  obtain ⟨t, ht⟩ := hU V
  have h := (hX V t ht).symm.trans (hY V t ht)
  exact zpow_exponent_inj_of_ne_one _ (Voc_unif_ne_zero _ ht) (ne_of_lt ht.1) _ _ h

end K
end PadicSections
