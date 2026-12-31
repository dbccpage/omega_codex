import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.DetectionLemmas
import Gln.AnabelianGeometry.Foundations.Valuations.WildInertia.WildIsProP
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.FiniteFormLemmas

namespace PadicSections
namespace G

theorem finiteLevelInertiaDetection_of_tame_of_wild {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (r : ℕ) [Fact r.Prime]
    (hT : TameInertiaDetection p ka E A r) (hPw : ProPInertiaIsWild p ka E A) : FiniteLevelInertiaDetection p ka E A r := by
  classical
  intro hS hrp W hW τ t s ζ hI hK T₀ M₀
  have : Algebra.IsAlgebraic E A := hS.2.2.2.2.isAlgebraic
  have hp : p.Prime := hS.1
  have hr : r.Prime := Fact.out
  obtain ⟨T, hT0, hTs⟩ := exists_stable_finset_superset (E := E) (A := A) inferInstance T₀
  choose f hf using hT hS hrp W hW τ t s ζ hI hK
  refine ⟨T, max M₀ (T.sup f), hT0, le_max_left _ _, hTs, ?_⟩
  rintro g hg hgs ⟨k, u0, hu0, hgu0⟩
  refine ⟨ProPartAut hp g, hPw hS W hW _ (isInertiaElement_proPartAut hp hg) (isProPrimeElement_proPartAut hp g), ?_⟩
  obtain ⟨γ, hγ⟩ := exists_pow_fixes_finset_of_isProPrimeElement T (wildInertiaIsProP_holds p ka E A hS W hW u0 hu0)
  intro a ha
  have hd : (g ^ (r ^ k * p ^ γ)) a = a := by
    rw [pow_mul, closureAut_pow_apply_eq_on_stable hTs hgu0 _ a ha]; exact hγ a ha
  have hd1 : 1 ≤ r ^ k * p ^ γ := Nat.mul_pos (pow_pos hr.pos _) (pow_pos hp.pos _)
  have hu : ProPartAut hp g a = (g ^ ProPartExponent hp (r ^ k * p ^ γ)) a :=
    proPartAut_apply hp g hd1 hd le_rfl
  have hsM : ProPartAut hr g (s (max M₀ (T.sup f))) = s (max M₀ (T.sup f)) := by
    rw [proPartAut_apply hr g le_rfl (by rw [pow_one]; exact hgs) le_rfl]
    exact fix_iter hgs _
  have hh : ProPartAut hr g a = a :=
    hf a _ (le_trans (Finset.le_sup ha) (le_max_right _ _)) _ (isInertiaElement_proPartAut hr hg)
      (isProPrimeElement_proPartAut hr g) hsM
  have hh' : (g ^ ProPartExponent hr (r ^ k * p ^ γ)) a = a := by
    rw [← proPartAut_apply hr g hd1 hd le_rfl]; exact hh
  have hc := proPartExponent_add_modEq_one_mul hp hr (fun h => hrp h.symm) (le_refl (r ^ k * p ^ γ))
  calc g a = (g ^ 1) a := by rw [pow_one]
    _ = (g ^ (ProPartExponent hp _ + ProPartExponent hr _)) a := (closureAut_pow_apply_eq_of_modEq g hd hc).symm
    _ = _ := by rw [pow_add, AlgEquiv.mul_apply, hh', ← hu]

end G
end PadicSections
