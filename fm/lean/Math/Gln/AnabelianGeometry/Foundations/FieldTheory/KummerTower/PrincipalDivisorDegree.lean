import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTower.CharacterStatement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

noncomputable section

namespace PadicSections
namespace G

open B

theorem ordAt_eq_of_isDivOf {k L : Type} [Field k] [Field L] [Algebra k L]
    (hex : ∀ V : HPlace k L, ∃ t : L, IsUnif V t) {f : L} {D : HDiv k L}
    (hD : IsDivOf k L f D) (V : HPlace k L) : PadicSections.K.HyperellipticPrincipalDivisors.ordAt f V = D V := by
  obtain ⟨t, ht⟩ := hex V
  have h1 := PadicSections.K.HyperellipticPrincipalDivisors.ordAt_spec ht (hD V t ht) t ht
  exact PadicSections.K.HyperellipticPrincipalDivisors.unif_zpow_inj V ht (h1.symm.trans (hD V t ht))

theorem principalDivisorDegreeZero_holds : principalDivisorDegreeZero := by
  intro k L A _ _ _ _ _ l hT f hf
  have : IsAlgClosed k := hT.1
  have hB := PadicSections.V.CBaseT_base k L hT.2.2.1
  obtain ⟨D, hD⟩ := hB.2.2.1 f hf
  have heq : (fun V : HPlace k L => PadicSections.K.HyperellipticPrincipalDivisors.ordAt f V) = fun V => D V :=
    funext (ordAt_eq_of_isDivOf hB.2.1 hD)
  have hdeg : HDiv.deg D = 0 := PadicSections.K.deg_principal_eq_zero k L hT.2.2.1 D ⟨f, hf, hD⟩
  rw [heq]
  refine ⟨D.hasFiniteSupport, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := D.support) _ (by simp)]
  rw [HDiv.deg, Finsupp.sum] at hdeg
  rw [← hdeg]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [hB.2.2.2.2.2.1 V]
  simp

end G
end PadicSections

end
