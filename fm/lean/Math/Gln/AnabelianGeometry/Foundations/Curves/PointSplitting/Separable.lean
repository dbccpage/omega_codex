import Gln.AnabelianGeometry.Foundations.Curves.PointSplitting.FiniteZeros
import Gln.AnabelianGeometry.Foundations.Curves.PointSplitting.FromFiniteness

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open IntermediateField HE KummerReductionSourceData Polynomial

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem finiteDimensional_adjoin_simple_of_monogenic (y : K) (Fs : Finset k) (th : K) (hMD : IsMonogenicModelData k y Fs th) :
    FiniteDimensional k⟮y⟯ K := by
  obtain ⟨-, -, -, Fb, hmo, hdeg, hroot, -⟩ := hMD
  apply Module.finite_of_finrank_pos
  rw [← hdeg]
  by_contra h0
  push Not at h0
  have h0' : Fb.natDegree = 0 := by omega
  have : Fb = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0']
    have := hmo.coeff_natDegree
    rw [h0'] at this
    rw [this, map_one]
  rw [this, Polynomial.map_one, Polynomial.eval_one] at hroot
  exact one_ne_zero hroot

theorem isSeparable_adjoin_simple_of_monogenic (y : K) (Fs : Finset k) (th : K) (hMD : IsMonogenicModelData k y Fs th) :
    Algebra.IsSeparable k⟮y⟯ K := by
  obtain ⟨-, -, hadj, Fb, hmo, -, hroot, u, -, hu⟩ := hMD
  let φ : k[X] →+* k⟮y⟯ := (aeval (AdjoinSimple.gen k y)).toRingHom
  let G : (k⟮y⟯)[X] := Fb.map φ
  have hφ : (algebraMap k⟮y⟯ K).comp φ = (aeval y).toRingHom := by
    ext p
    · simp [φ]
    · simp [φ]
  have hG : G.map (algebraMap k⟮y⟯ K) = Fb.map (aeval y).toRingHom := by
    rw [Polynomial.map_map, hφ]
  have hmoG : G.Monic := hmo.map φ
  have hroot' : aeval th G = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hG]; exact hroot
  have hθint : IsIntegral k⟮y⟯ th := ⟨G, hmoG, by rw [← aeval_def]; exact hroot'⟩
  obtain ⟨g, hg⟩ := minpoly.dvd k⟮y⟯ th hroot'
  have e1 : aeval th (derivative G) = (Fb.derivative.map (aeval y).toRingHom).eval th := by
    rw [aeval_def, eval₂_eq_eval_map, ← Polynomial.derivative_map, hG, Polynomial.derivative_map]
  have hD : aeval th (derivative G) ≠ 0 := by
    intro h0
    rw [e1] at h0
    rw [h0, mul_zero] at hu
    exact zero_ne_one hu
  have hm' : aeval th (derivative (minpoly k⟮y⟯ th)) ≠ 0 := by
    intro h0
    apply hD
    rw [hg, derivative_mul, map_add, map_mul, map_mul, h0, minpoly.aeval, zero_mul, zero_mul,
      add_zero]
  have hsep : IsSeparable k⟮y⟯ th :=
    (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hθint)).2 (fun h => hm' (by rw [h, map_zero]))
  have htop : (k⟮y⟯)⟮th⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hadj
  have : Algebra.IsSeparable k⟮y⟯ (k⟮y⟯)⟮th⟯ :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable _ _).2 hsep
  exact Algebra.IsSeparable.of_algHom _ _
    ((IntermediateField.equivOfEq htop).symm.toAlgHom.comp IntermediateField.topEquiv.symm.toAlgHom)

end

end Hzk
end G
end PadicSections
