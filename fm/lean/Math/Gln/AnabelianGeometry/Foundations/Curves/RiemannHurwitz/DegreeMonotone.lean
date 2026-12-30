import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannHurwitz.DivisorPullback

namespace PadicSections.G.Mv.DivisorDegreeMonotone

open PadicSections.B PadicSections.V TensorProduct

theorem map_ne_zero {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E] [Algebra.IsSeparable F E] (ω : KaehlerDifferential k F)
    (hω : ω ≠ 0) : KaehlerDifferential.map k k F E ω ≠ 0 := by
  intro h
  have : Algebra.FormallyEtale F E := Algebra.FormallyEtale.of_isSeparable F E
  have h1 : KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k F E ((1 : E) ⊗ₜ[F] ω) = 0 := by
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, h]
  have h2 : (1 : E) ⊗ₜ[F] ω = 0 := by
    rwa [LinearEquiv.map_eq_zero_iff] at h1
  exact hω ((Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := F) (A := E) (m := ω)).1 h2)

theorem deg_add {K L : Type} [Field K] [Field L] [Algebra K L] (D D' : HDiv K L) :
    (D + D').deg = D.deg + D'.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem deg_mono {K L : Type} [Field K] [Field L] [Algebra K L] (h1 : ∀ W : HPlace K L, W.deg = 1)
    {D D' : HDiv K L} (h : D ≤ D') : D.deg ≤ D'.deg := by
  have e : D' = D + (D' - D) := by abel
  have hnn : 0 ≤ (D' - D).deg := by
    rw [DivisorPullbackDegree.deg_eq_sum h1]
    refine Finsupp.sum_nonneg fun W _ => ?_
    have := h W
    rw [Finsupp.sub_apply]; omega
  rw [e, deg_add]; omega

end PadicSections.G.Mv.DivisorDegreeMonotone
