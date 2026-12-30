import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
namespace LtL_E2_D
open LtL_E2_A LtL_E2_B LtL_E2_C
variable {K L : Type} [Field K] [Field L] [Algebra K L] (F : IntermediateField K L)

theorem pu_single_filter_valuation_lt_one {g : L} (hg0 : g ≠ 0) (hgF : F ≤ IntermediateField.adjoin K {g}) (hg : g ∈ F)
    {D : HDiv K L} (hD : IsDivOf K L g D) (W0 : HPlace K L) (hW0 : W0.1.valuation g < 1) :
    ZarhinThetaJacobians.IsDivisorPullback₂ F.val (Finsupp.single (plF F hg0 W0 hW0 hg) 1) (D.filter fun W => W.1.valuation g < 1) := by
  intro W V t s hWV ht hs
  have hg' : (⟨g, hg⟩ : F) ≠ 0 := by intro h; apply hg0; simpa using congrArg Subtype.val h
  by_cases hVV : V = plF F hg0 W0 hW0 hg
  · subst hVV
    have hgV : (plF F hg0 W0 hW0 hg).1.valuation ⟨g, hg⟩ < 1 := (tr_lt F W0 _ rfl hg').2 hW0
    have hW : W.1.valuation g < 1 := (tr_lt F W _ hWV hg').1 hgV
    have e1 : (D.filter fun W => W.1.valuation g < 1) W = D W := Finsupp.filter_apply_pos _ _ hW
    rw [Finsupp.single_eq_same, zpow_one, e1]
    rw [← hD W s hs]
    exact unif_tr F hg0 hgF W hW hg _ hWV t ht
  · have e2 : (Finsupp.single (plF F hg0 W0 hW0 hg) (1 : ℤ)) V = 0 := by
      rw [Finsupp.single_apply, if_neg (fun h => hVV h.symm)]
    rw [e2, zpow_zero]
    have hW : ¬ W.1.valuation g < 1 := by
      intro hW
      apply hVV
      apply Subtype.ext
      rw [← hWV]
      exact comap_eq F hg0 hgF W W0 hW hW0
    have e3 : (D.filter fun W => W.1.valuation g < 1) W = 0 := Finsupp.filter_apply_neg _ _ hW
    rw [e3, zpow_zero]

end LtL_E2_D
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
namespace LtL_E2_D
open LtL_E2_A LtL_E2_B LtL_E2_C
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K) (F : IntermediateField K L)

theorem fib_sum [IsAlgClosed K] (hE1 : E1) (hIz : H.PointMapFibreStatement) (hF : IsFunField K L) (ha : IsLegendreParameter a)
    {N : Type} [Field N] [Algebra K N] (hN : IsFunField K N) {n : ℕ} (j : F →ₐ[K] N) (σ : Fin n → L →ₐ[K] N)
    (hc : ∀ i, (σ i).comp F.val = j)
    (exists_place_above₆ : ∀ (U : HPlace K N) (V : HPlace K F) (D : HDiv K L) (Q : Fin n → HPlace K L), U.1.comap j.toRingHom = V.1 →
      ZarhinThetaJacobians.IsDivisorPullback₂ F.val (Finsupp.single V 1) D → (∀ i, U.1.comap (σ i).toRingHom = (Q i).1) → D = ∑ i, Finsupp.single (Q i) 1)
    (V : HPlace K F) (D : HDiv K L) (hD : ZarhinThetaJacobians.IsDivisorPullback₂ F.val (Finsupp.single V 1) D) (u : PtL a L) :
    ∃ U : HPlace K N, sv a u D = vp a (∑ i, H.mp a (σ i) u) U := by
  obtain ⟨U0, hU0⟩ := exists_valuationSubring_comap_eq₆ j.toRingHom V.1
  have hK : ∀ c : K, algebraMap K N c ∈ U0 := by
    intro c
    have e : j (algebraMap K F c) = algebraMap K N c := j.commutes c
    rw [← e]
    have h := V.2.1 c
    rw [← hU0, ValuationSubring.mem_comap] at h
    exact h
  have hnt : U0 ≠ ⊤ := by
    intro htop; apply V.2.2; rw [← hU0, htop]; ext f; simp
  let U : HPlace K N := ⟨U0, hK, hnt⟩
  have hQ : ∀ i, (∀ c : K, algebraMap K L c ∈ U0.comap (σ i).toRingHom) ∧ U0.comap (σ i).toRingHom ≠ ⊤ := by
    intro i
    refine ⟨fun c => ?_, fun htop => ?_⟩
    · rw [ValuationSubring.mem_comap]
      have e : (σ i) (algebraMap K L c) = algebraMap K N c := (σ i).commutes c
      show (σ i) (algebraMap K L c) ∈ U0
      rw [e]; exact hK c
    · apply V.2.2; rw [← hU0]; ext f
      simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top, iff_true]
      have e : j f = σ i (F.val f) := by rw [← hc i]; rfl
      show j f ∈ U0
      rw [e]
      have h : F.val f ∈ U0.comap (σ i).toRingHom := by rw [htop]; trivial
      exact h
  let Q : Fin n → HPlace K L := fun i => ⟨U0.comap (σ i).toRingHom, (hQ i).1, (hQ i).2⟩
  have hDeq := exists_place_above₆ U V D Q hU0 hD (fun i => rfl)
  refine ⟨U, ?_⟩
  rw [hDeq, map_sum]
  simp only [sv_single_eq_smul_vp, one_smul]
  rw [vp_finset_sum a hN hE1 ha U Finset.univ (fun i => H.mp a (σ i) u)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (((hIz K L a hF ha u).2.2 N (σ i)).2 (Q i) U rfl).symm

end LtL_E2_D
end PadicSections.G.LocalCurveModels
