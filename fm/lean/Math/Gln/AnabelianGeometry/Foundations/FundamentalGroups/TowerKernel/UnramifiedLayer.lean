import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKernel.UnramifiedLayerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKernel.InertiaLift
import Gln.AnabelianGeometry.Foundations.Valuations.PointCount.CardinalityTransfer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.FiniteOrbits

noncomputable section

namespace PadicSections
namespace G
namespace TowerKernelAdmissible

open B HR AffineCurveCorrespondences ConstantCompositumTower

theorem valuationSubring_eq_top_of_compositum_le {K : Type} [Field K] {p : ℕ} (X : Cv K) (w : ValuationSubring (HE.Cl K))
    (h : ∀ x : CompositumWithConstants₂ p X.F, (x : HE.Cl K) ∈ w) : w = ⊤ := by
  have : Algebra.IsAlgebraic (CompositumWithConstants₂ p X.F) (HE.Cl K) := CompositumPlaceCompat.alg p X.F
  rw [eq_top_iff]
  intro z _
  obtain ⟨P, hPm, hPz⟩ := Algebra.IsIntegral.isIntegral (R := CompositumWithConstants₂ p X.F) z
  let f : CompositumWithConstants₂ p X.F →+* w :=
    { toFun := fun x => ⟨x, h x⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hz : IsIntegral w z := by
    refine ⟨P.map f, hPm.map f, ?_⟩
    rw [Polynomial.eval₂_map]
    have e : (algebraMap w (HE.Cl K)).comp f = algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K) := RingHom.ext fun _ => rfl
    rw [e]; exact hPz
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := w) (K := HE.Cl K)).1 hz
  rw [← hy]; exact y.2

theorem admissibleLayerUnramified_holds : AdmissibleLayerUnramified := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK X hX hS U hU E hEfd hEg hUE W hW hkW hnS
  ext τ
  constructor
  · intro hτ
    obtain ⟨i, w, hwW, hin, hfixL, hiE⟩ := inertiaLiftOverCompositum_holds p l hpl ka K hK X hX E hEfd hEg W hW τ hτ
    have hiX : i ∈ X.G := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact hfixL ⟨x, Subfield.subset_closure (Or.inl hx)⟩
    have hwne : w ≠ ⊤ := by
      rintro rfl
      apply hW
      rw [← hwW]; ext x; simp
    have hVne : w.comap (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K)) ≠ ⊤ := by
      intro htop
      apply hwne
      refine valuationSubring_eq_top_of_compositum_le (p := p) X w fun x => ?_
      have : x ∈ w.comap (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K)) := by rw [htop]; trivial
      exact this
    have hgd : Gd X.F X.S w := by
      refine ⟨hwne, fun hSx => hnS ?_⟩
      have : CharP (HE.Cl K) p := CompositumOrbitFinite.charCl (p := p)
      let V : HPlace (kF (K := K) p) (CompositumWithConstants₂ p X.F) :=
        ⟨w.comap (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K)), fun d => PointFiberCount.const_mem p (CompositumWithConstants₂ p X.F) _ d, hVne⟩
      refine ⟨V, ⟨w, rfl, hSx⟩, ?_⟩
      rw [← hwW]
      ext a
      rfl
    have hiU : i ∈ U := hU.2.2.2.1 w hgd i hiX hin
    have hk : ∀ c ∈ HE.kSet (K := K) p, i c = c := fun c hc =>
      hfixL ⟨c, Subfield.subset_closure (Or.inr hc)⟩
    have hτ1 : τ = 1 := by
      ext y
      rw [AlgEquiv.one_apply, ← hiE y]
      exact hUE i hiU hk y y.2
    rw [hτ1]; rfl
  · intro h1
    rw [Set.mem_singleton_iff] at h1
    subst h1
    refine ⟨fun a => Iff.rfl, fun a _ => ?_⟩
    simp

end TowerKernelAdmissible
end G
end PadicSections
