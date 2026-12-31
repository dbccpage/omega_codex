import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.AutomorphismLimit
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.KrullConvergence
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open Filter Topology

theorem exists_ringEquiv_ultrafilter_limit_of_finite_orbits {M : Type} [Field M] {ι : Type} (U : Ultrafilter ι)
    (Q : (M ≃+* M) → Prop) (ψ : ι → M ≃+* M) (hQ : ∀ i, Q (ψ i) ∧ Q (ψ i).symm)
    (hfin : ∀ x : M, {y | ∃ φ : M ≃+* M, Q φ ∧ φ x = y}.Finite) :
    ∃ ψ₀ : M ≃+* M, ∀ x, (∀ᶠ i in (U : Filter ι), ψ i x = ψ₀ x) ∧
      (∀ᶠ i in (U : Filter ι), (ψ i).symm x = ψ₀.symm x) := by
  have hA : ∀ x, ∃ y, ∀ᶠ i in (U : Filter ι), ψ i x = y := fun x =>
    ultrafilter_exists_eventually_eq_of_finite U (fun i => ψ i x) (hfin x) (fun i => ⟨ψ i, (hQ i).1, rfl⟩)
  have hB : ∀ x, ∃ y, ∀ᶠ i in (U : Filter ι), (ψ i).symm x = y := fun x =>
    ultrafilter_exists_eventually_eq_of_finite U (fun i => (ψ i).symm x) (hfin x) (fun i => ⟨(ψ i).symm, (hQ i).2, rfl⟩)
  choose F hF using hA
  choose G hG using hB
  let ψ₀ : M ≃+* M :=
    { toFun := F
      invFun := G
      left_inv := fun x => by
        obtain ⟨i, h1, h2⟩ := ((hF x).and (hG (F x))).exists
        rw [← h2, ← h1]; exact (ψ i).symm_apply_apply x
      right_inv := fun x => by
        obtain ⟨i, h1, h2⟩ := ((hG x).and (hF (G x))).exists
        rw [← h2, ← h1]; exact (ψ i).apply_symm_apply x
      map_mul' := fun x y => by
        obtain ⟨i, h1, h2, h3⟩ := ((hF (x * y)).and ((hF x).and (hF y))).exists
        rw [← h1, ← h2, ← h3, map_mul]
      map_add' := fun x y => by
        obtain ⟨i, h1, h2, h3⟩ := ((hF (x + y)).and ((hF x).and (hF y))).exists
        rw [← h1, ← h2, ← h3, map_add] }
  exact ⟨ψ₀, fun x => ⟨hF x, hG x⟩⟩

variable {K : Type} [Field K]

theorem absoluteGalois_ultrafilter_tendsto {ι : Type} (U : Ultrafilter ι) (g : ι → HE.GK K) :
    ∃ g₀ : HE.GK K, Tendsto g (U : Filter ι) (𝓝 g₀) := by
  let Q : (HE.Cl K ≃+* HE.Cl K) → Prop := fun φ => ∀ k : K,
    φ (algebraMap K (HE.Cl K) k) = algebraMap K (HE.Cl K) k
  have hfin : ∀ x : HE.Cl K, {y | ∃ φ : HE.Cl K ≃+* HE.Cl K, Q φ ∧ φ x = y}.Finite := by
    intro x
    have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    have hP0 : minpoly K x ≠ 0 := minpoly.ne_zero hint
    refine (Polynomial.rootSet_finite (minpoly K x) (HE.Cl K)).subset ?_
    rintro y ⟨φ, hφ, rfl⟩
    let φA : HE.Cl K →ₐ[K] HE.Cl K := { (φ : HE.Cl K →+* HE.Cl K) with commutes' := hφ }
    rw [Polynomial.mem_rootSet_of_injective (algebraMap K (HE.Cl K)).injective hP0]
    have := Polynomial.aeval_algHom_apply φA x (minpoly K x)
    rw [minpoly.aeval, map_zero] at this
    exact this
  have hQ : ∀ i, Q (g i : HE.Cl K ≃+* HE.Cl K) ∧ Q (g i : HE.Cl K ≃+* HE.Cl K).symm := by
    intro i
    refine ⟨fun k => (g i).commutes k, fun k => ?_⟩
    exact (g i).symm.commutes k
  obtain ⟨ψ₀, hψ₀⟩ := exists_ringEquiv_ultrafilter_limit_of_finite_orbits U Q (fun i => (g i : HE.Cl K ≃+* HE.Cl K)) hQ hfin
  have hc : ∀ k : K, ψ₀ (algebraMap K (HE.Cl K) k) = algebraMap K (HE.Cl K) k := by
    intro k
    obtain ⟨i, hi⟩ := (hψ₀ (algebraMap K (HE.Cl K) k)).1.exists
    rw [← hi]; exact (g i).commutes k
  refine ⟨AlgEquiv.ofRingEquiv (f := ψ₀) hc, krull_tendsto_of_eventually_apply_eq fun x => ?_⟩
  exact (hψ₀ x).1

end FamCut
end G
end PadicSections
