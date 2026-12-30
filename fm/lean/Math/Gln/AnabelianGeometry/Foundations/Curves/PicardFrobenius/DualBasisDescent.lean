import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ConstantExtension.DualBases

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem dualBasis_descends (hE2 : E2) (hE3 : E3) (hX1 : X1) {l : ℕ} {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L]
    [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L] (hXt : IsConstantFieldExtension₄ l κ F K L) (a : κ) (ha : IsLegendreParameter a) {n N : ℕ}
    (u0 u0' : Fin n → PtL a F)
    (hdb : IsDualBasisOfMaps (algebraMap κ K a) (Set.range (algebraMap κ K)) (Set.range (algebraMap F L))
      (fun i => (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (u0 i) :
        PtL (algebraMap κ K a) L))
      (fun i => (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (u0' i) :
        PtL (algebraMap κ K a) L)) N) :
    (∀ i, IsNonconstantPoint a (u0 i)) ∧ (∀ i j P, pu a (u0' i) (pl a (u0 j) P) = if i = j then N • P else 0) ∧
      ∀ v0 : PtL a F, ∀ x ∈ P0 κ F, pu a v0 (N • x - ∑ i, pl a (u0 i) (pu a (u0' i) x)) = 0 := by
  obtain ⟨ψ, Wp, hWp, hsurj, hU, hψ⟩ := ConstantExtensionPoints.exists_placeMap_classMap hX1 hXt
  obtain ⟨-, -, hacκ, -, action_eq_on_level, hF, hL, hE, hx⟩ := hXt
  have := hacκ
  have := action_eq_on_level
  have hct_inj : Function.Injective (fun P : Pt a => (ct a P : PtL a K)) := ConstantExtensionPoints.point_image_injective (algebraMap κ K) rfl
  have hNc : ∀ i, IsNonconstantPoint a (u0 i) := by
    rintro i ⟨P, hP⟩
    apply (hdb.2.1 i).2.2.1
    refine ⟨(ct a P : PtL a K), ?_⟩
    show ct _ (ct a P : PtL a K) = im _ (fun x x' => algebraMap F L x = x') (u0 i)
    rw [← hP, ConstantExtensionPoints.image_constPoint hx]
  refine ⟨hNc, fun i j P => ?_, fun v0 x hx0 => ?_⟩
  · apply hct_inj
    simp only
    rw [← ConstantExtensionPoints.pushforward_image_eq_constPoint hx hE2 hF hL a ha ψ Wp hWp hψ (u0' i) (pl a (u0 j) P),
      ← ConstantExtensionPoints.pullback_class_constantExtension hx hE3 hF hL hE a ha ψ Wp hWp hsurj hU hψ (u0 j) (hNc j) P, (hdb.2.1 i).2.2.2 j (ct a P)]
    split_ifs
    · exact (ConstantExtensionPoints.constantPoint_nsmul a N P).symm
    · exact (ConstantExtensionPoints.constPoint_zero _).symm
  · apply hct_inj
    simp only
    rw [ConstantExtensionPoints.constPoint_zero, ← ConstantExtensionPoints.pushforward_image_eq_constPoint hx hE2 hF hL a ha ψ Wp hWp hψ v0, map_sub, map_nsmul, map_sum]
    have e : ∀ i, ψ (pl a (u0 i) (pu a (u0' i) x)) =
        pl _ (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (u0 i) :
          PtL (algebraMap κ K a) L)
          (pu _ (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (u0' i) :
            PtL (algebraMap κ K a) L) (ψ x)) := by
      intro i
      rw [ConstantExtensionPoints.pushforward_image_eq_constPoint hx hE2 hF hL a ha ψ Wp hWp hψ (u0' i) x,
        ConstantExtensionPoints.pullback_class_constantExtension hx hE3 hF hL hE a ha ψ Wp hWp hsurj hU hψ (u0 i) (hNc i)]
    simp only [e]
    exact hdb.2.2 _ (ConstantExtensionPoints.hasCoordsIn_range_image (algebraMap F L) (hx a) v0) (ψ x) (ConstantExtensionPoints.classMap_mem_degree_zero ψ Wp hψ x hx0)

end PadicSections.G.LocalCurveModels
