import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.VanishingOnDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section G6
variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L]

theorem exists_embedding_of_place_trivial [IsAlgClosed K] (hL : IsFunField K L)
    (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c)) (Q : HPlace K L)
    (hQ : Q.1.comap (algebraMap F L) = ⊤) : ∃ ι : F →ₐ[κ] K, ∀ z, Val Q (algebraMap F L z) (ι z) := by
  have hdeg := (PadicSections.V.CBaseT_base K L hL).2.2.2.2.2.1 Q
  have hmem : ∀ z : F, Q.1.valuation (algebraMap F L z) ≤ 1 := fun z => by
    rw [Q.1.valuation_le_one_iff]
    have : z ∈ Q.1.comap (algebraMap F L) := by rw [hQ]; exact ValuationSubring.mem_top z
    exact this
  choose g hg using fun z => PadicSections.V.exists_value_of_deg_eq_one Q hdeg (hmem z)
  have hg' : ∀ z, Val Q (algebraMap F L z) (g z) := hg
  have uniq := fun {f : L} {a b : K} (h1 : Val Q f a) (h2 : Val Q f b) => PadicSections.G.LtL_T0_A.val_uniq Q h1 h2
  let gh : F →+* K :=
    { toFun := g
      map_one' := uniq (hg' 1) (by simpa using PadicSections.G.LtL_T0_A.val_const Q (1 : K))
      map_mul' := fun x y => uniq (hg' (x * y)) (by rw [map_mul]; exact PadicSections.G.LtL_T0_A.val_mul Q (hg' x) (hg' y))
      map_zero' := uniq (hg' 0) (by simpa using PadicSections.G.LtL_T0_A.val_const Q (0 : K))
      map_add' := fun x y => uniq (hg' (x + y)) (by rw [map_add]; exact PadicSections.G.LtL_T0_A.val_add Q (hg' x) (hg' y)) }
  refine ⟨{ gh with commutes' := fun c => ?_ }, hg'⟩
  show g (algebraMap κ F c) = algebraMap κ K c
  exact uniq (hg' _) (by rw [hc]; exact PadicSections.G.LtL_T0_A.val_const Q _)

theorem frobeniusCorrespondenceMap_baseChange (hE2 : E2) (hE3 : E3) [IsAlgClosed κ] [IsAlgClosed K] (hF : IsFunField κ F) (hL : IsFunField K L)
    (hE : PadicSections.V.IsConstantFieldExtension κ F K L) (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    (a : κ) (ha : IsLegendreParameter a) (ψ : Pic κ F →+ Pic K L) (Wp : HPlace κ F → HPlace K L)
    (hWp : ∀ W, (Wp W).1.comap (algebraMap F L) = W.1)
    (hsurj : ∀ Q : HPlace K L, Q.1.comap (algebraMap F L) ≠ ⊤ → ∃ W, Wp W = Q)
    (hU : ∀ W t, IsUnif W t → IsUnif (Wp W) (algebraMap F L t))
    (hψ : ∀ W, ψ (QuotientAddGroup.mk (Finsupp.single W 1)) = QuotientAddGroup.mk (Finsupp.single (Wp W) 1))
    (huniq : ∀ (W : HPlace κ F) (W1 W2 : HPlace K L), W1.1.comap (algebraMap F L) = W.1 → W2.1.comap (algebraMap F L) = W.1 → W1 = W2)
    (s : ConstantPreservingAut₃ K L) (s0 : ConstantPreservingAut₃ κ F) (hs0 : ∀ z, s.σ (algebraMap F L z) = algebraMap F L (s0.σ z))
    (N : ℕ) (c : Polynomial ℤ) {n : ℕ} (u0 w0 : Fin n → PtL a F) (hNc : ∀ i, IsNonconstantPoint a (u0 i)) (y : Pic κ F) :
    ψ (FrobeniusCorrespondenceMap a N c s0 u0 w0 y) = FrobeniusCorrespondenceMap _ N c s
      (fun i => (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (u0 i) :
        PtL (algebraMap κ K a) L))
      (fun i => (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (w0 i) :
        PtL (algebraMap κ K a) L)) (ψ y) := by
  have hpW : ∀ W, Wp (HPlace.push s0 W) = HPlace.push s (Wp W) := fun W =>
    huniq _ _ _ (hWp _) (comap_iterate_push_of_comap_eq s s0 hs0 (Wp W) W (hWp W) 1)
  have hcomm : ψ.comp (Pic.push s0) = (Pic.push s).comp ψ := by
    apply QuotientAddGroup.addMonoidHom_ext
    apply Finsupp.addHom_ext'
    intro W
    apply AddMonoidHom.ext_int
    simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, QuotientAddGroup.mk'_apply]
    have e1 : Pic.push s0 (QuotientAddGroup.mk (Finsupp.single W 1)) =
        QuotientAddGroup.mk (Finsupp.single (HPlace.push s0 W) 1) := by
      show QuotientAddGroup.mk (HDiv.push s0 (Finsupp.single W 1)) = _
      rw [show HDiv.push s0 (Finsupp.single W 1) = Finsupp.single (HPlace.push s0 W) 1 from Finsupp.mapDomain_single]
    have e2 : Pic.push s (QuotientAddGroup.mk (Finsupp.single (Wp W) 1)) =
        QuotientAddGroup.mk (Finsupp.single (HPlace.push s (Wp W)) 1) := by
      show QuotientAddGroup.mk (HDiv.push s (Finsupp.single (Wp W) 1)) = _
      rw [show HDiv.push s (Finsupp.single (Wp W) 1) = Finsupp.single (HPlace.push s (Wp W)) 1 from
        Finsupp.mapDomain_single]
    rw [e1, hψ, hψ, e2, hpW]
  have hit : ∀ k y, ψ ((⇑(Pic.push s0))^[k] y) = (⇑(Pic.push s))^[k] (ψ y) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact DFunLike.congr_fun hcomm _
  unfold FrobeniusCorrespondenceMap
  rw [map_sub, map_nsmul, map_sum, aeval_push_eq_sum_iterate, aeval_push_eq_sum_iterate, map_sum]
  congr 2
  · apply Finset.sum_congr rfl
    intro k _
    rw [map_zsmul, hit]
  · funext i
    rw [ConstantExtensionPoints.pushforward_image_eq_constPoint hc hE2 hF hL a ha ψ Wp hWp hψ (w0 i) y,
      ConstantExtensionPoints.pullback_class_constantExtension hc hE3 hF hL hE a ha ψ Wp hWp hsurj hU hψ (u0 i) (hNc i)]

end G6
end PadicSections.G.LocalCurveModels
