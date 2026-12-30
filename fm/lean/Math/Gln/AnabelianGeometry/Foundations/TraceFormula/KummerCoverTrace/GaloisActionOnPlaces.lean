import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.FixedPairCount

noncomputable section

namespace PadicSections
namespace G
namespace PlacesOverPermutation

open PadicSections.B ConstantCompositumField GeometricGaloisGroup PlaceBelowKummerCover ConstantPreservingAutPower KummerCoverFibreCount

variable {kk K L1 : Type} [Field kk] [Field K] [Algebra kk K] [Field L1]
  [Algebra (AlgebraicClosure kk) L1]

theorem placesOverPermutation_placesOver_finite (ι : K →+* L1) (hfd : FiniteDimensional (ConstantFieldCompositum (kk := kk) ι) L1)
    (hgal : IsGalois (ConstantFieldCompositum (kk := kk) ι) L1) (S : Set (ValuationSubring K))
    (hfin0 : {V : HPlace (AlgebraicClosure kk) (ConstantFieldCompositum (kk := kk) ι) |
      V.1.comap (ConstantCompositumEmbedding ι) ∈ S}.Finite) :
    {W : HPlace (AlgebraicClosure kk) L1 | W.1.comap ι ∈ S}.Finite := by
  choose up hup using placeBelowKummerCover_up ι hfd
  have hT : (hfin0.toFinset ×ˢ (Set.univ : Set (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1))).Finite :=
    (hfin0.toFinset.finite_toSet).prod Set.finite_univ
  apply (hT.image (fun q => HPlace.push (GaloisToKAut ι q.2) (up q.1))).subset
  intro W hW
  have hV : PlaceBelowCompositum ι hfd W ∈ hfin0.toFinset := by
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, kummerCoverFibreCount_comap]; exact hW
  obtain ⟨σ, hσ⟩ := placeBelowKummerCover_trans ι hfd hgal (up (PlaceBelowCompositum ι hfd W)) W (hup _)
  exact ⟨(PlaceBelowCompositum ι hfd W, σ), ⟨hV, Set.mem_univ _⟩, hσ⟩

theorem comap_push_eq_of_fixes_range (ι : K →+* L1) (t : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (ht : ∀ x, t.σ (ι x) = ι x)
    (W : HPlace (AlgebraicClosure kk) L1) : (HPlace.push t W).1.comap ι = W.1.comap ι :=
  comap_push_eq_of_fixes (k := kk) ι t ht W

def GaloisPermPlacesOver (ι : K →+* L1) (S : Set (ValuationSubring K)) :
    (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) →*
      Equiv.Perm {W : HPlace (AlgebraicClosure kk) L1 // W.1.comap ι ∈ S} where
  toFun σ :=
    { toFun := fun w => ⟨HPlace.push (GaloisToKAut ι σ) w.1, by
        rw [comap_push_eq_of_fixes_range ι _ (galoisToKAut_geo ι σ).1]; exact w.2⟩
      invFun := fun w => ⟨HPlace.push (GaloisToKAut ι σ⁻¹) w.1, by
        rw [comap_push_eq_of_fixes_range ι _ (galoisToKAut_geo ι σ⁻¹).1]; exact w.2⟩
      left_inv := fun w => Subtype.ext (by
        change HPlace.push (GaloisToKAut ι σ⁻¹) (HPlace.push (GaloisToKAut ι σ) w.1) = w.1
        rw [← push_galoisToKAut_mul, inv_mul_cancel, toK_one]
        exact PadicSections.V.CPDesc_push_id w.1)
      right_inv := fun w => Subtype.ext (by
        change HPlace.push (GaloisToKAut ι σ) (HPlace.push (GaloisToKAut ι σ⁻¹) w.1) = w.1
        rw [← push_galoisToKAut_mul, mul_inv_cancel, toK_one]
        exact PadicSections.V.CPDesc_push_id w.1) }
  map_one' := Equiv.ext fun w => Subtype.ext (by
    change HPlace.push (GaloisToKAut ι 1) w.1 = w.1
    rw [toK_one]; exact PadicSections.V.CPDesc_push_id w.1)
  map_mul' σ τ := Equiv.ext fun w => Subtype.ext (push_galoisToKAut_mul ι σ τ w.1)

theorem galoisPermPlacesOver_apply (ι : K →+* L1) (S : Set (ValuationSubring K))
    (σ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) (w : {W : HPlace (AlgebraicClosure kk) L1 // W.1.comap ι ∈ S}) :
    ((GaloisPermPlacesOver ι S σ w) : HPlace (AlgebraicClosure kk) L1) = HPlace.push (GaloisToKAut ι σ) w.1 := rfl

def AutPermPlacesOver (ι : K →+* L1) (S : Set (ValuationSubring K)) (s : ConstantPreservingAut₃ (AlgebraicClosure kk) L1)
    (hs : ∀ x, s.σ (ι x) = ι x) :
    Equiv.Perm {W : HPlace (AlgebraicClosure kk) L1 // W.1.comap ι ∈ S} where
  toFun w := ⟨HPlace.push s w.1, by rw [comap_push_eq_of_fixes_range ι s hs]; exact w.2⟩
  invFun w := ⟨HPlace.push s.inv w.1, by
    rw [comap_push_eq_of_fixes_range ι s.inv (fun x => by
      change s.σ.symm (ι x) = ι x
      apply s.σ.injective; rw [RingEquiv.apply_symm_apply, hs])]; exact w.2⟩
  left_inv w := Subtype.ext (HPlace.inv_push s w.1)
  right_inv w := Subtype.ext (HPlace.push_inv s w.1)

theorem autPermPlacesOver_pow (ι : K →+* L1) (S : Set (ValuationSubring K)) (s : ConstantPreservingAut₃ (AlgebraicClosure kk) L1)
    (hs : ∀ x, s.σ (ι x) = ι x) (m : ℕ) (w : {W : HPlace (AlgebraicClosure kk) L1 // W.1.comap ι ∈ S}) :
    (((AutPermPlacesOver ι S s hs) ^ m) w : HPlace (AlgebraicClosure kk) L1) = HPlace.push (KAutPower s m) w.1 := by
  rw [hPlace_push_kAutPower_eq_iterate, Equiv.Perm.coe_pow]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

theorem placesOverPermutation_comm (ι : K →+* L1) (y : L1) (b : K) (hb : b ≠ 0) (d : ℕ) (hd1 : 1 ≤ d)
    (hy : y ^ d = ι b) (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (hgen : Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) = ⊤)
    (S : Set (ValuationSubring K)) (s : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (hs : ∀ x, s.σ (ι x) = ι x)
    (e : ℕ) (he : ∀ a : AlgebraicClosure kk, s.σ (algebraMap _ L1 a) = algebraMap _ L1 a ^ e)
    (hde : ∀ a : AlgebraicClosure kk, a ^ d = 1 → a ^ e = a)
    (σ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) :
    GaloisPermPlacesOver ι S σ * AutPermPlacesOver ι S s hs = AutPermPlacesOver ι S s hs * GaloisPermPlacesOver ι S σ := by
  ext w
  change HPlace.push (GaloisToKAut ι σ) (HPlace.push s w.1) = HPlace.push s (HPlace.push (GaloisToKAut ι σ) w.1)
  rw [← ConstantDivisorClasses.place_push_comp (GaloisToKAut ι σ) s (PadicSections.V.CPDesc_comp (GaloisToKAut ι σ) s) (fun z => rfl),
    ← ConstantDivisorClasses.place_push_comp s (GaloisToKAut ι σ) (PadicSections.V.CPDesc_comp s (GaloisToKAut ι σ)) (fun z => rfl)]
  congr 1
  apply PadicSections.V.functionFieldAut_ext₂
  ext z
  exact (commute_apply_of_geoL ι y b hb d hd1 hy hF hgen s hs e he hde _ (galoisToKAut_geo ι σ) z).symm

end PlacesOverPermutation
end G
end PadicSections
